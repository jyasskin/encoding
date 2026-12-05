SHELL=/bin/bash -o pipefail
.PHONY: local remote deploy generate check-generated html verify-proof check

BIKESHED ?= bikeshed
BIKESHED2LEAN ?= bikeshed2lean
LAKE ?= lake
PYTHON ?= python3

ENCODING_SPEC ?= encoding.bs
ENCODING_GENERATED ?= lean/Encoding/Generated.lean
ENCODING_MANIFEST ?= lean/encoding.lean-manifest.json
INFRA_MANIFEST ?= $(abspath ../infra/lean/infra.lean-manifest.json)

remote: encoding.bs
	@ (HTTP_STATUS=$$(curl https://www.w3.org/publications/spec-generator/ \
	                       --output encoding.html \
	                       --write-out "%{http_code}" \
	                       --header "Accept: text/plain, text/html" \
	                       -F die-on=warning \
	                       -F md-Text-Macro="COMMIT-SHA LOCAL COPY" \
	                       -F file=@encoding.bs \
	                       -F type=bikeshed-spec \
	                       -F output=html) && \
	[[ "$$HTTP_STATUS" -eq "200" ]]) || ( \
		echo ""; cat encoding.html; echo ""; \
		rm -f encoding.html; \
		exit 22 \
	);

local: encoding.bs
	$(BIKESHED) spec encoding.bs encoding.html --md-Text-Macro="COMMIT-SHA LOCAL-COPY"

deploy: encoding.bs
	curl --remote-name --fail https://resources.whatwg.org/build/deploy.sh
	EXTRA_FILES="*.txt *.json *.css" \
	POST_BUILD_STEP='python visualize.py "$$DIR/"' \
	bash ./deploy.sh

generate: $(ENCODING_SPEC) $(INFRA_MANIFEST)
	$(BIKESHED2LEAN) \
		--input $(ENCODING_SPEC) \
		--output $(ENCODING_GENERATED) \
		--manifest-out $(ENCODING_MANIFEST) \
		--import-manifest $(INFRA_MANIFEST) \
		--text-macro "COMMIT-SHA LOCAL-COPY"

check-generated: $(ENCODING_SPEC) $(INFRA_MANIFEST)
	$(BIKESHED2LEAN) \
		--input $(ENCODING_SPEC) \
		--output $(ENCODING_GENERATED) \
		--manifest-out $(ENCODING_MANIFEST) \
		--import-manifest $(INFRA_MANIFEST) \
		--text-macro "COMMIT-SHA LOCAL-COPY" \
		--check

html: $(ENCODING_SPEC)
	$(BIKESHED) --no-update --die-on warning --print plain spec \
		$(ENCODING_SPEC) /tmp/encoding-verify-proof.html \
		--md-Text-Macro="COMMIT-SHA LOCAL-COPY"
	$(PYTHON) -c '\
import json; from html.parser import HTMLParser; \
m = json.load(open("$(ENCODING_MANIFEST)")); \
PUB = {"data-lean-name","data-lean-module","data-lean-kind","data-lean-params","data-lean-context-params","data-lean-ret","data-lean-effect","data-lean-type","data-lean-value-type","data-lean-refined-type","data-lean-member-of","data-lean-field","data-lean-ctor","data-lean-elem-fn","data-lean-list-helper"}; \
HEADINGS = {"h2","h3","h4","h5","h6"}; \
P = type("P", (HTMLParser,), { \
  "__init__": lambda s: (HTMLParser.__init__(s), setattr(s, "dfns", {}), setattr(s, "anon_divs", {}), setattr(s, "bad_attrs", []), setattr(s, "bad_tags", []))[0], \
  "handle_starttag": lambda s, t, a: (lambda d: ( \
    s.dfns.__setitem__(d["id"], d) if (t == "dfn" or (t in HEADINGS and "data-dfn-type" in d)) and "id" in d else None, \
    [s.bad_attrs.append((t, d.get("id"), k)) for k in d if k in ("lean", "bs-lean") or k.startswith(("lean-", "bs-lean-"))], \
    (lambda la: (None if not la else ( \
      [s.bad_attrs.append((t, d.get("id"), k)) for k in la if k not in PUB], \
      s.anon_divs.__setitem__(la.get("data-lean-name", ""), la) if t == "div" and "data-algorithm" in d else \
        (None if (t == "dfn" or (t in HEADINGS and "data-dfn-type" in d)) else s.bad_tags.append((t, d.get("id"), la))) \
    )))({ak: ("" if av is None else av) for ak, av in d.items() if ak == "data-lean" or ak.startswith("data-lean-")}) \
  ))(dict(a)) \
}); \
p = P(); p.feed(open("/tmp/encoding-verify-proof.html").read()); \
assert not p.bad_attrs, f"internal/non-public lean attrs leaked: {p.bad_attrs[:5]}"; \
assert not p.bad_tags, f"non-dfn/non-anon-algo data-lean tags leaked: {p.bad_tags[:5]}"; \
lean_dfns = {k: {ak: ("" if av is None else av) for ak, av in v.items() if ak == "data-lean" or ak.startswith("data-lean-")} for k, v in p.dfns.items() if any(ak == "data-lean" or ak.startswith("data-lean-") for ak in v)}; \
assert len(lean_dfns) > 0, "no data-lean attrs emitted"; \
mismatches = [(sid, m["symbols"][sid]["data_lean_attrs"], lean_dfns[sid]) for sid in lean_dfns if sid not in m["symbols"] or lean_dfns[sid] != m["symbols"][sid].get("data_lean_attrs")]; \
missing = [sid for sid, sym in m["symbols"].items() if sym.get("data_lean_attrs") and sid in p.dfns and sid not in lean_dfns]; \
by_name = {sym["lean_name"]: sym.get("data_lean_attrs", {}) for sym in m["symbols"].values() if sym.get("data_lean_attrs")}; \
anon_mis = [(nm, by_name.get(nm), attrs) for nm, attrs in p.anon_divs.items() if by_name.get(nm) != attrs]; \
assert not mismatches, f"data-lean mismatches: {mismatches[:5]}"; \
assert not missing, f"manifest dfns missing data-lean: {missing[:5]}"; \
assert not anon_mis, f"anon div data-lean mismatches: {anon_mis[:5]}"; \
print(f"HTML OK: {len(p.dfns)} dfn ids, {len(lean_dfns)} data-lean dfns + {len(p.anon_divs)} anon algo divs verified against manifest (0 mismatches, 0 leaks)") \
'
	rm -f /tmp/encoding-verify-proof.html

verify-proof: check-generated
	$(LAKE) --dir lean build 2>&1 | tee /tmp/encoding-lake-build.log && ! grep -E '^warning: (Encoding/|Encoding\.lean|VerifyAxioms\.lean|EncodingTests\.lean)' /tmp/encoding-lake-build.log && rm -f /tmp/encoding-lake-build.log
	$(LAKE) --dir lean env lean lean/VerifyAxioms.lean > /tmp/encoding-verify-axioms.out && cat /tmp/encoding-verify-axioms.out && ! grep -qE 'sorryAx|Lean\.ofReduceBool' /tmp/encoding-verify-axioms.out && rm -f /tmp/encoding-verify-axioms.out
	$(LAKE) --dir lean exe encoding_tests
	! grep -rnE '\b(sorry|admit|native_decide|partial)\b' lean/Encoding/ lean/Encoding.lean lean/VerifyAxioms.lean lean/EncodingTests.lean
	$(MAKE) html

check: verify-proof
