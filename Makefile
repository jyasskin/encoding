SHELL=/bin/bash -o pipefail
.PHONY: local remote deploy generate check-generated lean-build comparator encoding-tests verify-proof check

BIKESHED ?= bikeshed
BIKESHED2LEAN ?= bikeshed2lean
LAKE ?= lake

ENCODING_SPEC ?= encoding.bs
ENCODING_GENERATED ?= lean/Encoding/Generated.lean
ENCODING_MANIFEST ?= lean/encoding.lean-manifest.json
ENCODING_CHALLENGE ?= lean/Encoding/Challenge.lean
ENCODING_COMPARATOR ?= lean/comparator.json
COMPARATOR_FLAGS ?=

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

generate: $(ENCODING_SPEC)
	$(LAKE) --dir lean env $(BIKESHED2LEAN) \
		--input $(ENCODING_SPEC) \
		--output $(ENCODING_GENERATED) \
		--manifest-out $(ENCODING_MANIFEST) \
		--challenge-out $(ENCODING_CHALLENGE) \
		--comparator-out $(ENCODING_COMPARATOR) \
		--text-macro "COMMIT-SHA LOCAL-COPY"

check-generated: $(ENCODING_SPEC)
	$(LAKE) --dir lean env $(BIKESHED2LEAN) \
		--input $(ENCODING_SPEC) \
		--output $(ENCODING_GENERATED) \
		--manifest-out $(ENCODING_MANIFEST) \
		--challenge-out $(ENCODING_CHALLENGE) \
		--comparator-out $(ENCODING_COMPARATOR) \
		--text-macro "COMMIT-SHA LOCAL-COPY" \
		--check

lean-build: check-generated
	$(LAKE) --dir lean build

comparator: lean-build
	cd lean && $(LAKE) comparator $(COMPARATOR_FLAGS)

encoding-tests: lean-build
	$(LAKE) --dir lean exe encoding_tests

verify-proof: local comparator encoding-tests

check: verify-proof
