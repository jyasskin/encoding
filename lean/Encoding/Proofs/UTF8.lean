module

public import Encoding.Spec

/-!
# UTF-8 Codec Equivalence and Round-Trip Proofs

Internal proof module privately imported by `Encoding.Solution`. Connects the compiled
definitions in `Encoding.Generated` (mechanically generated from `encoding.bs`) to the
algebraic UTF-8 encoder model in `Encoding.Spec` and internal algebraic decoder models,
proving:
- Exact equivalence between `Encoding.utf8Encoder` / `Encoding.utf8Encode` and the
  per-character byte formula `utf8EncodeCharList` (`List.flatMap`).
- `utf8EncodeCharList_nonempty_and_range` (every character encodes to 1–4 non-empty bytes,
  with ASCII ≤ 0x7F and all multi-byte code units ≥ 0x80).
- Exact equivalence between `Encoding.utf8Decoder` / `Encoding.utf8DecodeWithoutBOM` /
  `Encoding.utf8Decode` and clean algebraic decoders, verifying well-founded `processQueue`
  rank decrease on every step (including `Restore` on invalid continuations and EOF truncation).
- UTF-8 round-trip (`utf8DecodeWithoutBOM (utf8Encode cs) = cs`), non-BOM-stripping for
  `utf8DecodeWithoutBOM`, single leading BOM-stripping for `utf8Decode`, and the
  `QueueConsumer` bridge `(Encoding.getEncoder .utf8).run cs = (utf8Encode cs, none, [])`.
-/

namespace Encoding.Proofs

open Encoding

/-! ## Bitwise & UInt8 Arithmetic Helpers -/

private theorem nat_shiftLeft_or_eq_add {k x : Nat} (hx : x < 2 ^ k) (a : Nat) :
    (a <<< k) ||| x = a * 2 ^ k + x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · simp only [show ¬(k ≤ i) by omega, decide_false, Bool.false_and, Bool.false_or,
      Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (a * 2 ^ k + x) / 2 ^ i = a * 2 ^ (k - i) + x / 2 ^ i := by
      have hk : a * 2 ^ k + x = x + a * 2 ^ (k - i) * 2 ^ i := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega), Nat.add_comm]
      rw [hk, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_comm]
    rw [hdiv]
    have hki : 2 ^ (k - i) = 2 ^ (k - i - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    rw [hki, ← Nat.mul_assoc, Nat.add_comm (a * 2 ^ (k - i - 1) * 2), Nat.add_mul_mod_self_right]
  · have hge : k ≤ i := by omega
    have hxbit : Nat.testBit x i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hge))
    simp only [hge, decide_true, Bool.true_and, hxbit, Bool.or_false,
      Nat.testBit_eq_decide_div_mod_eq]
    have hdiv1 : (a * 2 ^ k + x) / 2 ^ i = a / 2 ^ (i - k) := by
      have hk : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
      rw [hk, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [hdiv1]

private theorem nat_or_80_eq_add {x : Nat} (hx : x < 64) :
    ((0x80 : Nat) ||| x) = 0x80 + x := by
  have h1 : ((0x80 : Nat) ||| x) = (1 <<< 7) ||| x := rfl
  have h2 : (1 : Nat) * 2 ^ 7 = 0x80 := by decide
  rw [h1, nat_shiftLeft_or_eq_add (by omega : x < 2 ^ 7) 1, h2]

private theorem nat_and_63 (x : Nat) : x &&& (0x3F : Nat) = x % 64 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 6

private theorem nat_and_31 (x : Nat) : x &&& (0x1F : Nat) = x % 32 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 5

private theorem nat_and_15 (x : Nat) : x &&& (0xF : Nat) = x % 16 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 4

private theorem nat_and_7 (x : Nat) : x &&& (0x7 : Nat) = x % 8 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 3

private theorem uint8_toNat_ofNat_lt {n : Nat} (hn : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n < 2 ^ 8)]

private theorem uint8_ofNat_le_iff {n : Nat} (hn : n < 256) (hi : UInt8) :
    UInt8.ofNat n ≤ hi ↔ n ≤ hi.toNat := by
  rw [UInt8.le_iff_toNat_le, uint8_toNat_ofNat_lt hn]

private theorem le_uint8_ofNat_iff (lo : UInt8) {n : Nat} (hn : n < 256) :
    lo ≤ UInt8.ofNat n ↔ lo.toNat ≤ n := by
  rw [UInt8.le_iff_toNat_le, uint8_toNat_ofNat_lt hn]

private theorem uint8_ofNat_eq_iff {n : Nat} (hn : n < 256) (v : UInt8) :
    UInt8.ofNat n = v ↔ n = v.toNat := by
  constructor
  · intro h; have := congrArg UInt8.toNat h; simpa [uint8_toNat_ofNat_lt hn] using this
  · intro h; subst h; exact UInt8.ofNat_toNat

private theorem uint8_ofNat_ge_80 {n : Nat} (hlo : 128 ≤ n) (hhi : n < 256) :
    UInt8.ofNat n ≥ 0x80 := by
  change (0x80 : UInt8) ≤ UInt8.ofNat n
  rw [le_uint8_ofNat_iff 0x80 hhi]
  exact hlo

private theorem char_toNat_le_max (c : Char) : c.toNat ≤ 0x10FFFF := by
  have hv := c.valid
  simp only [Char.toNat]
  rcases hv with h1 | ⟨_, h2⟩ <;> omega

private theorem char_toNat_not_surrogate (c : Char) : c.toNat < 0xD800 ∨ 0xE000 ≤ c.toNat := by
  have hv := c.valid
  simp only [Char.toNat]
  rcases hv with h1 | ⟨h1, _⟩ <;> omega

private theorem char_ofNat_toNat_eq (c : Char) : Char.ofNat c.toNat = c := by
  simp [Char.ofNat_toNat]

/-! ## Algebraic UTF-8 Encoder Model & Compiled Equivalence -/

private theorem isASCIICodePoint_char_iff (c : Char) :
    Infra.isASCIICodePoint c = decide (c.toNat ≤ 0x7F) := by
  simp [Infra.isASCIICodePoint]

/-- Compiled `Encoding.utf8Encoder` agrees with `utf8EncodeCharList` on every character. -/
public theorem utf8Encoder_eq_utf8EncodeCharList (q : IOQueue Char) (c : Char) :
    utf8Encoder q (some c) = .items (utf8EncodeCharList c) := by
  have hmax : c.toNat ≤ 0x10FFFF := char_toNat_le_max c
  unfold utf8Encoder utf8EncodeCharList
  simp only [isASCIICodePoint_char_iff]
  by_cases h7f : c.toNat ≤ 0x7F
  · simp [h7f]
  · simp only [h7f, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hgt : 0x0080 ≤ c.toNat := by omega
    by_cases h7ff : c.toNat ≤ 0x7FF
    · have hpair :
          (if (0x0080 ≤ c.toNat && c.toNat ≤ 0x07FF) then (1, (0xC0 : Nat))
            else if (0x0800 ≤ c.toNat && c.toNat ≤ 0xFFFF) then (2, (0xE0 : Nat))
            else (3, (0xF0 : Nat))) = (1, 0xC0) := by
        simp only [hgt, h7ff, decide_true, Bool.and_self, ↓reduceIte]
      rw [hpair]; dsimp only
      simp only [h7ff, ↓reduceIte]
      rw [utf8Encoder.whileLoop_4]
      simp only [show (1 : Nat) > 0 by decide, ↓reduceIte]
      rw [utf8Encoder.whileLoop_4]
      simp only [show ¬((1 : Nat) - 1 > 0) by decide, ↓reduceIte]
      rw [show (6 * (1 - 1)) = 0 by decide, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
        show (2 : Nat) ^ (6 * 1) = 64 by decide, nat_and_63,
        nat_or_80_eq_add (Nat.mod_lt _ (by decide)), Nat.add_comm (c.toNat / 64) 0xC0]
      rfl
    · have h800 : 0x0800 ≤ c.toNat := by omega
      have hcond1 : (0x0080 ≤ c.toNat && c.toNat ≤ 0x07FF) = false := by
        by_cases h : (0x0080 ≤ c.toNat && c.toNat ≤ 0x07FF) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          omega
        · exact Bool.eq_false_iff.mpr h
      by_cases hffff : c.toNat ≤ 0xFFFF
      · have hpair :
            (if (0x0080 ≤ c.toNat && c.toNat ≤ 0x07FF) then (1, (0xC0 : Nat))
              else if (0x0800 ≤ c.toNat && c.toNat ≤ 0xFFFF) then (2, (0xE0 : Nat))
              else (3, (0xF0 : Nat))) = (2, 0xE0) := by
          simp only [hcond1, h800, hffff, decide_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        rw [hpair]; dsimp only
        simp only [h7ff, hffff, ↓reduceIte]
        rw [utf8Encoder.whileLoop_4]
        simp only [show (2 : Nat) > 0 by decide, ↓reduceIte]
        rw [utf8Encoder.whileLoop_4]
        simp only [show (2 : Nat) - 1 > 0 by decide, ↓reduceIte]
        rw [utf8Encoder.whileLoop_4]
        simp only [show ¬((2 : Nat) - 1 - 1 > 0) by decide, ↓reduceIte]
        simp only [Nat.shiftRight_eq_div_pow, nat_and_63,
          nat_or_80_eq_add (Nat.mod_lt _ (by decide))]
        rw [show (2 : Nat) ^ (6 * 2) = 4096 by decide,
          show (2 : Nat) ^ (6 * (2 - 1)) = 64 by decide,
          show (2 : Nat) ^ (6 * (2 - 1 - 1)) = 1 by decide,
          Nat.div_one, Nat.add_comm (c.toNat / 4096) 0xE0]
        rfl
      · have hcond2 : (0x0800 ≤ c.toNat && c.toNat ≤ 0xFFFF) = false := by
          by_cases h : (0x0800 ≤ c.toNat && c.toNat ≤ 0xFFFF) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            omega
          · exact Bool.eq_false_iff.mpr h
        have hpair :
            (if (0x0080 ≤ c.toNat && c.toNat ≤ 0x07FF) then (1, (0xC0 : Nat))
              else if (0x0800 ≤ c.toNat && c.toNat ≤ 0xFFFF) then (2, (0xE0 : Nat))
              else (3, (0xF0 : Nat))) = (3, 0xF0) := by
          simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte]
        rw [hpair]; dsimp only
        simp only [h7ff, hffff, ↓reduceIte]
        rw [utf8Encoder.whileLoop_4]
        simp only [show (3 : Nat) > 0 by decide, ↓reduceIte]
        rw [utf8Encoder.whileLoop_4]
        simp only [show (3 : Nat) - 1 > 0 by decide, ↓reduceIte]
        rw [utf8Encoder.whileLoop_4]
        simp only [show (3 : Nat) - 1 - 1 > 0 by decide, ↓reduceIte]
        rw [utf8Encoder.whileLoop_4]
        simp only [show ¬((3 : Nat) - 1 - 1 - 1 > 0) by decide, ↓reduceIte]
        simp only [Nat.shiftRight_eq_div_pow, nat_and_63,
          nat_or_80_eq_add (Nat.mod_lt _ (by decide))]
        rw [show (2 : Nat) ^ (6 * 3) = 262144 by decide,
          show (2 : Nat) ^ (6 * (3 - 1)) = 4096 by decide,
          show (2 : Nat) ^ (6 * (3 - 1 - 1)) = 64 by decide,
          show (2 : Nat) ^ (6 * (3 - 1 - 1 - 1)) = 1 by decide,
          Nat.div_one, Nat.add_comm (c.toNat / 262144) 0xF0]
        rfl

@[simp] public theorem utf8Encoder_none (q : IOQueue Char) :
    utf8Encoder q none = .finished := rfl

public theorem utf8EncodeCharList_nonempty_and_range (c : Char) :
    utf8EncodeCharList c ≠ [] ∧
    (c.toNat ≤ 0x7F → utf8EncodeCharList c = [UInt8.ofNat c.toNat]) ∧
    (c.toNat > 0x7F → ∀ b ∈ utf8EncodeCharList c, b ≥ 0x80) := by
  have hmax : c.toNat ≤ 0x10FFFF := char_toNat_le_max c
  unfold utf8EncodeCharList
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : c.toNat ≤ 0x7F
    · simp [h1]
    · by_cases h2 : c.toNat ≤ 0x7FF
      · simp [h1, h2]
      · by_cases h3 : c.toNat ≤ 0xFFFF <;> simp [h1, h2, h3]
  · intro h; simp [h]
  · intro hgt b hb
    have hnot : ¬(c.toNat ≤ 0x7F) := by omega
    simp only [hnot, ↓reduceIte] at hb
    by_cases h7ff : c.toNat ≤ 0x7FF
    · simp only [h7ff, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact uint8_ofNat_ge_80 (by omega) (by omega)
      · exact uint8_ofNat_ge_80 (by omega) (by omega)
    · simp only [h7ff, ↓reduceIte] at hb
      by_cases hffff : c.toNat ≤ 0xFFFF
      · simp only [hffff, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> exact uint8_ofNat_ge_80 (by omega) (by omega)
      · simp only [hffff, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> exact uint8_ofNat_ge_80 (by omega) (by omega)

public theorem utf8EncodeCharList_bom :
    utf8EncodeCharList '\uFEFF' = [0xEF, 0xBB, 0xBF] := by
  decide

public theorem utf8EncodeList_bom_prefix_iff (cs : List Char) :
    (∃ rest, utf8EncodeList cs = 0xEF :: 0xBB :: 0xBF :: rest) ↔
    ∃ tail, cs = '\uFEFF' :: tail := by
  constructor
  · rintro ⟨rest, h⟩
    cases cs with
    | nil => simp [utf8EncodeList] at h
    | cons c tail =>
      have hmax := char_toNat_le_max c
      simp only [utf8EncodeList, List.flatMap_cons] at h
      by_cases h1 : c.toNat ≤ 0x7F
      · simp only [utf8EncodeCharList, h1, ↓reduceIte, List.singleton_append, List.cons.injEq] at h
        have hto := congrArg UInt8.toNat h.1
        rw [uint8_toNat_ofNat_lt (by omega)] at hto
        have heff : (0xEF : UInt8).toNat = 0xEF := rfl
        omega
      · by_cases h2 : c.toNat ≤ 0x7FF
        · simp only [utf8EncodeCharList, h1, h2, ↓reduceIte, List.cons_append, List.nil_append,
            List.cons.injEq] at h
          have hto := congrArg UInt8.toNat h.1
          rw [uint8_toNat_ofNat_lt (by omega)] at hto
          have heff : (0xEF : UInt8).toNat = 0xEF := rfl
          omega
        · by_cases h3 : c.toNat ≤ 0xFFFF
          · simp only [utf8EncodeCharList, h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append,
              List.cons.injEq] at h
            have h0 := congrArg UInt8.toNat h.1
            have h1' := congrArg UInt8.toNat h.2.1
            have h2' := congrArg UInt8.toNat h.2.2.1
            rw [uint8_toNat_ofNat_lt (by omega)] at h0
            rw [uint8_toNat_ofNat_lt (by omega)] at h1'
            rw [uint8_toNat_ofNat_lt (by omega)] at h2'
            have he0 : (0xEF : UInt8).toNat = 0xEF := rfl
            have he1 : (0xBB : UInt8).toNat = 0xBB := rfl
            have he2 : (0xBF : UInt8).toNat = 0xBF := rfl
            have hfeff : c.toNat = 0xFEFF := by omega
            have hc : c = '\uFEFF' := by rw [← char_ofNat_toNat_eq c, hfeff]
            exact ⟨tail, by subst hc; rfl⟩
          · simp only [utf8EncodeCharList, h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append,
              List.cons.injEq] at h
            have h0 := congrArg UInt8.toNat h.1
            rw [uint8_toNat_ofNat_lt (by omega)] at h0
            have heff : (0xEF : UInt8).toNat = 0xEF := rfl
            omega
  · rintro ⟨tail, rfl⟩
    exact ⟨utf8EncodeList tail, by simp [utf8EncodeList, utf8EncodeCharList_bom]⟩

/-! ## `processQueue`, `getEncoder .utf8`, `encode`, `utf8Encode`, `encodeOrFail` Equivalence -/

private theorem processQueue_utf8Encoder_step (mode : ErrorMode) (cs : List Char) (out : List UInt8) :
    processQueue (getEncoder .utf8) cs out mode processAnItem =
      (.finished, [], out ++ utf8EncodeList cs, getEncoder .utf8) := by
  induction cs generalizing out with
  | nil =>
    rw [processQueue.eq_1]
    simp [IOQueue.read, processAnItem, CodecHandler.runStep, getEncoder, mkEncodingEncoder,
      Encoder.ofStep, QueuePush.pushVal, utf8Encoder_none, utf8EncodeList]
  | cons c cs ih =>
    rw [processQueue.eq_1]
    have hstep : CodecHandler.runStep (getEncoder .utf8) cs (some c) =
        (.items (utf8EncodeCharList c), cs, getEncoder .utf8) := by
      simp [CodecHandler.runStep, getEncoder, mkEncodingEncoder, Encoder.ofStep,
        utf8Encoder_eq_utf8EncodeCharList]
    have hrank : CodecHandler.rank (getEncoder .utf8) cs <
        CodecHandler.rank (getEncoder .utf8) (c :: cs) := by
      simp [CodecHandler.rank]
    simp only [IOQueue.read, processAnItem, hstep, QueuePush.pushVal, hrank, ↓reduceDIte]
    rw [ih (out ++ utf8EncodeCharList c)]
    simp [utf8EncodeList, List.flatMap_cons, List.append_assoc]

public theorem encode_utf8_eq (cs : List Char) (out : List UInt8) :
    encode cs .utf8 out = out ++ utf8EncodeList cs := by
  unfold encode
  dsimp only
  rw [processQueue_utf8Encoder_step .html cs out]

public theorem utf8Encode_eq_append (cs : List Char) (out : List UInt8) :
    utf8Encode cs out = out ++ utf8EncodeList cs := by
  unfold utf8Encode
  exact encode_utf8_eq cs out

@[simp] public theorem utf8Encode_eq_utf8EncodeList (cs : List Char) :
    utf8Encode cs = utf8EncodeList cs := by
  simpa using utf8Encode_eq_append cs []

public theorem utf8Encode_string (s : String) :
    utf8Encode s.toList = utf8EncodeString s := by
  rw [utf8Encode_eq_utf8EncodeList]
  rfl

/-- `QueueConsumer` execution lemma for `URL.Proofs.SpecBridge`. -/
public theorem getEncoder_utf8_run (cs : List Char) :
    (getEncoder .utf8).run cs = (utf8Encode cs, none, []) := by
  rw [utf8Encode_eq_utf8EncodeList]
  unfold getEncoder mkEncodingEncoder Encoder.ofStep
  dsimp only
  induction cs with
  | nil => simp [utf8EncodeList]
  | cons c cs ih =>
    simp only [handlerToQueueConsumer_cons, utf8Encoder_eq_utf8EncodeCharList, ih,
      utf8EncodeList, List.flatMap_cons]

public theorem encodeOrFail_utf8 (cs : List Char) (out : List UInt8) :
    encodeOrFail cs (getEncoder .utf8) out = (none, out ++ utf8Encode cs, []) := by
  unfold encodeOrFail
  rw [processQueue_utf8Encoder_step .fatal cs out]
  simp [QueuePush.pushVal, utf8Encode_eq_utf8EncodeList]

/-! ## Algebraic UTF-8 Decoder Model & `utf8Decoder` Equivalence -/

private def utf8DecInst (st : UTF8DecoderState) : HandlerInstance UInt8 Char UTF8DecoderState :=
  { state := st
    step := utf8Decoder
    rank := fun q s => 2 * q.length + (if s.utf8BytesNeeded > 0 then 1 else 0) }

private theorem utf8DecInst_default_eq :
    mkDecoderFrom Encoding.utf8
      (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0)) =
      utf8DecInst {} := rfl

private def utf8DecRank (st : UTF8DecoderState) (q : List UInt8) : Nat :=
  2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0)

/-- Clean algebraic UTF-8 state-machine decoder (`encoding.bs` `UTF-8 decoder`, replacement mode). -/
def utf8DecodeAux (st : UTF8DecoderState) (bs : List UInt8) : List Char :=
  let (item, rest) := IOQueue.read bs
  let (res, nextIn, nextSt) := utf8Decoder st rest item
  match res with
  | .finished => []
  | .items cs =>
    if _h : utf8DecRank nextSt nextIn < utf8DecRank st bs then
      cs ++ utf8DecodeAux nextSt nextIn
    else cs
  | .error _ =>
    if _h : utf8DecRank nextSt nextIn < utf8DecRank st bs then
      '\uFFFD' :: utf8DecodeAux nextSt nextIn
    else ['\uFFFD']
  | .cont =>
    if _h : utf8DecRank nextSt nextIn < utf8DecRank st bs then
      utf8DecodeAux nextSt nextIn
    else []
termination_by utf8DecRank st bs

/-- Algebraic BOM-preserving UTF-8 byte decoder (`UTF-8 decode without BOM`). -/
def utf8DecodeList (bs : List UInt8) : List Char :=
  utf8DecodeAux {} bs

/-- Algebraic BOM-stripping UTF-8 byte decoder (`UTF-8 decode`). -/
def utf8DecodeWithBOMList (bs : List UInt8) : List Char :=
  if bs.take 3 == [0xEF, 0xBB, 0xBF] then
    utf8DecodeList (bs.drop 3)
  else
    utf8DecodeList bs

private theorem utf8Decoder_nextIn_when_zero (st : UTF8DecoderState)
    (h0 : st.utf8BytesNeeded = 0) (b : UInt8) (rest : IOQueue UInt8) :
    (utf8Decoder st rest (some b)).2.1 = rest := by
  have hbeq : (st.utf8BytesNeeded == 0) = true := beq_iff_eq.mpr h0
  simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hbeq]
  repeat (first | split | rfl)

private theorem utf8Decoder_rank_decreases
    (st : UTF8DecoderState) (bs : List UInt8) :
    let (item, rest) := IOQueue.read bs
    let (res, nextIn, nextSt) := utf8Decoder st rest item
    res ≠ .finished → utf8DecRank nextSt nextIn < utf8DecRank st bs := by
  cases bs with
  | nil =>
    simp only [IOQueue.read, utf8Decoder, Option.isNone_none, Bool.true_and, utf8DecRank]
    by_cases h0 : st.utf8BytesNeeded = 0
    · simp [h0]
    · have hpos : 0 < st.utf8BytesNeeded := Nat.pos_of_ne_zero h0
      have hne : (st.utf8BytesNeeded != 0) = true := by simp [h0]
      simp [hne, hpos]
  | cons b rest =>
    simp only [IOQueue.read, utf8DecRank]
    by_cases h0 : st.utf8BytesNeeded = 0
    · intro _
      have hnext := utf8Decoder_nextIn_when_zero st h0 b rest
      rw [hnext]
      simp only [List.length_cons, h0, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]
      by_cases hneed : (utf8Decoder st rest (some b)).2.2.utf8BytesNeeded > 0 <;>
        simp [hneed] <;> omega
    · have hpos : 0 < st.utf8BytesNeeded := Nat.pos_of_ne_zero h0
      have hbeq : (st.utf8BytesNeeded == 0) = false := beq_false_of_ne h0
      simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, hbeq, List.length_cons, hpos]
      split
      · intro _; simp [IOQueue.prepend]
      · by_cases hdone : (st.utf8BytesSeen + 1 != st.utf8BytesNeeded) = true
        · simp only [hdone, ↓reduceIte, hpos]
          intro _; omega
        · simp only [hdone, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
          intro _; omega

private theorem utf8DecodeAux_step_cons_of (st : UTF8DecoderState) (b : UInt8) (rest : List UInt8)
    {res : HandlerResult Char} {nextIn : IOQueue UInt8} {nextSt : UTF8DecoderState}
    (hstep : utf8Decoder st rest (some b) = (res, nextIn, nextSt)) :
    utf8DecodeAux st (b :: rest) =
      match res with
      | .finished => []
      | .items cs => cs ++ utf8DecodeAux nextSt nextIn
      | .error _ => '\uFFFD' :: utf8DecodeAux nextSt nextIn
      | .cont => utf8DecodeAux nextSt nextIn := by
  have hdec := utf8Decoder_rank_decreases st (b :: rest)
  simp only [IOQueue.read, hstep] at hdec
  rw [utf8DecodeAux.eq_1]
  simp only [IOQueue.read, hstep]
  cases res with
  | finished => rfl
  | items cs =>
    have hlt := hdec (by simp)
    simp [hlt]
  | error cp? =>
    have hlt := hdec (by simp)
    simp [hlt]
  | cont =>
    have hlt := hdec (by simp)
    simp [hlt]

private theorem utf8DecodeAux_step_cons_items (st : UTF8DecoderState) (b : UInt8) (rest : List UInt8)
    {cs : List Char} {nextIn : IOQueue UInt8} {nextSt : UTF8DecoderState}
    (hstep : utf8Decoder st rest (some b) = (.items cs, nextIn, nextSt)) :
    utf8DecodeAux st (b :: rest) = cs ++ utf8DecodeAux nextSt nextIn :=
  utf8DecodeAux_step_cons_of st b rest hstep

private theorem utf8DecodeAux_step_cons_cont (st : UTF8DecoderState) (b : UInt8) (rest : List UInt8)
    {nextIn : IOQueue UInt8} {nextSt : UTF8DecoderState}
    (hstep : utf8Decoder st rest (some b) = (.cont, nextIn, nextSt)) :
    utf8DecodeAux st (b :: rest) = utf8DecodeAux nextSt nextIn :=
  utf8DecodeAux_step_cons_of st b rest hstep

private theorem utf8DecodeAux_nil (st : UTF8DecoderState) :
    utf8DecodeAux st [] = if st.utf8BytesNeeded = 0 then [] else ['\uFFFD'] := by
  rw [utf8DecodeAux.eq_1]
  by_cases h : st.utf8BytesNeeded = 0
  · simp [IOQueue.read, utf8Decoder, h]
  · have hpos : st.utf8BytesNeeded > 0 := Nat.pos_of_ne_zero h
    have hne : (st.utf8BytesNeeded != 0) = true := by simp [h]
    have hlt : utf8DecRank { st with utf8BytesNeeded := 0 } [] < utf8DecRank st [] := by
      simp [utf8DecRank, hpos]
    simp only [IOQueue.read, utf8Decoder, Option.isNone_none, Bool.true_and, hne, ↓reduceIte, hlt,
      ↓reduceDIte, h]
    rw [utf8DecodeAux.eq_1]
    simp [IOQueue.read, utf8Decoder]

private theorem processAnItem_utf8Dec_nil_zero (st : UTF8DecoderState)
    (h0 : st.utf8BytesNeeded = 0) (out : List Char) :
    processAnItem (none : Option UInt8) (utf8DecInst st) [] out .replacement =
      (.finished, [], out, utf8DecInst st) := by
  have hne : (st.utf8BytesNeeded != 0) = false := by simp [h0]
  simp [processAnItem, CodecHandler.runStep, utf8DecInst, utf8Decoder, hne, QueuePush.pushVal]

private theorem processAnItem_utf8Dec_nil_pos (st : UTF8DecoderState)
    (h0 : st.utf8BytesNeeded ≠ 0) (out : List Char) :
    processAnItem (none : Option UInt8) (utf8DecInst st) [] out .replacement =
      (.cont, [], out ++ ['\uFFFD'], utf8DecInst { st with utf8BytesNeeded := 0 }) := by
  have hne : (st.utf8BytesNeeded != 0) = true := by simp [h0]
  simp [processAnItem, CodecHandler.runStep, utf8DecInst, utf8Decoder, hne, QueuePush.pushVal]

private theorem processAnItem_utf8Dec_cons_finished (st : UTF8DecoderState) (b : UInt8)
    (rest : List UInt8) (out : List Char) {nextIn : IOQueue UInt8} {nextSt : UTF8DecoderState}
    (hstep : utf8Decoder st rest (some b) = (.finished, nextIn, nextSt)) :
    processAnItem (some b) (utf8DecInst st) rest out .replacement =
      (.finished, nextIn, out, utf8DecInst nextSt) := by
  simp [processAnItem, CodecHandler.runStep, utf8DecInst, hstep, QueuePush.pushVal]

private theorem processAnItem_utf8Dec_cons_items (st : UTF8DecoderState) (b : UInt8)
    (rest : List UInt8) (out cs : List Char) {nextIn : IOQueue UInt8} {nextSt : UTF8DecoderState}
    (hstep : utf8Decoder st rest (some b) = (.items cs, nextIn, nextSt)) :
    processAnItem (some b) (utf8DecInst st) rest out .replacement =
      (.cont, nextIn, out ++ cs, utf8DecInst nextSt) := by
  simp [processAnItem, CodecHandler.runStep, utf8DecInst, hstep, QueuePush.pushVal]

private theorem processAnItem_utf8Dec_cons_error (st : UTF8DecoderState) (b : UInt8)
    (rest : List UInt8) (out : List Char) (cp? : Option Char)
    {nextIn : IOQueue UInt8} {nextSt : UTF8DecoderState}
    (hstep : utf8Decoder st rest (some b) = (.error cp?, nextIn, nextSt)) :
    processAnItem (some b) (utf8DecInst st) rest out .replacement =
      (.cont, nextIn, out ++ ['\uFFFD'], utf8DecInst nextSt) := by
  simp [processAnItem, CodecHandler.runStep, utf8DecInst, hstep, QueuePush.pushVal]

private theorem processAnItem_utf8Dec_cons_cont (st : UTF8DecoderState) (b : UInt8)
    (rest : List UInt8) (out : List Char) {nextIn : IOQueue UInt8} {nextSt : UTF8DecoderState}
    (hstep : utf8Decoder st rest (some b) = (.cont, nextIn, nextSt)) :
    processAnItem (some b) (utf8DecInst st) rest out .replacement =
      (.cont, nextIn, out, utf8DecInst nextSt) := by
  simp [processAnItem, CodecHandler.runStep, utf8DecInst, hstep]

private theorem utf8Decoder_some_ne_finished (st : UTF8DecoderState) (rest : IOQueue UInt8)
    (b : UInt8) : (utf8Decoder st rest (some b)).1 ≠ .finished := by
  simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  repeat (first | split | (intro h; cases h))

private theorem processQueue_utf8Decoder_full (st : UTF8DecoderState) (bs : List UInt8)
    (out : List Char) :
    let r := processQueue (utf8DecInst st) bs out .replacement processAnItem
    r.1 = .finished ∧ r.2.1 = [] ∧ r.2.2.1 = out ++ utf8DecodeAux st bs := by
  have hmain : ∀ n st bs out, utf8DecRank st bs = n →
      let r := processQueue (utf8DecInst st) bs out .replacement processAnItem
      r.1 = .finished ∧ r.2.1 = [] ∧ r.2.2.1 = out ++ utf8DecodeAux st bs := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro st bs out hr
      rw [processQueue.eq_1]
      cases bs with
      | nil =>
        rw [utf8DecodeAux_nil]
        by_cases h0 : st.utf8BytesNeeded = 0
        · simp only [IOQueue.read, processAnItem_utf8Dec_nil_zero st h0 out, h0, ↓reduceIte,
            List.append_nil, and_self]
        · have hpos : st.utf8BytesNeeded > 0 := Nat.pos_of_ne_zero h0
          have hrank : CodecHandler.rank (utf8DecInst { st with utf8BytesNeeded := 0 }) [] <
              CodecHandler.rank (utf8DecInst st) [] := by
            simp [CodecHandler.rank, utf8DecInst, hpos]
          simp only [IOQueue.read, processAnItem_utf8Dec_nil_pos st h0 out, hrank, ↓reduceDIte, h0,
            ↓reduceIte]
          rw [processQueue.eq_1]
          simp only [IOQueue.read,
            processAnItem_utf8Dec_nil_zero { st with utf8BytesNeeded := 0 } rfl, and_self]
      | cons b rest =>
        obtain ⟨res, nextIn, nextSt, hstep⟩ :
            ∃ res nextIn nextSt, utf8Decoder st rest (some b) = (res, nextIn, nextSt) :=
          ⟨_, _, _, rfl⟩
        rw [utf8DecodeAux_step_cons_of st b rest hstep]
        have hdec := utf8Decoder_rank_decreases st (b :: rest)
        simp only [IOQueue.read, hstep] at hdec
        cases res with
        | finished =>
          exfalso
          have hne := utf8Decoder_some_ne_finished st rest b
          rw [hstep] at hne
          exact hne rfl
        | items cs =>
          have hlt : utf8DecRank nextSt nextIn < n := by
            rw [← hr]; exact hdec (by simp)
          have hrank : CodecHandler.rank (utf8DecInst nextSt) nextIn <
              CodecHandler.rank (utf8DecInst st) (b :: rest) := by
            change utf8DecRank nextSt nextIn < utf8DecRank st (b :: rest)
            rw [hr]; exact hlt
          simp only [IOQueue.read, processAnItem_utf8Dec_cons_items st b rest out cs hstep,
            hrank, ↓reduceDIte]
          rcases ih _ hlt nextSt nextIn (out ++ cs) rfl with ⟨hf, hd, ho⟩
          exact ⟨hf, hd, by rw [ho, List.append_assoc]⟩
        | error cp? =>
          have hlt : utf8DecRank nextSt nextIn < n := by
            rw [← hr]; exact hdec (by simp)
          have hrank : CodecHandler.rank (utf8DecInst nextSt) nextIn <
              CodecHandler.rank (utf8DecInst st) (b :: rest) := by
            change utf8DecRank nextSt nextIn < utf8DecRank st (b :: rest)
            rw [hr]; exact hlt
          simp only [IOQueue.read, processAnItem_utf8Dec_cons_error st b rest out cp? hstep,
            hrank, ↓reduceDIte]
          rcases ih _ hlt nextSt nextIn (out ++ ['\uFFFD']) rfl with ⟨hf, hd, ho⟩
          exact ⟨hf, hd, by simpa [List.append_assoc] using ho⟩
        | cont =>
          have hlt : utf8DecRank nextSt nextIn < n := by
            rw [← hr]; exact hdec (by simp)
          have hrank : CodecHandler.rank (utf8DecInst nextSt) nextIn <
              CodecHandler.rank (utf8DecInst st) (b :: rest) := by
            change utf8DecRank nextSt nextIn < utf8DecRank st (b :: rest)
            rw [hr]; exact hlt
          simp only [IOQueue.read, processAnItem_utf8Dec_cons_cont st b rest out hstep,
            hrank, ↓reduceDIte]
          exact ih _ hlt nextSt nextIn out rfl
  exact hmain (utf8DecRank st bs) st bs out rfl

/-- Compiled `processQueue` running `utf8Decoder` in replacement mode matches `utf8DecodeAux`. -/
theorem processQueue_utf8Decoder_eq (st : UTF8DecoderState) (bs : List UInt8) (out : List Char) :
    (processQueue (utf8DecInst st) bs out .replacement processAnItem).2.2.1 =
      out ++ utf8DecodeAux st bs :=
  (processQueue_utf8Decoder_full st bs out).2.2

private theorem prod4_out_eq
    (p : HandlerResult Char × IOQueue UInt8 × IOQueue Char × HandlerInstance UInt8 Char UTF8DecoderState)
    (exp : IOQueue Char) (h : p.2.2.1 = exp) :
    (match p with | (_, _, x, _) => x) = exp := by
  rcases p with ⟨_, _, x, _⟩
  exact h

theorem utf8DecodeWithoutBOM_eq (bs : List UInt8) (out : List Char) :
    utf8DecodeWithoutBOM bs out = out ++ utf8DecodeList bs := by
  unfold utf8DecodeWithoutBOM
  rw [utf8DecInst_default_eq]
  exact prod4_out_eq _ _ (processQueue_utf8Decoder_eq {} bs out)

@[simp] theorem utf8DecodeWithoutBOM_nil_eq (bs : List UInt8) :
    utf8DecodeWithoutBOM bs = utf8DecodeList bs := by
  simpa using utf8DecodeWithoutBOM_eq bs []

theorem utf8Decode_eq (bs : List UInt8) (out : List Char) :
    utf8Decode bs out = out ++ utf8DecodeWithBOMList bs := by
  unfold utf8Decode utf8DecodeWithBOMList IOQueue.peekN IOQueue.readN
  dsimp only
  rw [utf8DecInst_default_eq]
  split
  · exact prod4_out_eq _ _ (processQueue_utf8Decoder_eq {} (bs.drop 3) out)
  · exact prod4_out_eq _ _ (processQueue_utf8Decoder_eq {} bs out)

@[simp] theorem utf8Decode_nil_eq (bs : List UInt8) :
    utf8Decode bs = utf8DecodeWithBOMList bs := by
  simpa using utf8Decode_eq bs []

public theorem processQueue_utf8Decoder_finished (bs : List UInt8) (out : List Char) :
    (processQueue
      (mkDecoderFrom Encoding.utf8
        (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0)))
      bs out .replacement processAnItem).1 = .finished := by
  rw [utf8DecInst_default_eq]
  exact (processQueue_utf8Decoder_full {} bs out).1

public theorem processQueue_utf8Decoder_drains (bs : List UInt8) (out : List Char) :
    (processQueue
      (mkDecoderFrom Encoding.utf8
        (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0)))
      bs out .replacement processAnItem).2.1 = [] := by
  rw [utf8DecInst_default_eq]
  exact (processQueue_utf8Decoder_full {} bs out).2.1

public theorem processQueue_utf8Decoder_out (bs : List UInt8) (out : List Char) :
    (processQueue
      (mkDecoderFrom Encoding.utf8
        (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0)))
      bs out .replacement processAnItem).2.2.1 = out ++ utf8DecodeWithoutBOM bs := by
  rw [utf8DecInst_default_eq, (processQueue_utf8Decoder_full {} bs out).2.2,
    utf8DecodeWithoutBOM_nil_eq, utf8DecodeList]

public theorem utf8DecodeWithoutBOM_append (bs : List UInt8) (out : List Char) :
    utf8DecodeWithoutBOM bs out = out ++ utf8DecodeWithoutBOM bs := by
  rw [utf8DecodeWithoutBOM_eq, utf8DecodeWithoutBOM_nil_eq]

public theorem utf8Decode_append (bs : List UInt8) (out : List Char) :
    utf8Decode bs out = out ++ utf8Decode bs := by
  rw [utf8Decode_eq, utf8Decode_nil_eq]

/-! ## UTF-8 Round-Trip & BOM Semantics Theorems -/

private theorem utf8Decoder_cont_step
    (cp seen needed : Nat) (lo hi b : UInt8) (rest : List UInt8)
    (hne : needed ≠ 0) (hb : (lo ≤ b && b ≤ hi) = true) :
    utf8Decoder
        { utf8CodePoint := cp, utf8BytesSeen := seen, utf8BytesNeeded := needed,
          utf8LowerBoundary := lo, utf8UpperBoundary := hi }
        rest (some b) =
      let nextCP := (cp <<< 6) ||| (b.toNat &&& 0x3F)
      let nextSeen := seen + 1
      if nextSeen != needed then
        (.cont, rest, { utf8CodePoint := nextCP, utf8BytesSeen := nextSeen,
                        utf8BytesNeeded := needed, utf8LowerBoundary := 0x80,
                        utf8UpperBoundary := 0xBF })
      else
        (.items [Char.ofNat nextCP], rest,
          { utf8CodePoint := 0, utf8BytesSeen := 0, utf8BytesNeeded := 0,
            utf8LowerBoundary := 0x80, utf8UpperBoundary := 0xBF }) := by
  have hbeq0 : (needed == 0) = false := beq_false_of_ne hne
  simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hbeq0, hb, Bool.not_true]

private theorem utf8DecodeAux_step_cont2 (cp0 : Nat) (lo hi b1 b2 : UInt8) (rest : List UInt8)
    (h1 : (lo ≤ b1 && b1 ≤ hi) = true) (h2 : ((0x80 : UInt8) ≤ b2 && b2 ≤ (0xBF : UInt8)) = true) :
    utf8DecodeAux { utf8CodePoint := cp0, utf8BytesSeen := 0, utf8BytesNeeded := 2,
                    utf8LowerBoundary := lo, utf8UpperBoundary := hi } (b1 :: b2 :: rest) =
      Char.ofNat ((((cp0 <<< 6) ||| (b1.toNat &&& 0x3F)) <<< 6) ||| (b2.toNat &&& 0x3F)) ::
        utf8DecodeAux {} rest := by
  have hstep1 :
      utf8Decoder
        { utf8CodePoint := cp0, utf8BytesSeen := 0, utf8BytesNeeded := 2,
          utf8LowerBoundary := lo, utf8UpperBoundary := hi }
        (b2 :: rest) (some b1) =
      (.cont, b2 :: rest,
        { utf8CodePoint := (cp0 <<< 6) ||| (b1.toNat &&& 0x3F), utf8BytesSeen := 1,
          utf8BytesNeeded := 2, utf8LowerBoundary := 0x80, utf8UpperBoundary := 0xBF }) := by
    rw [utf8Decoder_cont_step _ 0 2 _ _ b1 (b2 :: rest) (by decide) h1]
    rfl
  have hstep2 :
      utf8Decoder
        { utf8CodePoint := (cp0 <<< 6) ||| (b1.toNat &&& 0x3F), utf8BytesSeen := 1,
          utf8BytesNeeded := 2, utf8LowerBoundary := 0x80, utf8UpperBoundary := 0xBF }
        rest (some b2) =
      (.items [Char.ofNat ((((cp0 <<< 6) ||| (b1.toNat &&& 0x3F)) <<< 6) ||| (b2.toNat &&& 0x3F))],
        rest, {}) := by
    rw [utf8Decoder_cont_step _ 1 2 0x80 0xBF b2 rest (by decide) h2]
    rfl
  rw [utf8DecodeAux_step_cons_cont _ _ _ hstep1, utf8DecodeAux_step_cons_items _ _ _ hstep2]
  rfl

private theorem utf8DecodeAux_step_cont3 (cp0 : Nat) (lo hi b1 b2 b3 : UInt8) (rest : List UInt8)
    (h1 : (lo ≤ b1 && b1 ≤ hi) = true)
    (h2 : ((0x80 : UInt8) ≤ b2 && b2 ≤ (0xBF : UInt8)) = true)
    (h3 : ((0x80 : UInt8) ≤ b3 && b3 ≤ (0xBF : UInt8)) = true) :
    utf8DecodeAux { utf8CodePoint := cp0, utf8BytesSeen := 0, utf8BytesNeeded := 3,
                    utf8LowerBoundary := lo, utf8UpperBoundary := hi } (b1 :: b2 :: b3 :: rest) =
      Char.ofNat ((((((cp0 <<< 6) ||| (b1.toNat &&& 0x3F)) <<< 6) ||| (b2.toNat &&& 0x3F)) <<< 6) |||
        (b3.toNat &&& 0x3F)) :: utf8DecodeAux {} rest := by
  have hstep1 :
      utf8Decoder
        { utf8CodePoint := cp0, utf8BytesSeen := 0, utf8BytesNeeded := 3,
          utf8LowerBoundary := lo, utf8UpperBoundary := hi }
        (b2 :: b3 :: rest) (some b1) =
      (.cont, b2 :: b3 :: rest,
        { utf8CodePoint := (cp0 <<< 6) ||| (b1.toNat &&& 0x3F), utf8BytesSeen := 1,
          utf8BytesNeeded := 3, utf8LowerBoundary := 0x80, utf8UpperBoundary := 0xBF }) := by
    rw [utf8Decoder_cont_step _ 0 3 _ _ b1 (b2 :: b3 :: rest) (by decide) h1]
    rfl
  have hstep2 :
      utf8Decoder
        { utf8CodePoint := (cp0 <<< 6) ||| (b1.toNat &&& 0x3F), utf8BytesSeen := 1,
          utf8BytesNeeded := 3, utf8LowerBoundary := 0x80, utf8UpperBoundary := 0xBF }
        (b3 :: rest) (some b2) =
      (.cont, b3 :: rest,
        { utf8CodePoint := (((cp0 <<< 6) ||| (b1.toNat &&& 0x3F)) <<< 6) ||| (b2.toNat &&& 0x3F),
          utf8BytesSeen := 2, utf8BytesNeeded := 3, utf8LowerBoundary := 0x80,
          utf8UpperBoundary := 0xBF }) := by
    rw [utf8Decoder_cont_step _ 1 3 0x80 0xBF b2 (b3 :: rest) (by decide) h2]
    rfl
  have hstep3 :
      utf8Decoder
        { utf8CodePoint := (((cp0 <<< 6) ||| (b1.toNat &&& 0x3F)) <<< 6) ||| (b2.toNat &&& 0x3F),
          utf8BytesSeen := 2, utf8BytesNeeded := 3, utf8LowerBoundary := 0x80,
          utf8UpperBoundary := 0xBF }
        rest (some b3) =
      (.items [Char.ofNat ((((((cp0 <<< 6) ||| (b1.toNat &&& 0x3F)) <<< 6) |||
        (b2.toNat &&& 0x3F)) <<< 6) ||| (b3.toNat &&& 0x3F))], rest, {}) := by
    rw [utf8Decoder_cont_step _ 2 3 0x80 0xBF b3 rest (by decide) h3]
    rfl
  rw [utf8DecodeAux_step_cons_cont _ _ _ hstep1,
    utf8DecodeAux_step_cons_cont _ _ _ hstep2,
    utf8DecodeAux_step_cons_items _ _ _ hstep3]
  rfl

private theorem utf8DecodeAux_encodeChar_append (c : Char) (rest : List UInt8) :
    utf8DecodeAux {} (utf8EncodeCharList c ++ rest) = c :: utf8DecodeAux {} rest := by
  have hmax : c.toNat ≤ 0x10FFFF := char_toNat_le_max c
  unfold utf8EncodeCharList
  by_cases h1 : c.toNat ≤ 0x7F
  · simp only [h1, ↓reduceIte, List.singleton_append]
    have hb0 : ((0x00 : UInt8) ≤ UInt8.ofNat c.toNat &&
        UInt8.ofNat c.toNat ≤ (0x7F : UInt8)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, le_uint8_ofNat_iff _ (by omega : c.toNat < 256),
        uint8_ofNat_le_iff (by omega : c.toNat < 256), UInt8.toNat_ofNat]
      omega
    have hstep : utf8Decoder {} rest (some (UInt8.ofNat c.toNat)) = (.items [c], rest, {}) := by
      simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, hb0, uint8_toNat_ofNat_lt (by omega : c.toNat < 256), char_ofNat_toNat_eq]
    rw [utf8DecodeAux_step_cons_items _ _ _ hstep]
    rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c.toNat ≤ 0x7FF
    · simp only [h2, ↓reduceIte, List.cons_append, List.nil_append]
      have h0n : 0xC0 + c.toNat / 64 < 256 := by omega
      have h1n : 0x80 + c.toNat % 64 < 256 := by omega
      have h0_not7f : ((0x00 : UInt8) ≤ UInt8.ofNat (0xC0 + c.toNat / 64) &&
          UInt8.ofNat (0xC0 + c.toNat / 64) ≤ (0x7F : UInt8)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not,
          uint8_ofNat_le_iff h0n 0x7F, UInt8.toNat_ofNat]
        right; omega
      have h0_range : ((0xC2 : UInt8) ≤ UInt8.ofNat (0xC0 + c.toNat / 64) &&
          UInt8.ofNat (0xC0 + c.toNat / 64) ≤ (0xDF : UInt8)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, le_uint8_ofNat_iff _ h0n,
          uint8_ofNat_le_iff h0n _, UInt8.toNat_ofNat]
        omega
      have h1_range : ((0x80 : UInt8) ≤ UInt8.ofNat (0x80 + c.toNat % 64) &&
          UInt8.ofNat (0x80 + c.toNat % 64) ≤ (0xBF : UInt8)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, le_uint8_ofNat_iff _ h1n,
          uint8_ofNat_le_iff h1n _, UInt8.toNat_ofNat]
        omega
      have hstep0 :
          utf8Decoder {} (UInt8.ofNat (0x80 + c.toNat % 64) :: rest)
            (some (UInt8.ofNat (0xC0 + c.toNat / 64))) =
          (.cont, UInt8.ofNat (0x80 + c.toNat % 64) :: rest,
            { utf8BytesNeeded := 1,
              utf8CodePoint := (UInt8.ofNat (0xC0 + c.toNat / 64)).toNat &&& 0x1F }) := by
        simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, h0_not7f, h0_range]
      have hstep1 :
          utf8Decoder
            { utf8BytesNeeded := 1,
              utf8CodePoint := (UInt8.ofNat (0xC0 + c.toNat / 64)).toNat &&& 0x1F }
            rest (some (UInt8.ofNat (0x80 + c.toNat % 64))) =
          (.items [c], rest, {}) := by
        rw [utf8Decoder_cont_step _ 0 1 0x80 0xBF _ rest (by decide) h1_range]
        simp only [show (0 + 1 != (1 : Nat)) = false by decide, Bool.false_eq_true, ↓reduceIte]
        rw [uint8_toNat_ofNat_lt h0n, uint8_toNat_ofNat_lt h1n, nat_and_31, nat_and_63]
        have hm0 : (0xC0 + c.toNat / 64) % 32 = c.toNat / 64 := by omega
        have hm1 : (0x80 + c.toNat % 64) % 64 = c.toNat % 64 := by omega
        rw [hm0, hm1, nat_shiftLeft_or_eq_add (Nat.mod_lt c.toNat (by decide))]
        have hcp : (c.toNat / 64) * 2 ^ 6 + c.toNat % 64 = c.toNat := by omega
        rw [hcp, char_ofNat_toNat_eq]
      rw [utf8DecodeAux_step_cons_cont _ _ _ hstep0, utf8DecodeAux_step_cons_items _ _ _ hstep1]
      rfl
    · simp only [h2, ↓reduceIte]
      by_cases h3 : c.toNat ≤ 0xFFFF
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        have hvalid3 := char_toNat_not_surrogate c
        have h0n : 0xE0 + c.toNat / 4096 < 256 := by omega
        have h1n : 0x80 + (c.toNat / 64) % 64 < 256 := by omega
        have h2n : 0x80 + c.toNat % 64 < 256 := by omega
        have h0_not7f : ((0x00 : UInt8) ≤ UInt8.ofNat (0xE0 + c.toNat / 4096) &&
            UInt8.ofNat (0xE0 + c.toNat / 4096) ≤ (0x7F : UInt8)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not,
            uint8_ofNat_le_iff h0n 0x7F, UInt8.toNat_ofNat]
          right; omega
        have h0_notdf : ((0xC2 : UInt8) ≤ UInt8.ofNat (0xE0 + c.toNat / 4096) &&
            UInt8.ofNat (0xE0 + c.toNat / 4096) ≤ (0xDF : UInt8)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not,
            uint8_ofNat_le_iff h0n 0xDF, UInt8.toNat_ofNat]
          right; omega
        have h0_range : ((0xE0 : UInt8) ≤ UInt8.ofNat (0xE0 + c.toNat / 4096) &&
            UInt8.ofNat (0xE0 + c.toNat / 4096) ≤ (0xEF : UInt8)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, le_uint8_ofNat_iff _ h0n,
            uint8_ofNat_le_iff h0n _, UInt8.toNat_ofNat]
          omega
        have h2_range : ((0x80 : UInt8) ≤ UInt8.ofNat (0x80 + c.toNat % 64) &&
            UInt8.ofNat (0x80 + c.toNat % 64) ≤ (0xBF : UInt8)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, le_uint8_ofNat_iff _ h2n,
            uint8_ofNat_le_iff h2n _, UInt8.toNat_ofNat]
          omega
        have h1_lo : (if UInt8.ofNat (0xE0 + c.toNat / 4096) == 0xE0 then (0xA0 : UInt8) else 0x80) ≤
            UInt8.ofNat (0x80 + (c.toNat / 64) % 64) := by
          by_cases he0 : (UInt8.ofNat (0xE0 + c.toNat / 4096) == 0xE0) = true
          · have hv0 : 0xE0 + c.toNat / 4096 = 0xE0 := by
              have h := (uint8_ofNat_eq_iff h0n 0xE0).mp (eq_of_beq he0)
              simpa [UInt8.toNat_ofNat] using h
            simp only [he0, ↓reduceIte, le_uint8_ofNat_iff _ h1n, UInt8.toNat_ofNat]
            omega
          · simp only [he0, Bool.false_eq_true, ↓reduceIte, le_uint8_ofNat_iff _ h1n, UInt8.toNat_ofNat]
            omega
        have h1_hi : UInt8.ofNat (0x80 + (c.toNat / 64) % 64) ≤
            (if UInt8.ofNat (0xE0 + c.toNat / 4096) == 0xED then (0x9F : UInt8) else 0xBF) := by
          by_cases hed : (UInt8.ofNat (0xE0 + c.toNat / 4096) == 0xED) = true
          · have hvd : 0xE0 + c.toNat / 4096 = 0xED := by
              have h := (uint8_ofNat_eq_iff h0n 0xED).mp (eq_of_beq hed)
              simpa [UInt8.toNat_ofNat] using h
            simp only [hed, ↓reduceIte, uint8_ofNat_le_iff h1n _, UInt8.toNat_ofNat]
            omega
          · simp only [hed, Bool.false_eq_true, ↓reduceIte, uint8_ofNat_le_iff h1n _, UInt8.toNat_ofNat]
            omega
        have h1_range :
            ((if UInt8.ofNat (0xE0 + c.toNat / 4096) == 0xE0 then (0xA0 : UInt8) else 0x80) ≤
              UInt8.ofNat (0x80 + (c.toNat / 64) % 64) &&
             UInt8.ofNat (0x80 + (c.toNat / 64) % 64) ≤
              (if UInt8.ofNat (0xE0 + c.toNat / 4096) == 0xED then (0x9F : UInt8) else 0xBF)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h1_lo, h1_hi⟩
        have hstep0 :
            utf8Decoder {}
              (UInt8.ofNat (0x80 + (c.toNat / 64) % 64) :: UInt8.ofNat (0x80 + c.toNat % 64) :: rest)
              (some (UInt8.ofNat (0xE0 + c.toNat / 4096))) =
            (.cont,
              UInt8.ofNat (0x80 + (c.toNat / 64) % 64) :: UInt8.ofNat (0x80 + c.toNat % 64) :: rest,
              { utf8CodePoint := (UInt8.ofNat (0xE0 + c.toNat / 4096)).toNat &&& 0xF,
                utf8BytesSeen := 0,
                utf8BytesNeeded := 2,
                utf8LowerBoundary := if UInt8.ofNat (0xE0 + c.toNat / 4096) == 0xE0 then 0xA0 else 0x80,
                utf8UpperBoundary := if UInt8.ofNat (0xE0 + c.toNat / 4096) == 0xED then 0x9F else 0xBF }) := by
          by_cases he0 : (UInt8.ofNat (0xE0 + c.toNat / 4096) == 0xE0) = true <;>
            by_cases hed : (UInt8.ofNat (0xE0 + c.toNat / 4096) == 0xED) = true
          · have he0' : 0xE0 + c.toNat / 4096 = 0xE0 := by
              have h := (uint8_ofNat_eq_iff h0n 0xE0).mp (eq_of_beq he0)
              simpa [UInt8.toNat_ofNat] using h
            have hed' : 0xE0 + c.toNat / 4096 = 0xED := by
              have h := (uint8_ofNat_eq_iff h0n 0xED).mp (eq_of_beq hed)
              simpa [UInt8.toNat_ofNat] using h
            omega
          · simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, beq_self_eq_true, h0_not7f, h0_notdf, h0_range, he0, hed]
          · simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, beq_self_eq_true, h0_not7f, h0_notdf, h0_range, he0, hed]
          · simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, beq_self_eq_true, h0_not7f, h0_notdf, h0_range, he0, hed]
        rw [utf8DecodeAux_step_cons_cont _ _ _ hstep0,
          utf8DecodeAux_step_cont2 _ _ _ _ _ rest h1_range h2_range]
        rw [uint8_toNat_ofNat_lt h0n, uint8_toNat_ofNat_lt h1n, uint8_toNat_ofNat_lt h2n,
          nat_and_15, nat_and_63, nat_and_63]
        have hm0 : (0xE0 + c.toNat / 4096) % 16 = c.toNat / 4096 := by omega
        have hm1 : (0x80 + (c.toNat / 64) % 64) % 64 = (c.toNat / 64) % 64 := by omega
        have hm2 : (0x80 + c.toNat % 64) % 64 = c.toNat % 64 := by omega
        rw [hm0, hm1, hm2, nat_shiftLeft_or_eq_add (Nat.mod_lt _ (by decide)),
          nat_shiftLeft_or_eq_add (Nat.mod_lt _ (by decide))]
        have hcp : (((c.toNat / 4096) * 2 ^ 6 + (c.toNat / 64) % 64) * 2 ^ 6 + c.toNat % 64) = c.toNat := by omega
        rw [hcp, char_ofNat_toNat_eq]
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        have h0n : 0xF0 + c.toNat / 262144 < 256 := by omega
        have h1n : 0x80 + (c.toNat / 4096) % 64 < 256 := by omega
        have h2n : 0x80 + (c.toNat / 64) % 64 < 256 := by omega
        have h3n : 0x80 + c.toNat % 64 < 256 := by omega
        have h0_not7f : ((0x00 : UInt8) ≤ UInt8.ofNat (0xF0 + c.toNat / 262144) &&
            UInt8.ofNat (0xF0 + c.toNat / 262144) ≤ (0x7F : UInt8)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not,
            uint8_ofNat_le_iff h0n 0x7F, UInt8.toNat_ofNat]
          right; omega
        have h0_notdf : ((0xC2 : UInt8) ≤ UInt8.ofNat (0xF0 + c.toNat / 262144) &&
            UInt8.ofNat (0xF0 + c.toNat / 262144) ≤ (0xDF : UInt8)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not,
            uint8_ofNat_le_iff h0n 0xDF, UInt8.toNat_ofNat]
          right; omega
        have h0_notef : ((0xE0 : UInt8) ≤ UInt8.ofNat (0xF0 + c.toNat / 262144) &&
            UInt8.ofNat (0xF0 + c.toNat / 262144) ≤ (0xEF : UInt8)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not,
            uint8_ofNat_le_iff h0n 0xEF, UInt8.toNat_ofNat]
          right; omega
        have h0_range : ((0xF0 : UInt8) ≤ UInt8.ofNat (0xF0 + c.toNat / 262144) &&
            UInt8.ofNat (0xF0 + c.toNat / 262144) ≤ (0xF4 : UInt8)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, le_uint8_ofNat_iff _ h0n,
            uint8_ofNat_le_iff h0n _, UInt8.toNat_ofNat]
          omega
        have h2_range : ((0x80 : UInt8) ≤ UInt8.ofNat (0x80 + (c.toNat / 64) % 64) &&
            UInt8.ofNat (0x80 + (c.toNat / 64) % 64) ≤ (0xBF : UInt8)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, le_uint8_ofNat_iff _ h2n,
            uint8_ofNat_le_iff h2n _, UInt8.toNat_ofNat]
          omega
        have h3_range : ((0x80 : UInt8) ≤ UInt8.ofNat (0x80 + c.toNat % 64) &&
            UInt8.ofNat (0x80 + c.toNat % 64) ≤ (0xBF : UInt8)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, le_uint8_ofNat_iff _ h3n,
            uint8_ofNat_le_iff h3n _, UInt8.toNat_ofNat]
          omega
        have h1_lo : (if UInt8.ofNat (0xF0 + c.toNat / 262144) == 0xF0 then (0x90 : UInt8) else 0x80) ≤
            UInt8.ofNat (0x80 + (c.toNat / 4096) % 64) := by
          by_cases hf0 : (UInt8.ofNat (0xF0 + c.toNat / 262144) == 0xF0) = true
          · have hv0 : 0xF0 + c.toNat / 262144 = 0xF0 := by
              have h := (uint8_ofNat_eq_iff h0n 0xF0).mp (eq_of_beq hf0)
              simpa [UInt8.toNat_ofNat] using h
            simp only [hf0, ↓reduceIte, le_uint8_ofNat_iff _ h1n, UInt8.toNat_ofNat]
            omega
          · simp only [hf0, Bool.false_eq_true, ↓reduceIte, le_uint8_ofNat_iff _ h1n, UInt8.toNat_ofNat]
            omega
        have h1_hi : UInt8.ofNat (0x80 + (c.toNat / 4096) % 64) ≤
            (if UInt8.ofNat (0xF0 + c.toNat / 262144) == 0xF4 then (0x8F : UInt8) else 0xBF) := by
          by_cases hf4 : (UInt8.ofNat (0xF0 + c.toNat / 262144) == 0xF4) = true
          · have hv4 : 0xF0 + c.toNat / 262144 = 0xF4 := by
              have h := (uint8_ofNat_eq_iff h0n 0xF4).mp (eq_of_beq hf4)
              simpa [UInt8.toNat_ofNat] using h
            simp only [hf4, ↓reduceIte, uint8_ofNat_le_iff h1n _, UInt8.toNat_ofNat]
            omega
          · simp only [hf4, Bool.false_eq_true, ↓reduceIte, uint8_ofNat_le_iff h1n _, UInt8.toNat_ofNat]
            omega
        have h1_range :
            ((if UInt8.ofNat (0xF0 + c.toNat / 262144) == 0xF0 then (0x90 : UInt8) else 0x80) ≤
              UInt8.ofNat (0x80 + (c.toNat / 4096) % 64) &&
             UInt8.ofNat (0x80 + (c.toNat / 4096) % 64) ≤
              (if UInt8.ofNat (0xF0 + c.toNat / 262144) == 0xF4 then (0x8F : UInt8) else 0xBF)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨h1_lo, h1_hi⟩
        have hstep0 :
            utf8Decoder {}
              (UInt8.ofNat (0x80 + (c.toNat / 4096) % 64) ::
                UInt8.ofNat (0x80 + (c.toNat / 64) % 64) ::
                UInt8.ofNat (0x80 + c.toNat % 64) :: rest)
              (some (UInt8.ofNat (0xF0 + c.toNat / 262144))) =
            (.cont,
              UInt8.ofNat (0x80 + (c.toNat / 4096) % 64) ::
                UInt8.ofNat (0x80 + (c.toNat / 64) % 64) ::
                UInt8.ofNat (0x80 + c.toNat % 64) :: rest,
              { utf8CodePoint := (UInt8.ofNat (0xF0 + c.toNat / 262144)).toNat &&& 0x7,
                utf8BytesSeen := 0,
                utf8BytesNeeded := 3,
                utf8LowerBoundary := if UInt8.ofNat (0xF0 + c.toNat / 262144) == 0xF0 then 0x90 else 0x80,
                utf8UpperBoundary := if UInt8.ofNat (0xF0 + c.toNat / 262144) == 0xF4 then 0x8F else 0xBF }) := by
          by_cases hf0 : (UInt8.ofNat (0xF0 + c.toNat / 262144) == 0xF0) = true <;>
            by_cases hf4 : (UInt8.ofNat (0xF0 + c.toNat / 262144) == 0xF4) = true
          · have hf0' : 0xF0 + c.toNat / 262144 = 0xF0 := by
              have h := (uint8_ofNat_eq_iff h0n 0xF0).mp (eq_of_beq hf0)
              simpa [UInt8.toNat_ofNat] using h
            have hf4' : 0xF0 + c.toNat / 262144 = 0xF4 := by
              have h := (uint8_ofNat_eq_iff h0n 0xF4).mp (eq_of_beq hf4)
              simpa [UInt8.toNat_ofNat] using h
            omega
          · simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, beq_self_eq_true, h0_not7f, h0_notdf, h0_notef, h0_range, hf0, hf4]
          · simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, beq_self_eq_true, h0_not7f, h0_notdf, h0_notef, h0_range, hf0, hf4]
          · simp only [utf8Decoder, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, beq_self_eq_true, h0_not7f, h0_notdf, h0_notef, h0_range, hf0, hf4]
        rw [utf8DecodeAux_step_cons_cont _ _ _ hstep0,
          utf8DecodeAux_step_cont3 _ _ _ _ _ _ rest h1_range h2_range h3_range]
        rw [uint8_toNat_ofNat_lt h0n, uint8_toNat_ofNat_lt h1n, uint8_toNat_ofNat_lt h2n,
          uint8_toNat_ofNat_lt h3n, nat_and_7, nat_and_63, nat_and_63, nat_and_63]
        have hm0 : (0xF0 + c.toNat / 262144) % 8 = c.toNat / 262144 := by omega
        have hm1 : (0x80 + (c.toNat / 4096) % 64) % 64 = (c.toNat / 4096) % 64 := by omega
        have hm2 : (0x80 + (c.toNat / 64) % 64) % 64 = (c.toNat / 64) % 64 := by omega
        have hm3 : (0x80 + c.toNat % 64) % 64 = c.toNat % 64 := by omega
        rw [hm0, hm1, hm2, hm3,
          nat_shiftLeft_or_eq_add (Nat.mod_lt _ (by decide)),
          nat_shiftLeft_or_eq_add (Nat.mod_lt _ (by decide)),
          nat_shiftLeft_or_eq_add (Nat.mod_lt _ (by decide))]
        have hcp :
            (((((c.toNat / 262144) * 2 ^ 6 + (c.toNat / 4096) % 64) * 2 ^ 6 +
              (c.toNat / 64) % 64) * 2 ^ 6) + c.toNat % 64) = c.toNat := by omega
        rw [hcp, char_ofNat_toNat_eq]

theorem utf8DecodeList_utf8EncodeList (cs : List Char) :
    utf8DecodeList (utf8EncodeList cs) = cs := by
  induction cs with
  | nil =>
    unfold utf8DecodeList utf8EncodeList
    simpa using utf8DecodeAux_nil {}
  | cons c cs ih =>
    unfold utf8DecodeList utf8EncodeList
    simp only [List.flatMap_cons]
    rw [utf8DecodeAux_encodeChar_append]
    exact congrArg (c :: ·) ih

/-- Compiled UTF-8 round-trip: `UTF-8 decode without BOM` recovers any encoded sequence unconditionally. -/
public theorem utf8DecodeWithoutBOM_utf8Encode (cs : List Char) :
    utf8DecodeWithoutBOM (utf8Encode cs) = cs := by
  rw [utf8DecodeWithoutBOM_nil_eq, utf8Encode_eq_utf8EncodeList, utf8DecodeList_utf8EncodeList]

/-- `UTF-8 decode without BOM` preserves a leading `0xEF 0xBB 0xBF` BOM as `U+FEFF` (`\uFEFF`). -/
public theorem utf8DecodeWithoutBOM_bom_prefix (bs : List UInt8) :
    utf8DecodeWithoutBOM (0xEF :: 0xBB :: 0xBF :: bs) = '\uFEFF' :: utf8DecodeWithoutBOM bs := by
  rw [utf8DecodeWithoutBOM_nil_eq, utf8DecodeWithoutBOM_nil_eq]
  unfold utf8DecodeList
  rw [show (0xEF :: 0xBB :: 0xBF :: bs : List UInt8) = utf8EncodeCharList '\uFEFF' ++ bs from by
    rw [utf8EncodeCharList_bom]; rfl]
  exact utf8DecodeAux_encodeChar_append '\uFEFF' bs

/-- `UTF-8 decode` strips a leading `0xEF 0xBB 0xBF` BOM and decodes the remaining bytes. -/
public theorem utf8Decode_bom_prefix (bs : List UInt8) :
    utf8Decode (0xEF :: 0xBB :: 0xBF :: bs) = utf8DecodeWithoutBOM bs := by
  simp [utf8Decode_nil_eq, utf8DecodeWithBOMList, utf8DecodeWithoutBOM_nil_eq]

/-- Without a leading `0xEF 0xBB 0xBF` BOM, `UTF-8 decode` agrees with `UTF-8 decode without BOM`. -/
public theorem utf8Decode_no_bom_prefix (bs : List UInt8) (h : bs.take 3 ≠ [0xEF, 0xBB, 0xBF]) :
    utf8Decode bs = utf8DecodeWithoutBOM bs := by
  rw [utf8Decode_nil_eq, utf8DecodeWithoutBOM_nil_eq, utf8DecodeWithBOMList]
  have hne : (bs.take 3 == [0xEF, 0xBB, 0xBF]) = false := beq_false_of_ne h
  simp [hne]

/-- `UTF-8 decode` strips a single leading `\uFEFF` from a UTF-8 encoded character list. -/
public theorem utf8Decode_utf8Encode_cons_bom (tail : List Char) :
    utf8Decode (utf8Encode ('\uFEFF' :: tail)) = tail := by
  rw [utf8Encode_eq_utf8EncodeList]
  have hpre : utf8EncodeList ('\uFEFF' :: tail) = 0xEF :: 0xBB :: 0xBF :: utf8EncodeList tail := by
    simp [utf8EncodeList, utf8EncodeCharList_bom]
  rw [hpre, utf8Decode_bom_prefix, utf8DecodeWithoutBOM_nil_eq, utf8DecodeList_utf8EncodeList]

/-- On inputs not starting with `\uFEFF`, `UTF-8 decode` round-trips `utf8Encode`. -/
public theorem utf8Decode_utf8Encode_of_ne_bom (cs : List Char) (h : cs.head? ≠ some '\uFEFF') :
    utf8Decode (utf8Encode cs) = cs := by
  have hnbom : (utf8Encode cs).take 3 ≠ [0xEF, 0xBB, 0xBF] := by
    intro ht
    rw [utf8Encode_eq_utf8EncodeList] at ht
    have hsplit : ∃ rest, utf8EncodeList cs = 0xEF :: 0xBB :: 0xBF :: rest := by
      cases he : utf8EncodeList cs with
      | nil => simp [he] at ht
      | cons a l1 =>
        cases l1 with
        | nil => simp [he] at ht
        | cons b l2 =>
          cases l2 with
          | nil => simp [he] at ht
          | cons c rest =>
            simp only [he, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at ht
            rcases ht with ⟨rfl, rfl, rfl⟩
            exact ⟨rest, rfl⟩
    rcases (utf8EncodeList_bom_prefix_iff cs).mp hsplit with ⟨tail, rfl⟩
    exact h rfl
  rw [utf8Decode_no_bom_prefix _ hnbom, utf8DecodeWithoutBOM_utf8Encode]

end Encoding.Proofs
