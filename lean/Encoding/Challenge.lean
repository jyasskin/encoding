module

public import Encoding.Spec

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `encoding.bs`.
-/

-- Challenge files intentionally carry `sorry` proof obligations checked by `lake comparator`;
-- silence only `warn.sorry` so package-level `warningAsError = true` still catches other warnings.
set_option warn.sorry false

namespace Encoding

public section

/-- Compiled from `encoding.bs`:L1104. -/
public theorem utf8Decode_bom_prefix (bs : IOQueue UInt8) : utf8Decode (0xEF :: 0xBB :: 0xBF :: bs) = utf8DecodeWithoutBOM bs := by
  sorry

/-- Compiled from `encoding.bs`:L1108. -/
public theorem utf8Decode_no_bom_prefix (bs : IOQueue UInt8) (h : bs.take 3 ≠ [0xEF, 0xBB, 0xBF]) : utf8Decode bs = utf8DecodeWithoutBOM bs := by
  sorry

/-- Compiled from `encoding.bs`:L1124. -/
public theorem utf8DecodeWithoutBOM_utf8Encode (ioQueue : IOQueue Char) : utf8DecodeWithoutBOM (utf8Encode ioQueue) = ioQueue := by
  sorry

/-- Compiled from `encoding.bs`:L1126. -/
public theorem utf8DecodeWithoutBOM_bom_prefix (bs : IOQueue UInt8) : utf8DecodeWithoutBOM (0xEF :: 0xBB :: 0xBF :: bs) = '\uFEFF' :: utf8DecodeWithoutBOM bs := by
  sorry

/-- Compiled from `encoding.bs`:L1131. -/
public theorem utf8Decode_utf8Encode_cons_bom (tail : IOQueue Char) : utf8Decode (utf8Encode ('\uFEFF' :: tail)) = tail := by
  sorry

/-- Compiled from `encoding.bs`:L1133. -/
public theorem utf8Decode_utf8Encode_of_ne_bom (cs : IOQueue Char) (h : cs.head? ≠ some '\uFEFF') : utf8Decode (utf8Encode cs) = cs := by
  sorry

/-- Compiled from `encoding.bs`:L1165. -/
public theorem utf8Encode_eq_append (cs : IOQueue Char) (out : IOQueue UInt8) : utf8Encode cs out = out ++ utf8EncodeList cs := by
  sorry

/-- Compiled from `encoding.bs`:L1167. -/
public theorem encode_utf8_eq (cs : IOQueue Char) (out : IOQueue UInt8) : encode cs .utf8 out = out ++ utf8EncodeList cs := by
  sorry

/-- Compiled from `encoding.bs`:L1171. -/
public theorem utf8EncodeList_bom_prefix_iff (cs : List Char) : (∃ rest, utf8EncodeList cs = 0xEF :: 0xBB :: 0xBF :: rest) ↔ ∃ tail, cs = '\uFEFF' :: tail := by
  sorry

/-- Compiled from `encoding.bs`:L1315. -/
public theorem encodeOrFail_utf8 (cs : IOQueue Char) (out : IOQueue UInt8) : encodeOrFail cs (getEncoder .utf8) out = (none, out ++ utf8Encode cs, []) := by
  sorry

/-- Compiled from `encoding.bs`:L2368. -/
public theorem processQueue_utf8Decoder_finished (bs : IOQueue UInt8) (out : IOQueue Char) : (processQueue (mkDecoderFrom Encoding.utf8 (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0))) bs out .replacement processAnItem).1 = .finished := by
  sorry

/-- Compiled from `encoding.bs`:L2370. -/
public theorem processQueue_utf8Decoder_drains (bs : IOQueue UInt8) (out : IOQueue Char) : (processQueue (mkDecoderFrom Encoding.utf8 (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0))) bs out .replacement processAnItem).2.1 = [] := by
  sorry

/-- Compiled from `encoding.bs`:L2374. -/
public theorem processQueue_utf8Decoder_out (bs : IOQueue UInt8) (out : IOQueue Char) : (processQueue (mkDecoderFrom Encoding.utf8 (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0))) bs out .replacement processAnItem).2.2.1 = out ++ utf8DecodeWithoutBOM bs := by
  sorry

/-- Compiled from `encoding.bs`:L2427. -/
public theorem utf8Encoder_eq_utf8EncodeCharList (q : IOQueue Char) (c : Char) : utf8Encoder q (some c) = .items (utf8EncodeCharList c) := by
  sorry

/-- Compiled from `encoding.bs`:L2429. -/
public theorem utf8EncodeCharList_nonempty_and_range (c : Char) : utf8EncodeCharList c ≠ [] ∧ (c.toNat ≤ 0x7F → utf8EncodeCharList c = [UInt8.ofNat c.toNat]) ∧ (c.toNat > 0x7F → ∀ b ∈ utf8EncodeCharList c, b ≥ 0x80) := by
  sorry

/-- Compiled from `encoding.bs`:L2433. -/
public theorem utf8Encoder_none (q : IOQueue Char) : utf8Encoder q none = .finished := by
  sorry

end

end Encoding
