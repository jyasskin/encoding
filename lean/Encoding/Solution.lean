module

public import Encoding.Prelude
public import Encoding.Generated
public import Encoding.Spec
import Encoding.Proofs.UTF8

/-!
# Curated Public Theorems for the WHATWG Encoding Standard

Exposes the curated public theorem interface of `Encoding` while keeping internal
proof helpers and algebraic decoder models in `Encoding.Proofs.*` hidden behind a
private `import`.
-/

namespace Encoding

public section

/-! ## `UTF-8 encoder` & `utf8Encode` Theorems -/

@[simp] theorem utf8Encoder_none (q : IOQueue Char) :
    utf8Encoder q none = .finished :=
  Encoding.Proofs.utf8Encoder_none q

theorem utf8Encoder_eq_utf8EncodeCharList (q : IOQueue Char) (c : Char) :
    utf8Encoder q (some c) = .items (utf8EncodeCharList c) :=
  Encoding.Proofs.utf8Encoder_eq_utf8EncodeCharList q c

theorem utf8EncodeCharList_nonempty_and_range (c : Char) :
    utf8EncodeCharList c ≠ [] ∧
    (c.toNat ≤ 0x7F → utf8EncodeCharList c = [UInt8.ofNat c.toNat]) ∧
    (c.toNat > 0x7F → ∀ b ∈ utf8EncodeCharList c, b ≥ 0x80) :=
  Encoding.Proofs.utf8EncodeCharList_nonempty_and_range c

theorem utf8EncodeCharList_bom :
    utf8EncodeCharList '\uFEFF' = [0xEF, 0xBB, 0xBF] :=
  Encoding.Proofs.utf8EncodeCharList_bom

theorem utf8EncodeList_bom_prefix_iff (cs : List Char) :
    (∃ rest, utf8EncodeList cs = 0xEF :: 0xBB :: 0xBF :: rest) ↔
    ∃ tail, cs = '\uFEFF' :: tail :=
  Encoding.Proofs.utf8EncodeList_bom_prefix_iff cs

theorem encode_utf8_eq (cs : IOQueue Char) (out : IOQueue UInt8) :
    encode cs .utf8 out = out ++ utf8EncodeList cs :=
  Encoding.Proofs.encode_utf8_eq cs out

theorem utf8Encode_eq_append (cs : IOQueue Char) (out : IOQueue UInt8) :
    utf8Encode cs out = out ++ utf8EncodeList cs :=
  Encoding.Proofs.utf8Encode_eq_append cs out

@[simp] theorem utf8Encode_eq_utf8EncodeList (cs : List Char) :
    utf8Encode cs = utf8EncodeList cs :=
  Encoding.Proofs.utf8Encode_eq_utf8EncodeList cs

theorem utf8Encode_string (s : String) :
    utf8Encode s.toList = utf8EncodeString s :=
  Encoding.Proofs.utf8Encode_string s

theorem getEncoder_utf8_run (cs : List Char) :
    (getEncoder .utf8).run cs = (utf8Encode cs, none, []) :=
  Encoding.Proofs.getEncoder_utf8_run cs

theorem encodeOrFail_utf8 (cs : IOQueue Char) (out : IOQueue UInt8) :
    encodeOrFail cs (getEncoder .utf8) out = (none, out ++ utf8Encode cs, []) :=
  Encoding.Proofs.encodeOrFail_utf8 cs out

/-! ## `UTF-8 decoder`, `utf8DecodeWithoutBOM`, & `utf8Decode` Theorems -/

theorem processQueue_utf8Decoder_finished (bs : IOQueue UInt8) (out : IOQueue Char) :
    (processQueue
      (mkDecoderFrom Encoding.utf8
        (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0)))
      bs out .replacement processAnItem).1 = .finished :=
  Encoding.Proofs.processQueue_utf8Decoder_finished bs out

theorem processQueue_utf8Decoder_drains (bs : IOQueue UInt8) (out : IOQueue Char) :
    (processQueue
      (mkDecoderFrom Encoding.utf8
        (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0)))
      bs out .replacement processAnItem).2.1 = [] :=
  Encoding.Proofs.processQueue_utf8Decoder_drains bs out

theorem processQueue_utf8Decoder_out (bs : IOQueue UInt8) (out : IOQueue Char) :
    (processQueue
      (mkDecoderFrom Encoding.utf8
        (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0)))
      bs out .replacement processAnItem).2.2.1 = out ++ utf8DecodeWithoutBOM bs :=
  Encoding.Proofs.processQueue_utf8Decoder_out bs out

theorem utf8DecodeWithoutBOM_append (bs : List UInt8) (out : List Char) :
    utf8DecodeWithoutBOM bs out = out ++ utf8DecodeWithoutBOM bs :=
  Encoding.Proofs.utf8DecodeWithoutBOM_append bs out

theorem utf8Decode_append (bs : List UInt8) (out : List Char) :
    utf8Decode bs out = out ++ utf8Decode bs :=
  Encoding.Proofs.utf8Decode_append bs out

theorem utf8DecodeWithoutBOM_utf8Encode (cs : IOQueue Char) :
    utf8DecodeWithoutBOM (utf8Encode cs) = cs :=
  Encoding.Proofs.utf8DecodeWithoutBOM_utf8Encode cs

theorem utf8DecodeWithoutBOM_bom_prefix (bs : IOQueue UInt8) :
    utf8DecodeWithoutBOM (0xEF :: 0xBB :: 0xBF :: bs) = '\uFEFF' :: utf8DecodeWithoutBOM bs :=
  Encoding.Proofs.utf8DecodeWithoutBOM_bom_prefix bs

theorem utf8Decode_bom_prefix (bs : IOQueue UInt8) :
    utf8Decode (0xEF :: 0xBB :: 0xBF :: bs) = utf8DecodeWithoutBOM bs :=
  Encoding.Proofs.utf8Decode_bom_prefix bs

theorem utf8Decode_no_bom_prefix (bs : IOQueue UInt8) (h : bs.take 3 ≠ [0xEF, 0xBB, 0xBF]) :
    utf8Decode bs = utf8DecodeWithoutBOM bs :=
  Encoding.Proofs.utf8Decode_no_bom_prefix bs h

theorem utf8Decode_utf8Encode_cons_bom (tail : IOQueue Char) :
    utf8Decode (utf8Encode ('\uFEFF' :: tail)) = tail :=
  Encoding.Proofs.utf8Decode_utf8Encode_cons_bom tail

theorem utf8Decode_utf8Encode_of_ne_bom (cs : IOQueue Char) (h : cs.head? ≠ some '\uFEFF') :
    utf8Decode (utf8Encode cs) = cs :=
  Encoding.Proofs.utf8Decode_utf8Encode_of_ne_bom cs h

end

end Encoding
