import Encoding

/-!
Axiom audit for the Encoding specification library (`Encoding.Manual`, `Encoding.Generated`,
and `Encoding.Proofs`). Build / `make verify-proof` verifies only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) appear.
-/

#print axioms Encoding.IOQueue.read
#print axioms Encoding.IOQueue.readN
#print axioms Encoding.IOQueue.peekN
#print axioms Encoding.IOQueue.push
#print axioms Encoding.IOQueue.prepend
#print axioms Encoding.IOQueue.restore
#print axioms Encoding.handlerToQueueConsumer
#print axioms Encoding.mkDecoderFrom
#print axioms Encoding.mkEncodingEncoder
#print axioms Encoding.processQueue

#print axioms Encoding.processAnItem
#print axioms Encoding.encodeOrFail
#print axioms Encoding.utf8Decoder
#print axioms Encoding.utf8Decode
#print axioms Encoding.utf8DecodeWithoutBOM
#print axioms Encoding.utf8Encoder
#print axioms Encoding.getEncoder
#print axioms Encoding.encode
#print axioms Encoding.utf8Encode
#print axioms Encoding.isUTF16BELE
#print axioms Encoding.getOutputEncoding

#print axioms Encoding.Proofs.utf8Encoder_eq_utf8EncodeCharList
#print axioms Encoding.Proofs.utf8EncodeCharList_nonempty_and_range
#print axioms Encoding.Proofs.utf8EncodeList_bom_prefix_iff
#print axioms Encoding.Proofs.encode_utf8_eq
#print axioms Encoding.Proofs.utf8Encode_eq_append
#print axioms Encoding.Proofs.utf8Encode_eq_utf8EncodeList
#print axioms Encoding.Proofs.utf8Encode_string
#print axioms Encoding.Proofs.getEncoder_utf8_run
#print axioms Encoding.Proofs.encodeOrFail_utf8
#print axioms Encoding.Proofs.processQueue_utf8Decoder_eq
#print axioms Encoding.Proofs.utf8DecodeWithoutBOM_eq
#print axioms Encoding.Proofs.utf8Decode_eq
#print axioms Encoding.Proofs.utf8DecodeList_utf8EncodeList
#print axioms Encoding.Proofs.utf8DecodeWithoutBOM_utf8Encode
#print axioms Encoding.Proofs.utf8DecodeWithoutBOM_bom_prefix
#print axioms Encoding.Proofs.utf8Decode_bom_prefix
#print axioms Encoding.Proofs.utf8Decode_no_bom_prefix
#print axioms Encoding.Proofs.utf8Decode_utf8Encode_cons_bom
#print axioms Encoding.Proofs.utf8Decode_utf8Encode_of_ne_bom
