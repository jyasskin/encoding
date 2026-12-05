import Encoding

/-!
Axiom audit for the Encoding specification library (`Encoding.Prelude`, `Encoding.Generated`,
`Encoding.Spec`, and `Encoding.Solution`). Build / `make verify-proof` verifies only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) appear.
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

#print axioms Encoding.utf8Encoder_none
#print axioms Encoding.utf8Encoder_eq_utf8EncodeCharList
#print axioms Encoding.utf8EncodeCharList_nonempty_and_range
#print axioms Encoding.utf8EncodeCharList_bom
#print axioms Encoding.utf8EncodeList_bom_prefix_iff
#print axioms Encoding.encode_utf8_eq
#print axioms Encoding.utf8Encode_eq_append
#print axioms Encoding.utf8Encode_eq_utf8EncodeList
#print axioms Encoding.utf8Encode_string
#print axioms Encoding.getEncoder_utf8_run
#print axioms Encoding.encodeOrFail_utf8
#print axioms Encoding.processQueue_utf8Decoder_finished
#print axioms Encoding.processQueue_utf8Decoder_drains
#print axioms Encoding.processQueue_utf8Decoder_out
#print axioms Encoding.utf8DecodeWithoutBOM_append
#print axioms Encoding.utf8Decode_append
#print axioms Encoding.utf8DecodeWithoutBOM_utf8Encode
#print axioms Encoding.utf8DecodeWithoutBOM_bom_prefix
#print axioms Encoding.utf8Decode_bom_prefix
#print axioms Encoding.utf8Decode_no_bom_prefix
#print axioms Encoding.utf8Decode_utf8Encode_cons_bom
#print axioms Encoding.utf8Decode_utf8Encode_of_ne_bom
