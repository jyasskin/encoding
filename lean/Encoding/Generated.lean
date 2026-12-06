module

public import Bikeshed2Lean
public import Infra
public import Encoding.Prelude

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `encoding.bs`.
-/

@[expose] public section

namespace Encoding

open Bikeshed2Lean

/-- Compiled from `encoding.bs`:L350 (`#concept-encoding-process`). -/
def processAnItem {H : Type} {α : Type} {β : Type} [CodecHandler H α β] [QueuePush β Char] [QueuePush β (List UInt8)] (item : Option α) (encoderDecoder : H) (input : IOQueue α) (output : IOQueue β) (mode : ErrorMode) : HandlerResult β × IOQueue α × IOQueue β × H :=
  let (result, input_1, encoderDecoder_2) := (Encoding.CodecHandler.runStep encoderDecoder input item)
  match result with
  | .finished =>
    let output_3 := Encoding.QueuePush.pushVal output (none : Option β)
    (result, input_1, output_3, encoderDecoder_2)
  | _ =>
    match result with
    | .items result_4 =>
      let output_5 := Encoding.QueuePush.pushVal output (result_4)
      (HandlerResult.cont, input_1, output_5, encoderDecoder_2)
    | _ =>
      match result with
      | .error _payload_6 =>
        match mode with
        | .replacement =>
          let output_7 := Encoding.QueuePush.pushVal output (Char.ofNat 0xFFFD)
          (HandlerResult.cont, input_1, output_7, encoderDecoder_2)
        | .html =>
          let output_8 := Encoding.QueuePush.pushVal output (([(0x26 : UInt8), (0x23 : UInt8)] ++ ((Bikeshed2Lean.natToDecList (Infra.codePointValue (_payload_6.getD default))).map (fun c => UInt8.ofNat c.toNat)) ++ [(0x3B : UInt8)]))
          (HandlerResult.cont, input_1, output_8, encoderDecoder_2)
        | .fatal =>
          (result, input_1, output, encoderDecoder_2)
      | _ =>
        (HandlerResult.cont, input_1, output, encoderDecoder_2)

/-- Compiled from `encoding.bs`:L1279 (`#encode-or-fail`). -/
def encodeOrFail (ioQueue : IOQueue Char) (encoder : Encoder) (output : IOQueue UInt8) : Option Nat × IOQueue UInt8 × IOQueue Char :=
  let (potentialError, ioQueue_1, output_2, _) := (Encoding.processQueue encoder ioQueue output .fatal processAnItem)
  let output_3 := Encoding.QueuePush.pushVal output_2 (none : Option UInt8)
  match potentialError with
  | .error _payload_4 =>
    ((Infra.codePointValue (_payload_4.getD default)), output_3, ioQueue_1)
  | _ =>
    (none, output_3, ioQueue_1)

/-- Compiled from `encoding.bs`:L2246. -/
structure UTF8DecoderState where
  utf8CodePoint : Nat := 0
  utf8BytesSeen : Nat := 0
  utf8BytesNeeded : Nat := 0
  utf8LowerBoundary : UInt8 := 0x80
  utf8UpperBoundary : UInt8 := 0xBF
  deriving DecidableEq, Repr, Inhabited

/-- Compiled from `encoding.bs`:L2238 (`#utf-8-decoder`). -/
def utf8Decoder (state : UTF8DecoderState) (ioQueue : IOQueue UInt8) (byte : Option UInt8) : HandlerResult Char × IOQueue UInt8 × UTF8DecoderState :=
  if (byte.isNone) && (state.utf8BytesNeeded != 0) then
    let state_1 := { state with utf8BytesNeeded := 0 }
    (HandlerResult.error, ioQueue, state_1)
  else
    match byte with
    | none =>
      (HandlerResult.finished, ioQueue, state)
    | some byte_2 =>
      if (state.utf8BytesNeeded == 0) then
        if (0x00 ≤ byte_2 && byte_2 ≤ 0x7F) then
          ((Char.ofNat (byte_2.toNat)), ioQueue, state)
        else
          if (0xC2 ≤ byte_2 && byte_2 ≤ 0xDF) then
            let state_25 := { state with utf8BytesNeeded := 1 }
            let state_26 := { state_25 with utf8CodePoint := ((byte_2.toNat) &&& (0x1F : Nat)) }
            (HandlerResult.cont, ioQueue, state_26)
          else
            if (0xE0 ≤ byte_2 && byte_2 ≤ 0xEF) then
              if (byte_2 == 0xE0) then
                let state_14 := { state with utf8LowerBoundary := 0xA0 }
                if (byte_2 == 0xED) then
                  let state_15 := { state_14 with utf8UpperBoundary := 0x9F }
                  let state_16 := { state_15 with utf8BytesNeeded := 2 }
                  let state_17 := { state_16 with utf8CodePoint := ((byte_2.toNat) &&& 0xf) }
                  (HandlerResult.cont, ioQueue, state_17)
                else
                  let state_18 := { state_14 with utf8BytesNeeded := 2 }
                  let state_19 := { state_18 with utf8CodePoint := ((byte_2.toNat) &&& 0xf) }
                  (HandlerResult.cont, ioQueue, state_19)
              else
                if (byte_2 == 0xED) then
                  let state_20 := { state with utf8UpperBoundary := 0x9F }
                  let state_21 := { state_20 with utf8BytesNeeded := 2 }
                  let state_22 := { state_21 with utf8CodePoint := ((byte_2.toNat) &&& 0xf) }
                  (HandlerResult.cont, ioQueue, state_22)
                else
                  let state_23 := { state with utf8BytesNeeded := 2 }
                  let state_24 := { state_23 with utf8CodePoint := ((byte_2.toNat) &&& 0xf) }
                  (HandlerResult.cont, ioQueue, state_24)
            else
              if (0xF0 ≤ byte_2 && byte_2 ≤ 0xF4) then
                if (byte_2 == 0xF0) then
                  let state_3 := { state with utf8LowerBoundary := 0x90 }
                  if (byte_2 == 0xF4) then
                    let state_4 := { state_3 with utf8UpperBoundary := 0x8F }
                    let state_5 := { state_4 with utf8BytesNeeded := 3 }
                    let state_6 := { state_5 with utf8CodePoint := ((byte_2.toNat) &&& 0x7) }
                    (HandlerResult.cont, ioQueue, state_6)
                  else
                    let state_7 := { state_3 with utf8BytesNeeded := 3 }
                    let state_8 := { state_7 with utf8CodePoint := ((byte_2.toNat) &&& 0x7) }
                    (HandlerResult.cont, ioQueue, state_8)
                else
                  if (byte_2 == 0xF4) then
                    let state_9 := { state with utf8UpperBoundary := 0x8F }
                    let state_10 := { state_9 with utf8BytesNeeded := 3 }
                    let state_11 := { state_10 with utf8CodePoint := ((byte_2.toNat) &&& 0x7) }
                    (HandlerResult.cont, ioQueue, state_11)
                  else
                    let state_12 := { state with utf8BytesNeeded := 3 }
                    let state_13 := { state_12 with utf8CodePoint := ((byte_2.toNat) &&& 0x7) }
                    (HandlerResult.cont, ioQueue, state_13)
              else
                (HandlerResult.error, ioQueue, state)
      else
        if !(state.utf8LowerBoundary ≤ byte_2 && byte_2 ≤ state.utf8UpperBoundary) then
          let state_27 := { state with utf8CodePoint := 0 }
          let state_28 := { state_27 with utf8BytesNeeded := 0 }
          let state_29 := { state_28 with utf8BytesSeen := 0 }
          let state_30 := { state_29 with utf8LowerBoundary := 0x80 }
          let state_31 := { state_30 with utf8UpperBoundary := 0xBF }
          let ioQueue_32 := Encoding.IOQueue.prepend ioQueue (byte_2)
          (HandlerResult.error, ioQueue_32, state_31)
        else
          let state_33 := { state with utf8LowerBoundary := 0x80 }
          let state_34 := { state_33 with utf8UpperBoundary := 0xBF }
          let state_35 := { state_34 with utf8CodePoint := ((state_34.utf8CodePoint <<< 6) ||| ((byte_2.toNat) &&& (0x3F : Nat))) }
          let state_36 := { state_35 with utf8BytesSeen := state_35.utf8BytesSeen + 1 }
          if (state_36.utf8BytesSeen != state_36.utf8BytesNeeded) then
            (HandlerResult.cont, ioQueue, state_36)
          else
            let codePoint := state_36.utf8CodePoint
            let state_37 := { state_36 with utf8CodePoint := 0 }
            let state_38 := { state_37 with utf8BytesNeeded := 0 }
            let state_39 := { state_38 with utf8BytesSeen := 0 }
            ((Char.ofNat codePoint), ioQueue, state_39)

/-- Compiled from `encoding.bs`:L1086 (`#utf-8-decode`). -/
def utf8Decode (ioQueue : IOQueue UInt8) (output : IOQueue Char := []) : IOQueue Char :=
  let buffer := (Encoding.IOQueue.peekN 3 ioQueue)
  if (buffer == [(0xEF : UInt8), (0xBB : UInt8), (0xBF : UInt8)]) then
    let (_, ioQueue_1) := (Encoding.IOQueue.readN 3 ioQueue)
    let (_, _, output_2, _) := (Encoding.processQueue (Encoding.mkDecoderFrom Encoding.utf8 (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0))) ioQueue_1 output .replacement processAnItem)
    output_2
  else
    let (_, _, output_3, _) := (Encoding.processQueue (Encoding.mkDecoderFrom Encoding.utf8 (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0))) ioQueue output .replacement processAnItem)
    output_3

/-- Compiled from `encoding.bs`:L1113 (`#utf-8-decode-without-bom`). -/
def utf8DecodeWithoutBOM (ioQueue : IOQueue UInt8) (output : IOQueue Char := []) : IOQueue Char :=
  let (_, _, output_1, _) := (Encoding.processQueue (Encoding.mkDecoderFrom Encoding.utf8 (utf8Decoder, fun q st => 2 * q.length + (if st.utf8BytesNeeded > 0 then 1 else 0))) ioQueue output .replacement processAnItem)
  output_1

/-- Compiled from `encoding.bs`:L2379 (`#utf-8-encoder`). -/
def utf8Encoder (_unused : IOQueue Char) (codePoint : Option Char) : HandlerResult UInt8 :=
  match codePoint with
  | none =>
    HandlerResult.finished
  | some codePoint_1 =>
    if (Infra.isASCIICodePoint codePoint_1) then
      (UInt8.ofNat codePoint_1.toNat)
    else
      let (count_2, offset_3) := if (0x0080 ≤ codePoint_1.toNat && codePoint_1.toNat ≤ 0x07FF) then (1, (0xC0 : Nat)) else if (0x0800 ≤ codePoint_1.toNat && codePoint_1.toNat ≤ 0xFFFF) then (2, (0xE0 : Nat)) else (3, (0xF0 : Nat))
      let bytes := [UInt8.ofNat ((codePoint_1.toNat >>> (6 * count_2)) + offset_3)]
      let rec whileLoop_4 (bytes_l : List UInt8) (count_l : Nat) : Except (HandlerResult UInt8) (List UInt8 × Nat) :=
        if (count_l > 0) then
          let temp_5 := (codePoint_1.toNat >>> (6 * (count_l - 1)))
          let bytes_6 := (bytes_l ++ [(UInt8.ofNat ((0x80 : Nat) ||| (temp_5 &&& (0x3F : Nat))))])
          let count_7 := count_l - 1
          whileLoop_4 bytes_6 count_7
        else
          Except.ok (bytes_l, count_l)
      termination_by count_l
      decreasing_by all_goals (try simp_all; try omega)
      let whileRes_8 := whileLoop_4 bytes count_2
      match whileRes_8 with
      | .error r => r
      | .ok (bytes_9, _) =>
        bytes_9

/-- Compiled from `encoding.bs`:L1268 (`#get-an-encoder`). -/
def getEncoder (encoding : Encoding) : Encoder :=
  (Encoding.mkEncodingEncoder encoding utf8Encoder)

/-- Compiled from `encoding.bs`:L1249 (`#encode`). -/
def encode (ioQueue : IOQueue Char) (encoding : Encoding) (output : IOQueue UInt8 := []) : IOQueue UInt8 :=
  let encoder := (getEncoder encoding)
  let (_, _, output_1, _) := (Encoding.processQueue encoder ioQueue output .html processAnItem)
  output_1

/-- Compiled from `encoding.bs`:L1159 (`#utf-8-encode`). -/
def utf8Encode (ioQueue : IOQueue Char) (output : IOQueue UInt8 := []) : IOQueue UInt8 :=
  (encode ioQueue Encoding.utf8 output)

/-- Compiled from `encoding.bs`:L3542 (`#utf-16be-le`). -/
def isUTF16BELE (x : Encoding) : Bool :=
  (x == Encoding.utf16be) || (x == Encoding.utf16le)

/-- Compiled from `encoding.bs`:L821 (`#get-an-output-encoding`). -/
def getOutputEncoding (encoding : Encoding) : Encoding :=
  if (encoding == Encoding.replacement) || (isUTF16BELE encoding) then
    Encoding.utf8
  else
    encoding

end Encoding

end
