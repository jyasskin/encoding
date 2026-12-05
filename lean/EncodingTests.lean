import Encoding

/-!
Executable test suite for the compiled WHATWG Encoding specification definitions.
-/

private def checkEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"FAIL {label}: got {repr actual}, expected {repr expected}"

private def asciiOnlyAux : List Char → List UInt8 × Option Nat × List Char
  | [] => ([], none, [])
  | c :: cs =>
    if c.toNat ≤ 0x7F then
      let (bs, err?, rem) := asciiOnlyAux cs
      (UInt8.ofNat c.toNat :: bs, err?, rem)
    else
      ([], some c.toNat, cs)

private theorem asciiOnlyAux_progress :
    ∀ xs, (asciiOnlyAux xs).2.2.length ≤ xs.length ∧
      ((asciiOnlyAux xs).2.1.isSome → (asciiOnlyAux xs).2.2.length < xs.length) := by
  intro xs
  induction xs with
  | nil => simp [asciiOnlyAux]
  | cons c cs ih =>
    by_cases h : c.toNat ≤ 0x7F
    · simp only [asciiOnlyAux, h, ↓reduceIte]
      rcases ih with ⟨hle, hlt⟩
      exact ⟨Nat.le_trans hle (Nat.le_succ _), fun hs => Nat.lt_of_lt_of_le (hlt hs) (Nat.le_succ _)⟩
    · simp [asciiOnlyAux, h]

private def asciiOnlyConsumer : Encoding.EncodeOrFailFn where
  run := asciiOnlyAux
  progress := asciiOnlyAux_progress

def main : IO Unit := do
  -- 1. UTF-8 encode byte representations across all 1-4 byte ranges.
  checkEq "utf8Encode empty" (Encoding.utf8Encode []) ([] : List UInt8)
  checkEq "utf8Encode ASCII" (Encoding.utf8Encode "Hello!".toList) [0x48, 0x65, 0x6C, 0x6C, 0x6F, 0x21]
  checkEq "utf8Encode U+0080" (Encoding.utf8Encode [Char.ofNat 0x80]) [0xC2, 0x80]
  checkEq "utf8Encode U+00E9" (Encoding.utf8Encode ['é']) [0xC3, 0xA9]
  checkEq "utf8Encode U+07FF" (Encoding.utf8Encode [Char.ofNat 0x7FF]) [0xDF, 0xBF]
  checkEq "utf8Encode U+0800" (Encoding.utf8Encode [Char.ofNat 0x800]) [0xE0, 0xA0, 0x80]
  checkEq "utf8Encode U+20AC" (Encoding.utf8Encode ['€']) [0xE2, 0x82, 0xAC]
  checkEq "utf8Encode U+D7FF" (Encoding.utf8Encode [Char.ofNat 0xD7FF]) [0xED, 0x9F, 0xBF]
  checkEq "utf8Encode U+E000" (Encoding.utf8Encode [Char.ofNat 0xE000]) [0xEE, 0x80, 0x80]
  checkEq "utf8Encode U+FEFF" (Encoding.utf8Encode ['\uFEFF']) [0xEF, 0xBB, 0xBF]
  checkEq "utf8Encode U+10000" (Encoding.utf8Encode [Char.ofNat 0x10000]) [0xF0, 0x90, 0x80, 0x80]
  checkEq "utf8Encode U+1F680" (Encoding.utf8Encode ['🚀']) [0xF0, 0x9F, 0x9A, 0x80]
  checkEq "utf8Encode U+10FFFF" (Encoding.utf8Encode [Char.ofNat 0x10FFFF]) [0xF4, 0x8F, 0xBF, 0xBF]

  -- 2. Spec-accurate BOM semantics: UTF-8 decode strips a single leading BOM,
  --    while UTF-8 decode without BOM preserves it as U+FEFF.
  checkEq "utf8Decode BOM strip"
    (Encoding.utf8Decode [0xEF, 0xBB, 0xBF, 0x41]) ['A']
  checkEq "utf8Decode double BOM strips once"
    (Encoding.utf8Decode [0xEF, 0xBB, 0xBF, 0xEF, 0xBB, 0xBF]) ['\uFEFF']
  checkEq "utf8DecodeWithoutBOM preserves BOM"
    (Encoding.utf8DecodeWithoutBOM [0xEF, 0xBB, 0xBF, 0x41]) ['\uFEFF', 'A']
  checkEq "utf8Decode non-BOM prefix"
    (Encoding.utf8Decode [0x41, 0x42]) ['A', 'B']
  checkEq "utf8Decode truncated BOM prefix"
    (Encoding.utf8Decode [0xEF, 0xBB]) ['\uFFFD']

  -- 3. UTF-8 round-trip across boundary scalar values.
  let boundaryChars : List Char :=
    [Char.ofNat 0x00, 'A', Char.ofNat 0x7F, Char.ofNat 0x80, 'é', Char.ofNat 0x7FF,
     Char.ofNat 0x800, '€', Char.ofNat 0xD7FF, Char.ofNat 0xE000, '\uFEFF', '\uFFFD',
     Char.ofNat 0x10000, '🚀', Char.ofNat 0x10FFFF]
  checkEq "utf8DecodeWithoutBOM (utf8Encode boundaryChars)"
    (Encoding.utf8DecodeWithoutBOM (Encoding.utf8Encode boundaryChars)) boundaryChars
  checkEq "utf8Decode (utf8Encode boundaryChars)"
    (Encoding.utf8Decode (Encoding.utf8Encode boundaryChars)) boundaryChars
  checkEq "utf8Decode (utf8Encode (BOM :: boundaryChars))"
    (Encoding.utf8Decode (Encoding.utf8Encode ('\uFEFF' :: boundaryChars))) boundaryChars

  -- 4. Invalid UTF-8 handling (errors, boundaries, EOF truncation, prepend recovery).
  checkEq "invalid stray continuation 0x80" (Encoding.utf8Decode [0x80]) ['\uFFFD']
  checkEq "invalid byte 0xFF" (Encoding.utf8Decode [0xFF]) ['\uFFFD']
  checkEq "overlong 2-byte C0 AF" (Encoding.utf8Decode [0xC0, 0xAF]) ['\uFFFD', '\uFFFD']
  checkEq "overlong 3-byte E0 9F 80" (Encoding.utf8Decode [0xE0, 0x9F, 0x80]) ['\uFFFD', '\uFFFD', '\uFFFD']
  checkEq "surrogate ED A0 80" (Encoding.utf8Decode [0xED, 0xA0, 0x80]) ['\uFFFD', '\uFFFD', '\uFFFD']
  checkEq "overlong 4-byte F0 8F 80 80" (Encoding.utf8Decode [0xF0, 0x8F, 0x80, 0x80]) ['\uFFFD', '\uFFFD', '\uFFFD', '\uFFFD']
  checkEq "above max 4-byte F4 90 80 80" (Encoding.utf8Decode [0xF4, 0x90, 0x80, 0x80]) ['\uFFFD', '\uFFFD', '\uFFFD', '\uFFFD']
  checkEq "truncated 2-byte EOF" (Encoding.utf8Decode [0xC2]) ['\uFFFD']
  checkEq "truncated 3-byte EOF" (Encoding.utf8Decode [0xE2, 0x82]) ['\uFFFD']
  checkEq "truncated 4-byte EOF" (Encoding.utf8Decode [0xF0, 0x90, 0x80]) ['\uFFFD']
  checkEq "prepend recovery C2 41" (Encoding.utf8Decode [0xC2, 0x41]) ['\uFFFD', 'A']
  checkEq "prepend recovery E2 82 41" (Encoding.utf8Decode [0xE2, 0x82, 0x41]) ['\uFFFD', 'A']

  -- 5. Output encoding & UTF-16BE/LE helpers.
  checkEq "isUTF16BELE utf16be" (Encoding.isUTF16BELE .utf16be) true
  checkEq "isUTF16BELE utf16le" (Encoding.isUTF16BELE .utf16le) true
  checkEq "isUTF16BELE utf8" (Encoding.isUTF16BELE .utf8) false
  checkEq "isUTF16BELE replacement" (Encoding.isUTF16BELE .replacement) false
  checkEq "getOutputEncoding utf8" (Encoding.getOutputEncoding .utf8) Encoding.utf8
  checkEq "getOutputEncoding replacement" (Encoding.getOutputEncoding .replacement) Encoding.utf8
  checkEq "getOutputEncoding utf16be" (Encoding.getOutputEncoding .utf16be) Encoding.utf8
  checkEq "getOutputEncoding utf16le" (Encoding.getOutputEncoding .utf16le) Encoding.utf8
  let customEnc := Encoding.Encoding.custom "ascii-only" asciiOnlyConsumer
  checkEq "getOutputEncoding custom" (Encoding.getOutputEncoding customEnc) customEnc

  -- 6. getEncoder, encodeOrFail, and encode (HTML error mode).
  let enc := Encoding.getEncoder .utf8
  checkEq "getEncoder .utf8 run" (enc.run ['A', '€']) ([0x41, 0xE2, 0x82, 0xAC], none, ([] : List Char))
  checkEq "encodeOrFail .utf8" (Encoding.encodeOrFail ['A', '€'] enc [])
    (none, [0x41, 0xE2, 0x82, 0xAC], ([] : List Char))
  checkEq "encodeOrFail custom failure"
    (Encoding.encodeOrFail ['A', '€', 'B'] (Encoding.getEncoder customEnc) [])
    (some 0x20AC, [0x41], ['B'])
  checkEq "encode HTML error mode"
    (Encoding.encode ['A', '€', 'B'] customEnc [])
    [0x41, 0x26, 0x23, 0x38, 0x33, 0x36, 0x34, 0x3B, 0x42]
  checkEq "utf8EncodeString matches utf8Encode"
    (Encoding.utf8EncodeString "Hello € 🚀")
    (Encoding.utf8Encode "Hello € 🚀".toList)

  IO.println "encoding_tests PASS"
