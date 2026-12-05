module

public import Encoding.Prelude
public import Encoding.Generated

/-!
# Post-Generated Encoding Algebraic Models

Human-authored post-`Encoding.Generated` companion module (ADR 0010).
Defines clean computational algebraic UTF-8 encoding helpers needed by downstream
specifications (`utf8EncodeCharList`, `utf8EncodeList`, `utf8EncodeString`) cleanly
without importing `Encoding.Proofs.*` or `Encoding.Solution`.
-/

namespace Encoding

@[expose] public section

/-- Clean algebraic per-character UTF-8 encoder matching `encoding.bs` `UTF-8 encoder`. -/
def utf8EncodeCharList (c : Char) : List UInt8 :=
  let n := c.toNat
  if n ≤ 0x7F then
    [UInt8.ofNat n]
  else if n ≤ 0x7FF then
    [UInt8.ofNat (0xC0 + n / 64), UInt8.ofNat (0x80 + n % 64)]
  else if n ≤ 0xFFFF then
    [UInt8.ofNat (0xE0 + n / 4096),
     UInt8.ofNat (0x80 + (n / 64) % 64),
     UInt8.ofNat (0x80 + n % 64)]
  else
    [UInt8.ofNat (0xF0 + n / 262144),
     UInt8.ofNat (0x80 + (n / 4096) % 64),
     UInt8.ofNat (0x80 + (n / 64) % 64),
     UInt8.ofNat (0x80 + n % 64)]

/-- Algebraic UTF-8 encoding of a character list (`List.flatMap`). -/
def utf8EncodeList (cs : List Char) : List UInt8 :=
  cs.flatMap utf8EncodeCharList

/-- Algebraic UTF-8 encoding of a Lean `String`. -/
def utf8EncodeString (s : String) : List UInt8 :=
  utf8EncodeList s.toList

end

end Encoding
