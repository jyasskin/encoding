module

public import Bikeshed2Lean
public import Infra

/-!
# Encoding Standard Runtime Primitives

Prelude primitive bindings for the WHATWG Encoding Standard (`encoding.bs`).
Contains ONLY runtime primitive types (`IOQueue`, `HandlerResult`, `ErrorMode`, `EncodeOrFailFn`,
`Encoder`, `Encoding`, `HandlerInstance`, `CodecHandler`, `QueuePush`), immediate queue
operations (`read`, `readN`, `peekN`, `push`, `prepend`, `restore`), and the total well-founded
`processQueue` loop driver corresponding to WHATWG Encoding terminology
(`#terminology`, `#encodings`, `#specification-hooks`).

All spec algorithms (`UTF-8 decoder`, `UTF-8 encoder`, `UTF-8 decode`,
`UTF-8 decode without BOM`, `UTF-8 encode`, `encode`, `encode or fail`,
`get an encoder`, `get an output encoding`, `process an item`, `UTF-16BE/LE`)
are compiled directly from `encoding.bs` into `Encoding.Generated`.
-/

namespace Encoding

@[expose] public section

/-- Finite immediate WHATWG `I/O queue` (`#concept-stream`), represented directly as `List`.
    `end-of-queue` (`#end-of-stream`) is represented as `none` at read/handler boundaries. -/
abbrev IOQueue (α : Type) : Type := List α

namespace IOQueue

/-- Read one item from an `I/O queue`, returning `none` (`end-of-queue`) when empty. -/
def read {α : Type} : IOQueue α → Option α × IOQueue α
  | [] => (none, [])
  | x :: xs => (some x, xs)

/-- Read up to `n` items from an `I/O queue`, returning the consumed items and remainder. -/
def readN {α : Type} (n : Nat) (q : IOQueue α) : List α × IOQueue α :=
  (q.take n, q.drop n)

/-- Peek up to `n` items from an `I/O queue` without modifying it. -/
def peekN {α : Type} (n : Nat) (q : IOQueue α) : List α :=
  q.take n

/-- Push a single concrete item onto the back of an `I/O queue`. -/
def push {α : Type} (q : IOQueue α) (x : α) : IOQueue α :=
  q ++ [x]

/-- Push a sequence of concrete items onto the back of an `I/O queue`. -/
def pushMany {α : Type} (q : IOQueue α) (xs : List α) : IOQueue α :=
  q ++ xs

/-- Push an optional item (`none` denotes `end-of-queue`, which is a no-op on finite lists). -/
def pushItem {α : Type} (q : IOQueue α) : Option α → IOQueue α
  | none => q
  | some x => q ++ [x]

/-- Prepend a concrete item onto the front of an `I/O queue`. -/
def prepend {α : Type} (q : IOQueue α) (x : α) : IOQueue α :=
  x :: q

/-- Restore a sequence of items onto the front of an `I/O queue`. -/
def restore {α : Type} (q : IOQueue α) (xs : List α) : IOQueue α :=
  xs ++ q

end IOQueue

/-- Polymorphic push interface supporting single items, item lists, `end-of-queue` (`Option β`),
    and mode-gated decoder/encoder branches inside `process an item`. -/
class QueuePush (β γ : Type) where
  pushVal : IOQueue β → γ → IOQueue β

instance {β : Type} : QueuePush β β where
  pushVal q x := q ++ [x]

instance {β : Type} : QueuePush β (List β) where
  pushVal q xs := q ++ xs

instance {β : Type} : QueuePush β (Option β) where
  pushVal q
    | none => q
    | some x => q ++ [x]

instance : QueuePush UInt8 Char where
  pushVal q _ := q

instance : QueuePush Char (List UInt8) where
  pushVal q _ := q

/-- Result returned by an encoding/decoding handler or `process an item`
    (`#finished`, `#continue`, `#error`, and item-list `#result`). -/
inductive HandlerResult (α : Type) where
  | finished
  | items (vals : List α)
  | error (cp : Option Char := none)
  | cont
  deriving DecidableEq, Repr, Inhabited

instance {α : Type} : Coe α (HandlerResult α) := ⟨fun x => .items [x]⟩
instance {α : Type} : Coe (List α) (HandlerResult α) := ⟨HandlerResult.items⟩

/-- Error mode (`#error-mode`) for `process a queue` / `process an item`. -/
inductive ErrorMode where
  | replacement
  | fatal
  | html
  deriving DecidableEq, Repr, Inhabited

/-- Type of `encode or fail` consumer callbacks expected by downstream specs (such as URL). -/
abbrev EncodeOrFailFn := Bikeshed2Lean.QueueConsumer Char UInt8 Nat

/-- Recursive driver backing `handlerToQueueConsumer`. -/
def handlerToQueueConsumerAux (h : IOQueue Char → Option Char → HandlerResult UInt8) :
    List Char → List UInt8 × Option Nat × List Char
  | [] => ([], none, [])
  | c :: cs =>
    match h cs (some c) with
    | .items bs =>
      let (restBytes, err?, rem) := handlerToQueueConsumerAux h cs
      (bs ++ restBytes, err?, rem)
    | .error cp? => ([], some (cp?.getD c).toNat, cs)
    | .finished => ([], none, cs)
    | .cont => handlerToQueueConsumerAux h cs

/-- Well-founded progress proof backing `handlerToQueueConsumer`. -/
theorem handlerToQueueConsumerAux_progress (h : IOQueue Char → Option Char → HandlerResult UInt8) :
    ∀ xs, (handlerToQueueConsumerAux h xs).2.2.length ≤ xs.length ∧
      ((handlerToQueueConsumerAux h xs).2.1.isSome →
        (handlerToQueueConsumerAux h xs).2.2.length < xs.length) := by
  intro xs
  induction xs with
  | nil => simp [handlerToQueueConsumerAux]
  | cons c cs ih =>
    simp only [handlerToQueueConsumerAux]
    cases h cs (some c) with
    | items bs =>
      rcases ih with ⟨hle, hlt⟩
      exact ⟨Nat.le_trans hle (Nat.le_succ _), fun hs => Nat.lt_of_lt_of_le (hlt hs) (Nat.le_succ _)⟩
    | error cp? => simp
    | finished => simp
    | cont =>
      rcases ih with ⟨hle, hlt⟩
      exact ⟨Nat.le_trans hle (Nat.le_succ _), fun hs => Nat.lt_of_lt_of_le (hlt hs) (Nat.le_succ _)⟩

/-- Build a terminating `EncodeOrFailFn` (`QueueConsumer Char UInt8 Nat`) from any
    stateless character encoder handler `IOQueue Char → Option Char → HandlerResult UInt8`. -/
def handlerToQueueConsumer (h : IOQueue Char → Option Char → HandlerResult UInt8) : EncodeOrFailFn where
  run := handlerToQueueConsumerAux h
  progress := handlerToQueueConsumerAux_progress h

@[simp] theorem handlerToQueueConsumer_nil (h : IOQueue Char → Option Char → HandlerResult UInt8) :
    (handlerToQueueConsumer h).run [] = ([], none, []) := rfl

@[simp] theorem handlerToQueueConsumer_cons (h : IOQueue Char → Option Char → HandlerResult UInt8)
    (c : Char) (cs : List Char) :
    (handlerToQueueConsumer h).run (c :: cs) =
      match h cs (some c) with
      | .items bs =>
        let (restBytes, err?, rem) := (handlerToQueueConsumer h).run cs
        (bs ++ restBytes, err?, rem)
      | .error cp? => ([], some (cp?.getD c).toNat, cs)
      | .finished => ([], none, cs)
      | .cont => (handlerToQueueConsumer h).run cs := rfl

/-- Stateful handler instance pairing state `σ`, step function, and well-founded queue rank. -/
structure HandlerInstance (α β σ : Type) where
  state : σ
  step : σ → IOQueue α → Option α → HandlerResult β × IOQueue α × σ
  rank : IOQueue α → σ → Nat := fun q _ => q.length

/-- Runtime encoder instance exposing `.run`/`.progress` (`EncodeOrFailFn`) for URL
    `effect="mut-queue"` callers, plus handler backing for `process a queue`. -/
structure Encoder extends EncodeOrFailFn where
  step? : Option (IOQueue Char → Option Char → HandlerResult UInt8) := none
  pendingErr? : Option Char := none

/-- Construct an `Encoder` directly from a stateless character encoder handler. -/
def Encoder.ofStep (h : IOQueue Char → Option Char → HandlerResult UInt8) : Encoder where
  toQueueConsumer := handlerToQueueConsumer h
  step? := some h

/-- Construct an `Encoder` from a raw legacy `EncodeOrFailFn` consumer. -/
def Encoder.ofConsumer (c : EncodeOrFailFn) : Encoder where
  toQueueConsumer := c
  step? := none

/-- Uniform handler interface shared by stateful decoders (`HandlerInstance`) and `Encoder`. -/
class CodecHandler (H : Type) (α β : outParam Type) where
  runStep : H → IOQueue α → Option α → HandlerResult β × IOQueue α × H
  rank : H → IOQueue α → Nat

instance {α β σ : Type} : CodecHandler (HandlerInstance α β σ) α β where
  runStep h q item :=
    let (res, q', st') := h.step h.state q item
    (res, q', { h with state := st' })
  rank h q := h.rank q h.state

instance : CodecHandler Encoder Char UInt8 where
  runStep e q item :=
    match e.step? with
    | some h => (h q item, q, e)
    | none =>
      match e.pendingErr? with
      | some ec =>
        let restored := match item with | none => q | some ch => ch :: q
        (.error (some ec), restored, { e with pendingErr? := none })
      | none =>
        match item with
        | none => (.finished, q, e)
        | some ch =>
          let (bs, err?, rem) := e.toQueueConsumer.run (ch :: q)
          if bs.isEmpty then
            match err? with
            | some cp => (.error (some (Char.ofNat cp)), rem, e)
            | none => (.items [], rem, e)
          else
            (.items bs, rem, { e with pendingErr? := err?.map Char.ofNat })
  rank e q := 2 * q.length + (if e.pendingErr?.isSome then 1 else 0)

/-- WHATWG `encoding` (`#encoding`), covering the in-scope encodings (`utf8`,
    `replacement`, `utf16be`, `utf16le`) plus an open `custom` variant for
    downstream legacy encoding tests (e.g. URL query encoding). -/
inductive Encoding where
  | utf8
  | replacement
  | utf16be
  | utf16le
  | custom (name : String) (encoder : EncodeOrFailFn)
  deriving Inhabited

instance : BEq Encoding where
  beq
    | .utf8, .utf8 => true
    | .replacement, .replacement => true
    | .utf16be, .utf16be => true
    | .utf16le, .utf16le => true
    | .custom n1 _, .custom n2 _ => n1 == n2
    | _, _ => false

instance : Repr Encoding where
  reprPrec
    | .utf8, _ => "Encoding.utf8"
    | .replacement, _ => "Encoding.replacement"
    | .utf16be, _ => "Encoding.utf16be"
    | .utf16le, _ => "Encoding.utf16le"
    | .custom n _, _ => s!"Encoding.custom {repr n}"

export Encoding (utf8 replacement utf16be utf16le)

/-- Generic decoder instance builder (accepts compiled step and rank; initializes state via `Inhabited`). -/
def mkDecoderFrom {σ : Type} [Inhabited σ] (_enc : Encoding)
    (cfg : (σ → IOQueue UInt8 → Option UInt8 → HandlerResult Char × IOQueue UInt8 × σ) ×
      (IOQueue UInt8 → σ → Nat)) : HandlerInstance UInt8 Char σ :=
  { state := default, step := cfg.1, rank := cfg.2 }

/-- Generic encoder instance builder parameterized by the compiled `.utf8` item encoder. -/
def mkEncodingEncoder (enc : Encoding)
    (utf8Step : IOQueue Char → Option Char → HandlerResult UInt8) : Encoder :=
  match enc with
  | .custom _ c => Encoder.ofConsumer c
  | _ => Encoder.ofStep utf8Step

/-- Total well-founded `process a queue` driver (`encoding.bs` `#concept-encoding-run`).
    Repeatedly invokes `stepItem` on items read from `input` while it returns `.cont`
    and `CodecHandler.rank nextED nextInput < CodecHandler.rank ed input`. -/
def processQueue {H α β : Type} [CodecHandler H α β]
    (ed : H) (input : IOQueue α) (output : IOQueue β) (mode : ErrorMode)
    (stepItem : Option α → H → IOQueue α → IOQueue β → ErrorMode →
      HandlerResult β × IOQueue α × IOQueue β × H) :
    HandlerResult β × IOQueue α × IOQueue β × H :=
  let (item, restInput) := IOQueue.read input
  let (res, nextInput, nextOutput, nextED) := stepItem item ed restInput output mode
  match res with
  | .cont =>
    if _h : CodecHandler.rank nextED nextInput < CodecHandler.rank ed input then
      processQueue nextED nextInput nextOutput mode stepItem
    else
      (.error none, nextInput, nextOutput, nextED)
  | _ => (res, nextInput, nextOutput, nextED)
termination_by CodecHandler.rank ed input

end

end Encoding
