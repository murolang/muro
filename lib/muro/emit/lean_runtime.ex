defmodule Muro.Emit.Lean.Runtime do
  @moduledoc false

  # The helpers a Lean image may call. Each is total and uses Lean 4 core
  # only. `source/1` takes the names the body mentions and returns those
  # helpers and the helpers they depend on, in this fixed order, so the
  # output does not depend on the order of first use.

  @helpers [
    {"MuroWord", [],
     """
     /-- A fixed-width word: `U8`, `U32`, and `U64` are residues of `Nat`
     modulo `2 ^ width`. `I64` is two's complement on the same 64 bits. -/
     class MuroWord (α : Type) where
       width : Nat
       bits : α → Nat
       ofBits : Nat → α
       signed : Bool

     instance : MuroWord UInt8 := ⟨8, UInt8.toNat, UInt8.ofNat, false⟩
     instance : MuroWord UInt32 := ⟨32, UInt32.toNat, UInt32.ofNat, false⟩
     instance : MuroWord UInt64 := ⟨64, UInt64.toNat, UInt64.ofNat, false⟩
     instance : MuroWord Int64 := ⟨64, fun x => x.toUInt64.toNat, fun n => (UInt64.ofNat n).toInt64, true⟩
     """},
    {"muroToInt", ["MuroWord"],
     """
     /-- The value of a word: the residue, or the signed value of an `I64`. -/
     def muroToInt {α : Type} [MuroWord α] (x : α) : Int :=
       let n := MuroWord.bits x
       let w := MuroWord.width α
       if MuroWord.signed (α := α) && decide (2 ^ (w - 1) ≤ n) then (n : Int) - ((2 ^ w : Nat) : Int)
       else (n : Int)
     """},
    {"muroOfInt", ["MuroWord"],
     """
     /-- The word whose value is `z` modulo `2 ^ width`. -/
     def muroOfInt {α : Type} [MuroWord α] (z : Int) : α :=
       MuroWord.ofBits (Int.toNat (z % ((2 ^ MuroWord.width α : Nat) : Int)))
     """},
    {"muroInRange", ["MuroWord"],
     """
     /-- True when `z` is the value of some word. -/
     def muroInRange (α : Type) [MuroWord α] (z : Int) : Bool :=
       let w := MuroWord.width α
       if MuroWord.signed (α := α) then
         decide (-(((2 ^ (w - 1) : Nat)) : Int) ≤ z) && decide (z < (((2 ^ (w - 1) : Nat)) : Int))
       else decide (0 ≤ z) && decide (z < (((2 ^ w : Nat)) : Int))
     """},
    {"muroCast", ["MuroWord"],
     """
     /-- The residue of the bits of `x` at the width of the result. -/
     def muroCast {α β : Type} [MuroWord α] [MuroWord β] (x : α) : β :=
       MuroWord.ofBits (MuroWord.bits x)
     """},
    {"muroToNat", ["MuroWord"],
     """
     /-- The canonical residue of a word. `toNat` of `I64` `-1` is `2 ^ 64 - 1`. -/
     def muroToNat {α : Type} [MuroWord α] (x : α) : Nat := MuroWord.bits x
     """},
    {"muroLt", ["muroToInt"],
     """
     /-- Order on the value: signed for `I64`. -/
     def muroLt {α : Type} [MuroWord α] (x y : α) : Bool := decide (muroToInt x < muroToInt y)
     """},
    {"muroLe", ["muroToInt"],
     """
     /-- Order on the value: signed for `I64`. -/
     def muroLe {α : Type} [MuroWord α] (x y : α) : Bool := decide (muroToInt x ≤ muroToInt y)
     """},
    {"muroShl", ["MuroWord"],
     """
     /-- Left shift. An amount at or past the width is `0`. -/
     def muroShl {α : Type} [MuroWord α] (x : α) (n : Nat) : α :=
       if n < MuroWord.width α then MuroWord.ofBits (MuroWord.bits x * 2 ^ n) else MuroWord.ofBits 0
     """},
    {"muroShr", ["muroToInt", "muroOfInt"],
     """
     /-- Right shift: logical for an unsigned word, arithmetic for `I64`.
     An amount past the width fills with the sign. -/
     def muroShr {α : Type} [MuroWord α] (x : α) (n : Nat) : α :=
       muroOfInt (Int.ediv (muroToInt x) (((2 ^ (min n (MuroWord.width α))) : Nat) : Int))
     """},
    {"muroCAdd", ["muroToInt", "muroOfInt", "muroInRange"],
     """
     /-- Checked addition: `none` when the value does not fit. -/
     def muroCAdd {α : Type} [MuroWord α] (x y : α) : Option α :=
       let z := muroToInt x + muroToInt y
       if muroInRange α z then some (muroOfInt z) else none
     """},
    {"muroCSub", ["muroToInt", "muroOfInt", "muroInRange"],
     """
     /-- Checked subtraction: `none` when the value does not fit. -/
     def muroCSub {α : Type} [MuroWord α] (x y : α) : Option α :=
       let z := muroToInt x - muroToInt y
       if muroInRange α z then some (muroOfInt z) else none
     """},
    {"muroCMul", ["muroToInt", "muroOfInt", "muroInRange"],
     """
     /-- Checked multiplication: `none` when the value does not fit. -/
     def muroCMul {α : Type} [MuroWord α] (x y : α) : Option α :=
       let z := muroToInt x * muroToInt y
       if muroInRange α z then some (muroOfInt z) else none
     """},
    {"muroDiv", ["muroToInt", "muroOfInt", "muroInRange"],
     """
     /-- Division truncated toward zero. `none` for a zero divisor and for
     `I64` minimum divided by `-1`. -/
     def muroDiv {α : Type} [MuroWord α] (x y : α) : Option α :=
       let a := muroToInt x
       let b := muroToInt y
       if b = 0 then none
       else if muroInRange α (Int.tdiv a b) then some (muroOfInt (Int.tdiv a b)) else none
     """},
    {"muroRem", ["muroToInt", "muroOfInt", "muroInRange"],
     """
     /-- Remainder with the sign of the dividend. `none` exactly when
     `muroDiv` is `none`. -/
     def muroRem {α : Type} [MuroWord α] (x y : α) : Option α :=
       let a := muroToInt x
       let b := muroToInt y
       if b = 0 then none
       else if muroInRange α (Int.tdiv a b) then some (muroOfInt (Int.tmod a b)) else none
     """},
    {"muroBLen", [],
     """
     /-- Octet length. -/
     def muroBLen (s : ByteArray) : UInt64 := UInt64.ofNat s.size
     """},
    {"muroBEq", [],
     """
     /-- Octet-wise equality. -/
     def muroBEq (a b : ByteArray) : Bool := decide (a.data.toList = b.data.toList)
     """},
    {"muroBCat", [],
     """
     /-- Concatenation. -/
     def muroBCat (a b : ByteArray) : ByteArray := ⟨(a.data.toList ++ b.data.toList).toArray⟩
     """},
    {"muroBSub", [],
     """
     /-- The `len` octets at `off`. Out of range is empty. -/
     def muroBSub (s : ByteArray) (off len : UInt64) : ByteArray :=
       let o := off.toNat
       let l := len.toNat
       if o ≤ s.size ∧ l ≤ s.size - o then ⟨((s.data.toList.drop o).take l).toArray⟩ else ⟨#[]⟩
     """},
    {"muroBGet", [],
     """
     /-- The octet at `i`, or `none`. -/
     def muroBGet (s : ByteArray) (i : UInt64) : Option UInt8 := s.data.toList[i.toNat]?
     """},
    {"muroBTil", [],
     """
     /-- The prefix before the first `b`, or the whole view when there is none. -/
     def muroBTil (s : ByteArray) (b : UInt8) : ByteArray :=
       ⟨(s.data.toList.takeWhile (fun c => c != b)).toArray⟩
     """},
    {"muroBAft", [],
     """
     /-- The suffix strictly after the first `b`, or empty when there is none. -/
     def muroBAft (s : ByteArray) (b : UInt8) : ByteArray :=
       match s.data.toList.dropWhile (fun c => c != b) with
       | [] => ⟨#[]⟩
       | _ :: rest => ⟨rest.toArray⟩
     """},
    {"muroBFoldList", [],
     """
     /-- One step per octet, first to last, with the rest of the view. -/
     def muroBFoldList {α : Type} (step : UInt8 → ByteArray → α → α) : List UInt8 → α → α
       | [], acc => acc
       | b :: rest, acc => muroBFoldList step rest (step b ⟨rest.toArray⟩ acc)
     """},
    {"muroBFold", ["muroBFoldList"],
     """
     /-- A left fold over the octets of a view. -/
     def muroBFold {α : Type} (step : UInt8 → ByteArray → α → α) (z : α) (s : ByteArray) : α :=
       muroBFoldList step s.data.toList z
     """},
    {"muroBytes", [],
     """
     /-- A view of literal octets. -/
     def muroBytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
     """},
    {"instReprByteArrayMuro", [],
     """
     /-- A view prints as its octets. -/
     instance instReprByteArrayMuro : Repr ByteArray := ⟨fun b _ => repr b.data.toList⟩
     """}
  ]

  @names Enum.map(@helpers, &elem(&1, 0))

  @doc false
  def names, do: @names

  @doc false
  # Every helper source, for reserving the unqualified names they mention.
  def templates do
    Enum.map_join(@helpers, "\n", fn {_, _, src} -> src end)
  end

  @doc false
  # The helpers `text` mentions, closed under dependency, in table order.
  def source(text) when is_binary(text) do
    direct =
      Enum.filter(@names, fn name ->
        Regex.match?(~r/(?<![A-Za-z0-9_'.])#{name}(?![A-Za-z0-9_'])/, text)
      end)

    wanted = close(MapSet.new(direct))

    @helpers
    |> Enum.filter(fn {name, _, _} -> MapSet.member?(wanted, name) end)
    |> Enum.map_join("\n", fn {_, _, src} -> src end)
  end

  defp close(set) do
    more =
      Enum.reduce(@helpers, set, fn {name, deps, _}, acc ->
        if MapSet.member?(acc, name), do: MapSet.union(acc, MapSet.new(deps)), else: acc
      end)

    if MapSet.equal?(more, set), do: set, else: close(more)
  end
end
