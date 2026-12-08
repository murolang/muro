defmodule Muro.EmitCSlotTest do
  use ExUnit.Case, async: false

  # A field of a parametric constructor is a `muro__slot`. A match that binds
  # it and hands it to a constructor or a function must unpack it once, to
  # the type the callee wants. These books pass a pattern-bound field of a
  # pointer instance and of a word instance onward, and the image must
  # compile with -Wall -Wextra -Werror and compute the right values.

  @book """
  data Box (S : Type) : Type where
    none : Box S
    two  : S → S → Box S

  data Tok : Type where
    tok : Nat → Tok

  data Wrap : Type where
    wrap : Tok → Wrap

  def tokNat : run Π (t : Tok) → Nat :=
    λ (t : Tok) →
      match t motive (λ _ → Nat)
        | tok n => n

  -- a pointer field into a constructor of another type
  def wrapAll : run Π (b : Box Tok) → Box Wrap :=
    λ (b : Box Tok) →
      match b motive (λ _ → Box Wrap)
        | none => none
        | two x y => two (wrap x) (wrap y)

  -- a pointer field into a call, and back out through a second field
  def firstNat : run Π (b : Box Tok) → Nat :=
    λ (b : Box Tok) →
      match b motive (λ _ → Nat)
        | none => 0
        | two x _ => tokNat x

  def swap : run Π (b : Box Tok) → Box Tok :=
    λ (b : Box Tok) →
      match b motive (λ _ → Box Tok)
        | none => none
        | two x y => two y x

  -- a word field into a call that wants the word
  def bump : run Π (w : U32) → U32 :=
    λ (w : U32) → addi w (toU32 1)

  def bumpFirst : run Π (b : Box U32) → U32 :=
    λ (b : Box U32) →
      match b motive (λ _ → U32)
        | none => toU32 0
        | two x _ => bump x

  def mkTwo : run Π (a : Nat) → Π (c : Nat) → Box Tok :=
    λ (a : Nat) → λ (c : Nat) → two (tok a) (tok c)

  def mkWords : run Π (a : U32) → Π (c : U32) → Box U32 :=
    λ (a : U32) → λ (c : U32) → two a c

  def unwrap : run Π (w : Wrap) → Nat :=
    λ (w : Wrap) →
      match w motive (λ _ → Nat)
        | wrap t => tokNat t

  def wrapFirst : run Π (b : Box Wrap) → Nat :=
    λ (b : Box Wrap) →
      match b motive (λ _ → Nat)
        | none => 0
        | two w _ => unwrap w
  """

  @main """
  #include <stdio.h>
  #include "slot.h"

  int main(void) {
    printf("%llu\\n", (unsigned long long)firstNat(swap(mkTwo(3, 9))));
    printf("%llu\\n", (unsigned long long)wrapFirst(wrapAll(mkTwo(5, 6))));
    printf("%u\\n", (unsigned)bumpFirst(mkWords(41, 7)));
    return 0;
  }
  """

  @tag timeout: 120_000
  test "a pattern-bound field of parametric data is unpacked once" do
    dir = Path.join(System.tmp_dir!(), "muro_c_slot_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    path = Path.join(dir, "slot.muro")
    File.write!(path, @book)
    {:ok, book} = Muro.Load.file(path)
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, header, source, _sigs} = Muro.Emit.C.prepare(book, "slot", path: path)

    refute source =~ "muro__slot_void((Tok *)muro__slot_void"
    refute source =~ ~r/slot_void\(\([A-Za-z_]+ \*\)muro__slot_void/
    refute source =~ "(uint32_t)((uint32_t)"

    File.write!(Path.join(dir, "slot.h"), header)
    File.write!(Path.join(dir, "slot.c"), source)
    File.write!(Path.join(dir, "main.c"), @main)

    {out, status} =
      System.cmd("cc", ~w(-Wall -Wextra -Werror -std=c11 -c slot.c -o slot.o),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out

    {out, status} =
      System.cmd("cc", ~w(-Wall -Wextra -Werror -std=c11 main.c slot.o -o main_bin),
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {out, status} = System.cmd(Path.join(dir, "main_bin"), [], stderr_to_stdout: true)
    assert status == 0
    assert out == "9\n5\n42\n"
  end
end
