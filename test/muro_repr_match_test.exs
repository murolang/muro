defmodule Muro.ReprMatchTest do
  use ExUnit.Case, async: false

  test "constructor match evidence checks for the issue 593 rows" do
    assert check_src(rows_book()) == :ok

    mod = elixir!(rows_book(), ReprMatchRows)

    assert mod.decode_nat_row(%{"x" => nil}) ==
             {:error, {[], {:constraint, :mkNat, 1, "ok"}}}

    assert {:ok, {:mkNat, {:just, 3}, :tt}, t_nat} = mod.decode_nat_row(%{"x" => 3})
    assert mod.encode_nat_row({:mkNat, {:just, 3}, :tt}, t_nat) == %{"x" => 3}
    assert {:ok, {:mkNat, {:just, 3}, :tt}, _} = mod.decode_nat_row(%{"x" => 3})

    assert mod.decode_sign_row(%{"x" => -1.5}) ==
             {:error, {[], {:constraint, :mkSign, 1, "ok"}}}

    assert {:ok, {:mkSign, {:from_zero, 1_500_000}, :tt}, t_sign} =
             mod.decode_sign_row(%{"x" => 1.5})

    assert mod.encode_sign_row({:mkSign, {:from_zero, 1_500_000}, :tt}, t_sign) == %{"x" => 1.5}

    assert {:ok, {:mkSign, {:from_zero, 1_500_000}, :tt}, _} =
             mod.decode_sign_row(
               mod.encode_sign_row({:mkSign, {:from_zero, 1_500_000}, :tt}, t_sign)
             )

    assert {:ok, {:mkSign, {:from_zero, 0}, :tt}, t0} = mod.decode_sign_row(%{"x" => 0})
    assert mod.encode_sign_row({:mkSign, {:from_zero, 0}, :tt}, t0) == %{"x" => 0}

    # A negative value that rounds to zero keeps the non-negative constructor.
    assert {:ok, {:mkSign, {:from_zero, 0}, :tt}, tz} =
             mod.decode_sign_row(%{"x" => -0.0000004})

    encoded_zero = mod.encode_sign_row({:mkSign, {:from_zero, 0}, :tt}, tz)
    assert encoded_zero == %{"x" => 0}
    assert {:ok, {:mkSign, {:from_zero, 0}, :tt}, _} = mod.decode_sign_row(encoded_zero)

    assert {:ok, {:mkSignMaybe, :nothing, :tt}, t_nil} = mod.decode_sign_maybe_row(%{"x" => nil})
    assert mod.encode_sign_maybe_row({:mkSignMaybe, :nothing, :tt}, t_nil) == %{"x" => nil}

    assert {:ok, {:mkSignMaybe, {:just, {:from_zero, 1_500_000}}, :tt}, t_sm} =
             mod.decode_sign_maybe_row(%{"x" => 1.5})

    assert mod.encode_sign_maybe_row(
             {:mkSignMaybe, {:just, {:from_zero, 1_500_000}}, :tt},
             t_sm
           ) == %{"x" => 1.5}

    assert mod.decode_sign_maybe_row(%{"x" => -1.5}) ==
             {:error, {[], {:constraint, :mkSignMaybe, 1, "ok"}}}

    assert {:ok, {:mkBool, true, :tt}, t_bool} = mod.decode_bool_row(%{"x" => true})
    assert mod.encode_bool_row({:mkBool, true, :tt}, t_bool) == %{"x" => true}
    assert mod.decode_bool_row(%{"x" => false}) == {:error, {[], {:constraint, :mkBool, 1, "ok"}}}

    assert mod.decode_bool_maybe_row(%{"x" => nil}) ==
             {:error, {[], {:constraint, :mkBoolMaybe, 1, "ok"}}}

    assert {:ok, {:mkBoolMaybe, {:just, true}, :tt}, tb1} =
             mod.decode_bool_maybe_row(%{"x" => true})

    assert mod.encode_bool_maybe_row({:mkBoolMaybe, {:just, true}, :tt}, tb1) == %{"x" => true}

    assert {:ok, {:mkBoolMaybe, {:just, false}, :tt}, tb2} =
             mod.decode_bool_maybe_row(%{"x" => false})

    assert mod.encode_bool_maybe_row({:mkBoolMaybe, {:just, false}, :tt}, tb2) == %{"x" => false}

    assert {:ok, {:mkColor, :red, :tt}, tc} = mod.decode_color_row(%{"x" => "RED"})
    assert mod.encode_color_row({:mkColor, :red, :tt}, tc) == %{"x" => "RED"}

    assert mod.decode_color_row(%{"x" => "BLUE"}) ==
             {:error, {[], {:constraint, :mkColor, 1, "ok"}}}

    assert mod.decode_color_maybe_row(%{"x" => nil}) ==
             {:error, {[], {:constraint, :mkColorMaybe, 1, "ok"}}}

    assert {:ok, {:mkColorMaybe, {:just, :red}, :tt}, tcr} =
             mod.decode_color_maybe_row(%{"x" => "RED"})

    assert mod.encode_color_maybe_row({:mkColorMaybe, {:just, :red}, :tt}, tcr) == %{"x" => "RED"}

    assert {:ok, {:mkColorMaybe, {:just, :blue}, :tt}, tcb} =
             mod.decode_color_maybe_row(%{"x" => "BLUE"})

    assert mod.encode_color_maybe_row({:mkColorMaybe, {:just, :blue}, :tt}, tcb) == %{
             "x" => "BLUE"
           }

    assert {:ok, {:mkBound, {:from_zero, 1_000_000}, :tt}, t_bound} =
             mod.decode_bound_row(%{"x" => 1.0})

    assert mod.encode_bound_row({:mkBound, {:from_zero, 1_000_000}, :tt}, t_bound) == %{
             "x" => 1.0
           }

    assert mod.decode_bound_row(%{"x" => 1.5}) ==
             {:error, {[], {:constraint, :mkBound, 1, "ok"}}}

    assert {:ok, {:mkBound, {:from_zero, 0}, :tt}, _} = mod.decode_bound_row(%{"x" => -0.0000004})

    assert {:ok, {:mkWrap, {:wrap, 5}, :tt}, tw} = mod.decode_wrap_row(%{"x" => 5})
    assert mod.encode_wrap_row({:mkWrap, {:wrap, 5}, :tt}, tw) == %{"x" => 5}
    assert mod.decode_wrap_row(%{"x" => 11}) == {:error, {[], {:constraint, :mkWrap, 1, "ok"}}}

    assert {:ok, {:mkErased, true}, te} = mod.decode_erased_row(%{"x" => true})
    assert mod.encode_erased_row({:mkErased, true}, te) == %{"x" => true}

    assert mod.decode_erased_row(%{"x" => false}) ==
             {:error, {[], {:constraint, :mkErased, 1, "ok"}}}
  end

  test "an unsupported match evidence field names the field" do
    src = """
    data Color : Type where
      red : Color
      blue : Color

    repr Color := red => "RED" | blue => "BLUE"

    def Ok : spec Π (x : Color) → Type :=
      λ (x : Color) →
        match x motive (λ _ → Type)
          | red => Nat
          | blue => Nat

    data Row : Type where
      mkRow : Π (x : Color) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => Color }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "field ok"
    assert msg =~ "match evidence field is not supported"
    refute msg =~ "fields but the shape binds"
  end

  test "a match on a Nat field names the unsupported evidence field" do
    src = """
    def Ok : spec Π (x : Nat) → Type :=
      λ (x : Nat) →
        match x motive (λ _ → Type)
          | 0 => Empty
          | suc n => Unit

    data Row : Type where
      mkRow : Π (x : Nat) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => integer }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
    refute msg =~ "fields but the shape binds"
  end

  test "a nested match on the Nat payload of Maybe Nat names the unsupported evidence field" do
    src = """
    import "std:maybe.muro"

    def Ok : spec Π (x : Maybe Nat) → Type :=
      λ (x : Maybe Nat) →
        match x motive (λ _ → Type)
          | nothing => Unit
          | just y => (match y motive (λ _ → Type) | 0 => Empty | suc n => Unit)

    data Row : Type where
      mkRow : Π (x : Maybe Nat) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => nullable integer }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
    refute msg =~ "fields but the shape binds"
  end

  test "an erased match on a Nat field names the unsupported evidence field" do
    # An erased evidence field is still a match evidence field (#593), so an
    # unsupported match on it is refused by name, as for a non-erased one.
    src = """
    def Ok : spec Π (x : Nat) → Type :=
      λ (x : Nat) →
        match x motive (λ _ → Type)
          | 0 => Empty
          | suc n => Unit

    data Row : Type where
      mkRow : Π (x : Nat) → Π (- ok : Ok x) → Row

    repr Row := map open { "x" => integer }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
    refute msg =~ "fields but the shape binds"
  end

  test "an erased nested match on the Nat payload of Maybe Nat names the unsupported evidence field" do
    src = """
    import "std:maybe.muro"

    def Ok : spec Π (x : Maybe Nat) → Type :=
      λ (x : Maybe Nat) →
        match x motive (λ _ → Type)
          | nothing => Unit
          | just y => (match y motive (λ _ → Type) | 0 => Empty | suc n => Unit)

    data Row : Type where
      mkRow : Π (x : Maybe Nat) → Π (- ok : Ok x) → Row

    repr Row := map open { "x" => nullable integer }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
    refute msg =~ "fields but the shape binds"
  end

  test "a local definition named Le keeps the field-count error, not the match one" do
    src = """
    data Le : Nat → Nat → Type where
      le : Π (m : Nat) → Π (n : Nat) → Le m n

    def Ok : spec Π (x : Nat) → Type :=
      λ (x : Nat) → Le x 3

    data Row : Type where
      mkRow : Π (x : Nat) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => integer }
    """

    assert {:error, msg} = check_src(src)

    # A local `Le` is not a constraint. It stays a host field, as on main,
    # so the error is the field-count mismatch and not the match refusal.
    assert msg =~ "constructor mkRow has 2 fields but the shape binds 1"
    refute msg =~ "match evidence field is not supported"
  end

  test "a non-erased Maybe Nat match whose arms are not constraints names the unsupported evidence field" do
    src = """
    import "std:maybe.muro"

    def Ok : spec Π (x : Maybe Nat) → Type :=
      λ (x : Maybe Nat) →
        match x motive (λ _ → Type)
          | nothing => Nat
          | just y => Nat

    data Row : Type where
      mkRow : Π (x : Maybe Nat) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => nullable integer }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
    refute msg =~ "fields but the shape binds"
  end

  test "an erased Maybe Nat match whose arms are not constraints names the unsupported evidence field" do
    src = """
    import "std:maybe.muro"

    def Ok : spec Π (x : Maybe Nat) → Type :=
      λ (x : Maybe Nat) →
        match x motive (λ _ → Type)
          | nothing => Nat
          | just y => Nat

    data Row : Type where
      mkRow : Π (x : Maybe Nat) → Π (- ok : Ok x) → Row

    repr Row := map open { "x" => nullable integer }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
    refute msg =~ "fields but the shape binds"
  end

  test "a non-erased Maybe String match whose arms are not constraints names the unsupported evidence field" do
    src = """
    import "std:maybe.muro"

    def Ok : spec Π (x : Maybe String) → Type :=
      λ (x : Maybe String) →
        match x motive (λ _ → Type)
          | nothing => Nat
          | just y => Nat

    data Row : Type where
      mkRow : Π (x : Maybe String) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => nullable string }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
    refute msg =~ "fields but the shape binds"
  end

  test "an erased Maybe String match whose arms are not constraints names the unsupported evidence field" do
    src = """
    import "std:maybe.muro"

    def Ok : spec Π (x : Maybe String) → Type :=
      λ (x : Maybe String) →
        match x motive (λ _ → Type)
          | nothing => Nat
          | just y => Nat

    data Row : Type where
      mkRow : Π (x : Maybe String) → Π (- ok : Ok x) → Row

    repr Row := map open { "x" => nullable string }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
    refute msg =~ "fields but the shape binds"
  end

  test "a non-erased hyphenated maybe-like Nat match with constraint arms is accepted" do
    src = """
    import "std:le.muro"

    data Choice (A : Type) : Type where
      no-value : Choice A
      has-value : A → Choice A

    def Ok : spec Π (x : Choice Nat) → Type :=
      λ (x : Choice Nat) →
        match x motive (λ _ → Type)
          | no-value => Unit
          | has-value y => Le y 10

    data Row : Type where
      mkRow : Π (x : Choice Nat) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => nullable integer }
    """

    assert check_src(src) == :ok
  end

  test "an erased hyphenated maybe-like Nat match with constraint arms is accepted" do
    src = """
    import "std:le.muro"

    data Choice (A : Type) : Type where
      no-value : Choice A
      has-value : A → Choice A

    def Ok : spec Π (x : Choice Nat) → Type :=
      λ (x : Choice Nat) →
        match x motive (λ _ → Type)
          | no-value => Unit
          | has-value y => Le y 10

    data RowE : Type where
      mkRowE : Π (x : Choice Nat) → Π (- ok : Ok x) → RowE

    repr RowE := map open { "x" => nullable integer }
    """

    assert check_src(src) == :ok
  end

  test "a non-erased hyphenated maybe-like String match with constraint arms is accepted" do
    src = """
    import "std:le.muro"

    data Choice (A : Type) : Type where
      no-value : Choice A
      has-value : A → Choice A

    def Ok : spec Π (x : Choice String) → Type :=
      λ (x : Choice String) →
        match x motive (λ _ → Type)
          | no-value => Unit
          | has-value y => Le (strLen y) 10

    data Row : Type where
      mkRow : Π (x : Choice String) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => nullable string }
    """

    assert check_src(src) == :ok
  end

  test "an erased hyphenated maybe-like String match with constraint arms is accepted" do
    src = """
    import "std:le.muro"

    data Choice (A : Type) : Type where
      no-value : Choice A
      has-value : A → Choice A

    def Ok : spec Π (x : Choice String) → Type :=
      λ (x : Choice String) →
        match x motive (λ _ → Type)
          | no-value => Unit
          | has-value y => Le (strLen y) 10

    data RowE : Type where
      mkRowE : Π (x : Choice String) → Π (- ok : Ok x) → RowE

    repr RowE := map open { "x" => nullable string }
    """

    assert check_src(src) == :ok
  end

  test "a non-erased hyphenated maybe-like Nat match whose arms are not constraints names the unsupported evidence field" do
    src = """
    data Choice (A : Type) : Type where
      no-value : Choice A
      has-value : A → Choice A

    def Ok : spec Π (x : Choice Nat) → Type :=
      λ (x : Choice Nat) →
        match x motive (λ _ → Type)
          | no-value => Nat
          | has-value y => Nat

    data Row : Type where
      mkRow : Π (x : Choice Nat) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => nullable integer }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
  end

  test "an erased hyphenated maybe-like Nat match whose arms are not constraints names the unsupported evidence field" do
    src = """
    data Choice (A : Type) : Type where
      no-value : Choice A
      has-value : A → Choice A

    def Ok : spec Π (x : Choice Nat) → Type :=
      λ (x : Choice Nat) →
        match x motive (λ _ → Type)
          | no-value => Nat
          | has-value y => Nat

    data Row : Type where
      mkRow : Π (x : Choice Nat) → Π (- ok : Ok x) → Row

    repr Row := map open { "x" => nullable integer }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
  end

  test "a non-erased hyphenated maybe-like String match whose arms are not constraints names the unsupported evidence field" do
    src = """
    data Choice (A : Type) : Type where
      no-value : Choice A
      has-value : A → Choice A

    def Ok : spec Π (x : Choice String) → Type :=
      λ (x : Choice String) →
        match x motive (λ _ → Type)
          | no-value => String
          | has-value y => String

    data Row : Type where
      mkRow : Π (x : Choice String) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => nullable string }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
  end

  test "an erased hyphenated maybe-like String match whose arms are not constraints names the unsupported evidence field" do
    src = """
    data Choice (A : Type) : Type where
      no-value : Choice A
      has-value : A → Choice A

    def Ok : spec Π (x : Choice String) → Type :=
      λ (x : Choice String) →
        match x motive (λ _ → Type)
          | no-value => String
          | has-value y => String

    data Row : Type where
      mkRow : Π (x : Choice String) → Π (- ok : Ok x) → Row

    repr Row := map open { "x" => nullable string }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
  end

  test "a decimal newtype field keeps its scale inside a match (#593)" do
    wrap = fn k ->
      """
      import "std:le.muro"

      data Wrap : Type where
        wrap : Π (n : Nat) → Wrap

      repr Wrap := decimal 2

      def OkWrap : spec Π (w : Wrap) → Π (k : Nat) → Type :=
        λ (w : Wrap) → λ (k : Nat) →
          match w motive (λ _ → Type)
            | wrap n => Le n k

      data Row : Type where
        mkRow : Π (x : Wrap) → Π (k : Nat) → Π (ok : OkWrap x k) → Row

      repr Row := map open { "x" => Wrap, "k" => #{k} }
      """
    end

    assert {:error, msg} = check_src(wrap.("integer"))
    assert msg =~ "constructor mkRow field ok compares decimal 2 and integer fields"

    assert check_src(wrap.("decimal 2")) == :ok
    mod = elixir!(wrap.("decimal 2"), ReprMatchWrapDecimal)

    assert {:ok, {:mkRow, {:wrap, 120}, 150, :tt}, table} =
             mod.decode_row(%{"x" => 1.2, "k" => 1.5})

    assert mod.encode_row({:mkRow, {:wrap, 120}, 150, :tt}, table) == %{"x" => 1.2, "k" => 1.5}

    assert mod.decode_row(%{"x" => 1.5, "k" => 1.2}) ==
             {:error, {[], {:constraint, :mkRow, 2, "ok"}}}
  end

  test "a timestamp newtype field keeps its unit inside a match (#593)" do
    when_book = fn k ->
      """
      import "std:le.muro"

      data When : Type where
        at : Π (n : Nat) → When

      repr When := timestamp

      def OkWhen : spec Π (w : When) → Π (k : Nat) → Type :=
        λ (w : When) → λ (k : Nat) →
          match w motive (λ _ → Type)
            | at n => Le n k

      data Row : Type where
        mkRow : Π (x : When) → Π (k : Nat) → Π (ok : OkWhen x k) → Row

      repr Row := map open { "x" => When, "k" => #{k} }
      """
    end

    assert {:error, msg} = check_src(when_book.("integer"))
    assert msg =~ "constructor mkRow field ok compares timestamp and integer fields"

    assert check_src(when_book.("timestamp")) == :ok
  end

  test "a nested newtype field keeps the inner scale inside nested matches (#593)" do
    nested = fn k ->
      """
      import "std:le.muro"

      data Inner : Type where
        inner : Π (n : Nat) → Inner

      repr Inner := decimal 2

      data Wrap : Type where
        wrap : Π (n : Inner) → Wrap

      repr Wrap := Inner

      def OkWrap : spec Π (w : Wrap) → Π (k : Nat) → Type :=
        λ (w : Wrap) → λ (k : Nat) →
          match w motive (λ _ → Type)
            | wrap v =>
                match v motive (λ _ → Type)
                  | inner n => Le n k

      data Row : Type where
        mkRow : Π (x : Wrap) → Π (k : Nat) → Π (ok : OkWrap x k) → Row

      repr Row := map open { "x" => Wrap, "k" => #{k} }
      """
    end

    assert {:error, msg} = check_src(nested.("integer"))
    assert msg =~ "constructor mkRow field ok compares decimal 2 and integer fields"
    assert check_src(nested.("decimal 2")) == :ok
  end

  test "an integer newtype compared with a decimal field is still refused (#593)" do
    src = """
    import "std:le.muro"

    data Wrap : Type where
      wrap : Π (n : Nat) → Wrap

    repr Wrap := integer

    def OkWrap : spec Π (w : Wrap) → Π (k : Nat) → Type :=
      λ (w : Wrap) → λ (k : Nat) →
        match w motive (λ _ → Type)
          | wrap n => Le n k

    data Row : Type where
      mkRow : Π (x : Wrap) → Π (k : Nat) → Π (ok : OkWrap x k) → Row

    repr Row := map open { "x" => Wrap, "k" => decimal 2 }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok compares integer and decimal 2 fields"
  end

  test "a Maybe of a decimal newtype keeps the scale inside the matches (#593)" do
    src = """
    import "std:le.muro"
    import "std:maybe.muro"

    data Wrap : Type where
      wrap : Π (n : Nat) → Wrap

    repr Wrap := decimal 2

    def OkWrap : spec Π (x : Maybe Wrap) → Π (k : Nat) → Type :=
      λ (x : Maybe Wrap) → λ (k : Nat) →
        match x motive (λ _ → Type)
          | nothing => Unit
          | just w =>
              match w motive (λ _ → Type)
                | wrap n => Le n k

    data Row : Type where
      mkRow : Π (x : Maybe Wrap) → Π (k : Nat) → Π (ok : OkWrap x k) → Row

    repr Row := map open { "x" => nullable Wrap, "k" => integer }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok compares decimal 2 and integer fields"
  end

  test "a nested Maybe Bool match checks and decodes (#593)" do
    src = """
    import "std:maybe.muro"
    import "std:bool.muro"

    def Ok : spec Π (x : Maybe Bool) → Type :=
      λ (x : Maybe Bool) →
        match x motive (λ _ → Type)
          | nothing => Unit
          | just b =>
              match b motive (λ _ → Type)
                | true => Unit
                | false => Empty

    data Row : Type where
      mkRow : Π (x : Maybe Bool) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => nullable boolean }
    """

    assert check_src(src) == :ok
    mod = elixir!(src, ReprMatchNestedMaybeBool)

    assert {:ok, {:mkRow, :nothing, :tt}, _} = mod.decode_row(%{"x" => nil})
    assert {:ok, {:mkRow, {:just, true}, :tt}, _} = mod.decode_row(%{"x" => true})

    assert mod.decode_row(%{"x" => false}) ==
             {:error, {[], {:constraint, :mkRow, 1, "ok"}}}
  end

  test "a hyphenated maybe-like match decodes at runtime (#593)" do
    src = """
    import "std:le.muro"

    data Choice (A : Type) : Type where
      no-value : Choice A
      has-value : A → Choice A

    def Ok : spec Π (x : Choice Nat) → Type :=
      λ (x : Choice Nat) →
        match x motive (λ _ → Type)
          | no-value => Unit
          | has-value y => Le y 10

    data Row : Type where
      mkRow : Π (x : Choice Nat) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => nullable integer }
    """

    assert check_src(src) == :ok
    mod = elixir!(src, ReprMatchHyphenChoice)

    assert {:ok, {:mkRow, :no_value, :tt}, _} = mod.decode_row(%{"x" => nil})
    assert {:ok, {:mkRow, {:has_value, 5}, :tt}, table} = mod.decode_row(%{"x" => 5})
    assert mod.encode_row({:mkRow, {:has_value, 5}, :tt}, table) == %{"x" => 5}

    assert mod.decode_row(%{"x" => 11}) ==
             {:error, {[], {:constraint, :mkRow, 1, "ok"}}}
  end

  test "a recursive List Nat match evidence field is refused by name (#593)" do
    src = """
    import "std:list.muro"

    def Ok : spec Π (x : List Nat) → Type :=
      λ (x : List Nat) →
        match x motive (λ _ → Type)
          | nil => Unit
          | cons h t => Unit

    data Row : Type where
      mkRow : Π (x : List Nat) → Π (ok : Ok x) → Row

    repr Row := map open { "x" => list integer }
    """

    assert {:error, msg} = check_src(src)
    assert msg =~ "constructor mkRow field ok: a match evidence field is not supported"
  end

  @node System.find_executable("node") ||
          if(File.regular?("/opt/homebrew/bin/node"), do: "/opt/homebrew/bin/node")
  @python System.find_executable("python3") ||
            if(File.regular?("/opt/homebrew/bin/python3"), do: "/opt/homebrew/bin/python3")
  @go System.find_executable("go") ||
        if(File.regular?("/opt/homebrew/bin/go"), do: "/opt/homebrew/bin/go")

  defp executable(name) do
    homebrew = "/opt/homebrew/bin/" <> name
    System.find_executable(name) || if(File.regular?(homebrew), do: homebrew)
  end

  @tag skip: if(@node, do: false, else: "node is not available")
  test "JavaScript runtime parity for constructor match evidence" do
    dir = tmp("js_match")
    path = Path.join(dir, "rows.muro")
    File.write!(path, rows_book())
    assert {:ok, [_mjs, _dts, _dmts]} = Muro.emit_js(path)

    script = Path.join(dir, "_drv.mjs")

    File.write!(script, """
    import * as m from "./rows.mjs";
    function show(v) { return JSON.stringify(v, (_, x) => typeof x === "bigint" ? x.toString() + "n" : x); }
    function check(cond, msg) { if (!cond) throw new Error(msg); }
    function constraint(got, ctor, name) {
      check(got.error && got.error.reason.k === "constraint" && got.error.reason.ctor === ctor && got.error.reason.field === 1 && got.error.reason.name === name, show(got));
    }

    constraint(m.decode_nat_row({ x: null }), "mkNat", "ok");
    const nat = m.decode_nat_row({ x: 3 });
    check(nat.ok.value.tag === "mkNat" && nat.ok.value.fields[0].tag === "just" && nat.ok.value.fields[0].fields[0] === 3n && nat.ok.value.fields[1] === null, show(nat));
    check(m.encode_nat_row(nat.ok.value, nat.ok.table).ok.x === 3, "encode nat");

    constraint(m.decode_sign_row({ x: -1.5 }), "mkSign", "ok");
    const sign = m.decode_sign_row({ x: 1.5 });
    check(sign.ok.value.fields[0].tag === "from_zero" && sign.ok.value.fields[0].fields[0] === 1500000n && sign.ok.value.fields[1] === null, show(sign));
    check(m.encode_sign_row(sign.ok.value, sign.ok.table).ok.x === 1.5, "encode sign");
    const zero = m.decode_sign_row({ x: 0 });
    check(zero.ok.value.fields[0].tag === "from_zero" && zero.ok.value.fields[0].fields[0] === 0n, show(zero));
    const neg0 = m.decode_sign_row({ x: -0.0000004 });
    check(neg0.ok.value.fields[0].tag === "from_zero" && neg0.ok.value.fields[0].fields[0] === 0n, show(neg0));
    check(m.encode_sign_row(neg0.ok.value, neg0.ok.table).ok.x === 0, "encode rounded zero");

    const smNil = m.decode_sign_maybe_row({ x: null });
    check(smNil.ok.value.fields[0].tag === "nothing" && smNil.ok.value.fields[1] === null, show(smNil));
    const sm = m.decode_sign_maybe_row({ x: 1.5 });
    check(sm.ok.value.fields[0].tag === "just" && sm.ok.value.fields[0].fields[0].tag === "from_zero" && sm.ok.value.fields[0].fields[0].fields[0] === 1500000n, show(sm));
    check(m.encode_sign_maybe_row(sm.ok.value, sm.ok.table).ok.x === 1.5, "encode maybe sign");
    constraint(m.decode_sign_maybe_row({ x: -1.5 }), "mkSignMaybe", "ok");

    const yes = m.decode_bool_row({ x: true });
    check(yes.ok.value.fields[0].tag === "true" && yes.ok.value.fields[1] === null, show(yes));
    check(m.encode_bool_row(yes.ok.value, yes.ok.table).ok.x === true, "encode bool");
    constraint(m.decode_bool_row({ x: false }), "mkBool", "ok");
    constraint(m.decode_bool_maybe_row({ x: null }), "mkBoolMaybe", "ok");
    const jb = m.decode_bool_maybe_row({ x: false });
    check(jb.ok.value.fields[0].tag === "just" && jb.ok.value.fields[0].fields[0].tag === "false", show(jb));
    check(m.encode_bool_maybe_row(jb.ok.value, jb.ok.table).ok.x === false, "encode maybe bool");

    const red = m.decode_color_row({ x: "RED" });
    check(red.ok.value.fields[0].tag === "red" && red.ok.value.fields[1] === null, show(red));
    check(m.encode_color_row(red.ok.value, red.ok.table).ok.x === "RED", "encode color");
    constraint(m.decode_color_row({ x: "BLUE" }), "mkColor", "ok");
    constraint(m.decode_color_maybe_row({ x: null }), "mkColorMaybe", "ok");
    const blue = m.decode_color_maybe_row({ x: "BLUE" });
    check(blue.ok.value.fields[0].tag === "just" && blue.ok.value.fields[0].fields[0].tag === "blue", show(blue));
    check(m.encode_color_maybe_row(blue.ok.value, blue.ok.table).ok.x === "BLUE", "encode maybe color");

    const bound = m.decode_bound_row({ x: 1.0 });
    check(bound.ok.value.fields[0].tag === "from_zero" && bound.ok.value.fields[0].fields[0] === 1000000n, show(bound));
    constraint(m.decode_bound_row({ x: 1.5 }), "mkBound", "ok");
    const bound0 = m.decode_bound_row({ x: -0.0000004 });
    check(bound0.ok.value.fields[0].tag === "from_zero" && bound0.ok.value.fields[0].fields[0] === 0n, show(bound0));

    const wrap = m.decode_wrap_row({ x: 5 });
    check(wrap.ok.value.fields[0].tag === "wrap" && wrap.ok.value.fields[0].fields[0] === 5n && wrap.ok.value.fields[1] === null, show(wrap));
    check(m.encode_wrap_row(wrap.ok.value, wrap.ok.table).ok.x === 5, "encode wrap");
    constraint(m.decode_wrap_row({ x: 11 }), "mkWrap", "ok");

    const erased = m.decode_erased_row({ x: true });
    check(erased.ok.value.fields.length === 1 && erased.ok.value.fields[0].tag === "true", show(erased));
    check(m.encode_erased_row(erased.ok.value, erased.ok.table).ok.x === true, "encode erased");
    constraint(m.decode_erased_row({ x: false }), "mkErased", "ok");
    """)

    {out, status} = System.cmd(executable("node"), [script], cd: dir, stderr_to_stdout: true)
    assert status == 0, out
  end

  @tag skip: if(@python, do: false, else: "python3 is not available")
  test "Python runtime parity for constructor match evidence" do
    dir = tmp("py_match")
    path = Path.join(dir, "rows.muro")
    File.write!(path, rows_book())
    assert {:ok, [_py, _pyi]} = Muro.emit_python(path)

    script = Path.join(dir, "_drv.py")

    File.write!(script, """
    import rows as m

    def constraint(got, ctor, name):
        assert got["error"]["reason"] == {"k": "constraint", "ctor": ctor, "field": 1, "name": name}

    constraint(m.decode_nat_row({"x": None}), "mkNat", "ok")
    nat = m.decode_nat_row({"x": 3})
    assert nat["ok"]["value"] == ("mkNat", ("just", 3), None)
    assert m.encode_nat_row(nat["ok"]["value"], nat["ok"]["table"]) == {"ok": {"x": 3}}

    constraint(m.decode_sign_row({"x": -1.5}), "mkSign", "ok")
    sign = m.decode_sign_row({"x": 1.5})
    assert sign["ok"]["value"] == ("mkSign", ("from_zero", 1500000), None)
    assert m.encode_sign_row(sign["ok"]["value"], sign["ok"]["table"]) == {"ok": {"x": 1.5}}
    assert m.decode_sign_row({"x": 0})["ok"]["value"] == ("mkSign", ("from_zero", 0), None)
    neg0 = m.decode_sign_row({"x": -0.0000004})
    assert neg0["ok"]["value"] == ("mkSign", ("from_zero", 0), None)
    assert m.encode_sign_row(neg0["ok"]["value"], neg0["ok"]["table"]) == {"ok": {"x": 0}}

    assert m.decode_sign_maybe_row({"x": None})["ok"]["value"] == ("mkSignMaybe", "nothing", None)
    sm = m.decode_sign_maybe_row({"x": 1.5})
    assert sm["ok"]["value"] == ("mkSignMaybe", ("just", ("from_zero", 1500000)), None)
    assert m.encode_sign_maybe_row(sm["ok"]["value"], sm["ok"]["table"]) == {"ok": {"x": 1.5}}
    constraint(m.decode_sign_maybe_row({"x": -1.5}), "mkSignMaybe", "ok")

    yes = m.decode_bool_row({"x": True})
    assert yes["ok"]["value"] == ("mkBool", "true", None)
    assert m.encode_bool_row(yes["ok"]["value"], yes["ok"]["table"]) == {"ok": {"x": True}}
    constraint(m.decode_bool_row({"x": False}), "mkBool", "ok")
    constraint(m.decode_bool_maybe_row({"x": None}), "mkBoolMaybe", "ok")
    jb = m.decode_bool_maybe_row({"x": False})
    assert jb["ok"]["value"] == ("mkBoolMaybe", ("just", "false"), None)
    assert m.encode_bool_maybe_row(jb["ok"]["value"], jb["ok"]["table"]) == {"ok": {"x": False}}

    red = m.decode_color_row({"x": "RED"})
    assert red["ok"]["value"] == ("mkColor", "red", None)
    assert m.encode_color_row(red["ok"]["value"], red["ok"]["table"]) == {"ok": {"x": "RED"}}
    constraint(m.decode_color_row({"x": "BLUE"}), "mkColor", "ok")
    constraint(m.decode_color_maybe_row({"x": None}), "mkColorMaybe", "ok")
    blue = m.decode_color_maybe_row({"x": "BLUE"})
    assert blue["ok"]["value"] == ("mkColorMaybe", ("just", "blue"), None)
    assert m.encode_color_maybe_row(blue["ok"]["value"], blue["ok"]["table"]) == {"ok": {"x": "BLUE"}}

    bound = m.decode_bound_row({"x": 1.0})
    assert bound["ok"]["value"] == ("mkBound", ("from_zero", 1000000), None)
    constraint(m.decode_bound_row({"x": 1.5}), "mkBound", "ok")
    assert m.decode_bound_row({"x": -0.0000004})["ok"]["value"] == ("mkBound", ("from_zero", 0), None)

    wrap = m.decode_wrap_row({"x": 5})
    assert wrap["ok"]["value"] == ("mkWrap", ("wrap", 5), None)
    assert m.encode_wrap_row(wrap["ok"]["value"], wrap["ok"]["table"]) == {"ok": {"x": 5}}
    constraint(m.decode_wrap_row({"x": 11}), "mkWrap", "ok")

    erased = m.decode_erased_row({"x": True})
    assert erased["ok"]["value"] == ("mkErased", "true")
    assert m.encode_erased_row(erased["ok"]["value"], erased["ok"]["table"]) == {"ok": {"x": True}}
    constraint(m.decode_erased_row({"x": False}), "mkErased", "ok")
    """)

    {out, status} = System.cmd(executable("python3"), [script], cd: dir, stderr_to_stdout: true)
    assert status == 0, out
  end

  @tag skip: if(@go, do: false, else: "go is not available")
  test "Go runtime parity for constructor match evidence" do
    dir = tmp("go_match")
    path = Path.join(dir, "rows.muro")
    File.write!(path, rows_book())
    assert {:ok, [_go]} = Muro.emit_go(path)
    File.write!(Path.join(dir, "go.mod"), "module rows\n\ngo 1.21\n")

    File.write!(Path.join(dir, "rows_test.go"), """
    package rows

    import (
    \t"errors"
    \t"math/big"
    \t"testing"
    )

    func assertConstraint(t *testing.T, err error, ctor string, name string) {
    \tt.Helper()
    \tvar re *ReprError
    \tif !errors.As(err, &re) {
    \t\tt.Fatalf("expected ReprError, got %v", err)
    \t}
    \tif re.Reason != "constraint" || len(re.Args) != 3 || re.Args[0] != ReprAtom(ctor) || re.Args[1] != 1 || re.Args[2] != name {
    \t\tt.Fatalf("unexpected ReprError: %+v", re)
    \t}
    }

    func natIs(t *testing.T, got *big.Int, want int64) {
    \tt.Helper()
    \tif got == nil || got.Cmp(big.NewInt(want)) != 0 {
    \t\tt.Fatalf("nat %v, want %d", got, want)
    \t}
    }

    func sameNum(got any, want float64) bool {
    \tswitch x := got.(type) {
    \tcase int:
    \t\treturn float64(x) == want
    \tcase int64:
    \t\treturn float64(x) == want
    \tcase float64:
    \t\treturn x == want
    \tdefault:
    \t\treturn false
    \t}
    }

    func TestMatch(t *testing.T) {
    \t_, _, err := DecodeNatRow(map[string]any{"x": nil}, nil)
    \tassertConstraint(t, err, "mkNat", "ok")
    \tnat, tn, err := DecodeNatRow(map[string]any{"x": 3}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \trow := nat.(NatRowMkNat)
    \tjust := row.X.(MaybeJust[*big.Int])
    \tnatIs(t, just.F0, 3)
    \tif wire, err := EncodeNatRow(nat, tn); err != nil || !sameNum(wire.(map[string]any)["x"], 3) {
    \t\tt.Fatalf("encode nat: %v %v", wire, err)
    \t}

    \t_, _, err = DecodeSignRow(map[string]any{"x": -1.5}, nil)
    \tassertConstraint(t, err, "mkSign", "ok")
    \tsign, ts, err := DecodeSignRow(map[string]any{"x": 1.5}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tsf := sign.(SignRowMkSign).X.(SignFromZero)
    \tnatIs(t, sf.M, 1500000)
    \tif wire, err := EncodeSignRow(sign, ts); err != nil || !sameNum(wire.(map[string]any)["x"], 1.5) {
    \t\tt.Fatalf("encode sign: %v %v", wire, err)
    \t}
    \tzero, _, err := DecodeSignRow(map[string]any{"x": 0}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tnatIs(t, zero.(SignRowMkSign).X.(SignFromZero).M, 0)
    \tneg0, tneg, err := DecodeSignRow(map[string]any{"x": -0.0000004}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tnatIs(t, neg0.(SignRowMkSign).X.(SignFromZero).M, 0)
    \tif wire, err := EncodeSignRow(neg0, tneg); err != nil || !sameNum(wire.(map[string]any)["x"], 0) {
    \t\tt.Fatalf("encode rounded zero: %v %v", wire, err)
    \t}

    \tsmNil, _, err := DecodeSignMaybeRow(map[string]any{"x": nil}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tif _, ok := smNil.(SignMaybeRowMkSignMaybe).X.(MaybeNothing[Sign]); !ok {
    \t\tt.Fatalf("expected nothing, got %#v", smNil)
    \t}
    \tsm, tsm, err := DecodeSignMaybeRow(map[string]any{"x": 1.5}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tinner := sm.(SignMaybeRowMkSignMaybe).X.(MaybeJust[Sign]).F0.(SignFromZero)
    \tnatIs(t, inner.M, 1500000)
    \tif wire, err := EncodeSignMaybeRow(sm, tsm); err != nil || !sameNum(wire.(map[string]any)["x"], 1.5) {
    \t\tt.Fatalf("encode maybe sign: %v %v", wire, err)
    \t}
    \t_, _, err = DecodeSignMaybeRow(map[string]any{"x": -1.5}, nil)
    \tassertConstraint(t, err, "mkSignMaybe", "ok")

    \tyes, ty, err := DecodeBoolRow(map[string]any{"x": true}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tif _, ok := yes.(BoolRowMkBool).X.(BoolTrue); !ok {
    \t\tt.Fatalf("expected true, got %#v", yes)
    \t}
    \tif wire, err := EncodeBoolRow(yes, ty); err != nil || wire.(map[string]any)["x"] != true {
    \t\tt.Fatalf("encode bool: %v %v", wire, err)
    \t}
    \t_, _, err = DecodeBoolRow(map[string]any{"x": false}, nil)
    \tassertConstraint(t, err, "mkBool", "ok")
    \t_, _, err = DecodeBoolMaybeRow(map[string]any{"x": nil}, nil)
    \tassertConstraint(t, err, "mkBoolMaybe", "ok")
    \tjb, tjb, err := DecodeBoolMaybeRow(map[string]any{"x": false}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tif _, ok := jb.(BoolMaybeRowMkBoolMaybe).X.(MaybeJust[Bool]).F0.(BoolFalse); !ok {
    \t\tt.Fatalf("expected just false, got %#v", jb)
    \t}
    \tif wire, err := EncodeBoolMaybeRow(jb, tjb); err != nil || wire.(map[string]any)["x"] != false {
    \t\tt.Fatalf("encode maybe bool: %v %v", wire, err)
    \t}

    \tred, tred, err := DecodeColorRow(map[string]any{"x": "RED"}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tif _, ok := red.(ColorRowMkColor).X.(ColorRed); !ok {
    \t\tt.Fatalf("expected red, got %#v", red)
    \t}
    \tif wire, err := EncodeColorRow(red, tred); err != nil || wire.(map[string]any)["x"] != "RED" {
    \t\tt.Fatalf("encode color: %v %v", wire, err)
    \t}
    \t_, _, err = DecodeColorRow(map[string]any{"x": "BLUE"}, nil)
    \tassertConstraint(t, err, "mkColor", "ok")
    \t_, _, err = DecodeColorMaybeRow(map[string]any{"x": nil}, nil)
    \tassertConstraint(t, err, "mkColorMaybe", "ok")
    \tblue, tblue, err := DecodeColorMaybeRow(map[string]any{"x": "BLUE"}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tif _, ok := blue.(ColorMaybeRowMkColorMaybe).X.(MaybeJust[Color]).F0.(ColorBlue); !ok {
    \t\tt.Fatalf("expected just blue, got %#v", blue)
    \t}
    \tif wire, err := EncodeColorMaybeRow(blue, tblue); err != nil || wire.(map[string]any)["x"] != "BLUE" {
    \t\tt.Fatalf("encode maybe color: %v %v", wire, err)
    \t}

    \tbound, _, err := DecodeBoundRow(map[string]any{"x": 1.0}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tnatIs(t, bound.(BoundRowMkBound).X.(SignFromZero).M, 1000000)
    \t_, _, err = DecodeBoundRow(map[string]any{"x": 1.5}, nil)
    \tassertConstraint(t, err, "mkBound", "ok")
    \tbound0, _, err := DecodeBoundRow(map[string]any{"x": -0.0000004}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tnatIs(t, bound0.(BoundRowMkBound).X.(SignFromZero).M, 0)

    \twrap, tw, err := DecodeWrapRow(map[string]any{"x": 5}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tnatIs(t, wrap.(WrapRowMkWrap).X.(WrapWrap).N, 5)
    \tif wire, err := EncodeWrapRow(wrap, tw); err != nil || !sameNum(wire.(map[string]any)["x"], 5) {
    \t\tt.Fatalf("encode wrap: %v %v", wire, err)
    \t}
    \t_, _, err = DecodeWrapRow(map[string]any{"x": 11}, nil)
    \tassertConstraint(t, err, "mkWrap", "ok")

    \terased, te, err := DecodeErasedRow(map[string]any{"x": true}, nil)
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tif _, ok := erased.(ErasedRowMkErased).X.(BoolTrue); !ok {
    \t\tt.Fatalf("expected erased true, got %#v", erased)
    \t}
    \tif wire, err := EncodeErasedRow(erased, te); err != nil || wire.(map[string]any)["x"] != true {
    \t\tt.Fatalf("encode erased: %v %v", wire, err)
    \t}
    \t_, _, err = DecodeErasedRow(map[string]any{"x": false}, nil)
    \tassertConstraint(t, err, "mkErased", "ok")
    }
    """)

    {out, status} =
      System.cmd(executable("go"), ["test", "./..."], cd: dir, stderr_to_stdout: true)

    assert status == 0, out
  end

  defp rows_book do
    """
    import "std:maybe.muro"
    import "std:bool.muro"
    import "std:le.muro"

    data Sign : Type where
      below-zero : Π (m : Nat) → Sign
      from-zero : Π (m : Nat) → Sign

    data Color : Type where
      red : Color
      blue : Color

    repr Color := red => "RED" | blue => "BLUE"

    data Wrap : Type where
      wrap : Π (n : Nat) → Wrap

    repr Wrap := integer

    def OkNat : spec Π (x : Maybe Nat) → Type :=
      λ (x : Maybe Nat) →
        match x motive (λ _ → Type)
          | nothing => Empty
          | just y => Unit

    data NatRow : Type where
      mkNat : Π (x : Maybe Nat) → Π (ok : OkNat x) → NatRow

    repr NatRow := map open { "x" => nullable integer }

    def OkSign : spec Π (x : Sign) → Type :=
      λ (x : Sign) →
        match x motive (λ _ → Type)
          | below-zero m => Empty
          | from-zero m => Unit

    data SignRow : Type where
      mkSign : Π (x : Sign) → Π (ok : OkSign x) → SignRow

    repr SignRow := map open { "x" => signed decimal 6 rounded wide }

    def OkSignM : spec Π (x : Maybe Sign) → Type :=
      λ (x : Maybe Sign) →
        match x motive (λ _ → Type)
          | nothing => Unit
          | just y =>
              match y motive (λ _ → Type)
                | below-zero m => Empty
                | from-zero m => Unit

    data SignMaybeRow : Type where
      mkSignMaybe : Π (x : Maybe Sign) → Π (ok : OkSignM x) → SignMaybeRow

    repr SignMaybeRow := map open { "x" => nullable (signed decimal 6 rounded wide) }

    def OkBool : spec Π (x : Bool) → Type :=
      λ (x : Bool) →
        match x motive (λ _ → Type)
          | true => Unit
          | false => Empty

    data BoolRow : Type where
      mkBool : Π (x : Bool) → Π (ok : OkBool x) → BoolRow

    repr BoolRow := map open { "x" => boolean }

    def OkBoolM : spec Π (x : Maybe Bool) → Type :=
      λ (x : Maybe Bool) →
        match x motive (λ _ → Type)
          | nothing => Empty
          | just y => Unit

    data BoolMaybeRow : Type where
      mkBoolMaybe : Π (x : Maybe Bool) → Π (ok : OkBoolM x) → BoolMaybeRow

    repr BoolMaybeRow := map open { "x" => nullable boolean }

    def OkColor : spec Π (x : Color) → Type :=
      λ (x : Color) →
        match x motive (λ _ → Type)
          | red => Unit
          | blue => Empty

    data ColorRow : Type where
      mkColor : Π (x : Color) → Π (ok : OkColor x) → ColorRow

    repr ColorRow := map open { "x" => Color }

    def OkColorM : spec Π (x : Maybe Color) → Type :=
      λ (x : Maybe Color) →
        match x motive (λ _ → Type)
          | nothing => Empty
          | just y => Unit

    data ColorMaybeRow : Type where
      mkColorMaybe : Π (x : Maybe Color) → Π (ok : OkColorM x) → ColorMaybeRow

    repr ColorMaybeRow := map open { "x" => nullable Color }

    def OkBound : spec Π (x : Sign) → Type :=
      λ (x : Sign) →
        match x motive (λ _ → Type)
          | below-zero m => Empty
          | from-zero m => Le m 1000000

    data BoundRow : Type where
      mkBound : Π (x : Sign) → Π (ok : OkBound x) → BoundRow

    repr BoundRow := map open { "x" => signed decimal 6 rounded wide }

    def OkWrap : spec Π (w : Wrap) → Type :=
      λ (w : Wrap) →
        match w motive (λ _ → Type)
          | wrap n => Le n 10

    data WrapRow : Type where
      mkWrap : Π (x : Wrap) → Π (ok : OkWrap x) → WrapRow

    repr WrapRow := map open { "x" => Wrap }

    data ErasedRow : Type where
      mkErased : Π (x : Bool) → Π (- ok : OkBool x) → ErasedRow

    repr ErasedRow := map open { "x" => boolean }
    """
  end

  @tag timeout: 60_000
  test "a self-referential named type with a constraint checks without hanging (#593)" do
    node = fn m ->
      """
      import "std:le.muro"

      data Node : Type where
        node : Π (n : Nat) → Π (next : Node) → Π (m : Nat) → Π (ok : Le n m) → Node

      repr Node := map open { "n" => decimal 2, "next" => Node, "m" => #{m} }
      """
    end

    assert {:error, msg} = check_src(node.("integer"))
    assert msg =~ "constructor node field ok compares decimal 2 and integer fields"
    assert check_src(node.("decimal 2")) == :ok
  end

  @tag timeout: 60_000
  test "mutually recursive named types with constraints check without hanging (#593)" do
    src = """
    import "std:le.muro"

    data A : Type where
      mkA : Π (k : Nat) → Π (b : B) → Π (ok : Le k k) → A

    data B : Type where
      mkB : Π (a : A) → Π (k : Nat) → Π (ok : Le k k) → B

    repr A := map open { "k" => decimal 2, "b" => B }
    repr B := map open { "a" => A, "k" => decimal 2 }
    """

    assert check_src(src) == :ok
  end

  test "a tuple named type keeps each payload scale inside a match (#593)" do
    pair = fn shape, k, body ->
      """
      import "std:le.muro"

      data Pair : Type where
        pair : Π (a : Nat) → Π (b : Nat) → Pair

      repr Pair := tuple { #{shape} }

      def OkPair : spec Π (p : Pair) → Π (k : Nat) → Type :=
        λ (p : Pair) → λ (k : Nat) →
          match p motive (λ _ → Type)
            | pair n m => #{body}

      data Row : Type where
        mkRow : Π (x : Pair) → Π (k : Nat) → Π (ok : OkPair x k) → Row

      repr Row := map open { "x" => Pair, "k" => #{k} }
      """
    end

    assert {:error, msg} = check_src(pair.("decimal 2, decimal 2", "integer", "Le n k"))
    assert msg =~ "constructor mkRow field ok compares decimal 2 and integer fields"

    assert {:error, msg} = check_src(pair.("decimal 2, decimal 2", "integer", "Le m k"))
    assert msg =~ "constructor mkRow field ok compares decimal 2 and integer fields"

    assert check_src(pair.("decimal 2, decimal 2", "decimal 2", "Le n k")) == :ok
    mod = elixir!(pair.("decimal 2, decimal 2", "decimal 2", "Le n k"), ReprMatchPairDecimal)

    assert {:ok, {:mkRow, {:pair, 125, 100}, 150, :tt}, table} =
             mod.decode_row(%{"x" => {1.25, 1.0}, "k" => 1.5})

    assert mod.encode_row({:mkRow, {:pair, 125, 100}, 150, :tt}, table) ==
             %{"x" => {1.25, 1.0}, "k" => 1.5}

    assert mod.decode_row(%{"x" => {1.75, 1.0}, "k" => 1.5}) ==
             {:error, {[], {:constraint, :mkRow, 2, "ok"}}}

    # Mixed scales: each binder keeps the scale of its own component.
    assert check_src(pair.("decimal 2, integer", "integer", "Le m k")) == :ok

    assert {:error, msg} = check_src(pair.("decimal 2, integer", "decimal 2", "Le m k"))
    assert msg =~ "constructor mkRow field ok compares integer and decimal 2 fields"

    assert check_src(pair.("decimal 2, integer", "decimal 2", "Le n k")) == :ok

    assert {:error, msg} = check_src(pair.("decimal 2, integer", "integer", "Le n k"))
    assert msg =~ "constructor mkRow field ok compares decimal 2 and integer fields"

    mixed = elixir!(pair.("decimal 2, integer", "integer", "Le m k"), ReprMatchPairMixed)

    assert {:ok, {:mkRow, {:pair, 125, 3}, 4, :tt}, mt} =
             mixed.decode_row(%{"x" => {1.25, 3}, "k" => 4})

    assert mixed.encode_row({:mkRow, {:pair, 125, 3}, 4, :tt}, mt) ==
             %{"x" => {1.25, 3}, "k" => 4}

    assert mixed.decode_row(%{"x" => {1.25, 5}, "k" => 4}) ==
             {:error, {[], {:constraint, :mkRow, 2, "ok"}}}
  end

  test "a Maybe of a tuple named type keeps the payload scales in nested matches (#593)" do
    mp = fn k ->
      """
      import "std:le.muro"
      import "std:maybe.muro"

      data Pair : Type where
        pair : Π (a : Nat) → Π (b : Nat) → Pair

      repr Pair := tuple { decimal 2, integer }

      def OkMP : spec Π (x : Maybe Pair) → Π (k : Nat) → Type :=
        λ (x : Maybe Pair) → λ (k : Nat) →
          match x motive (λ _ → Type)
            | nothing => Unit
            | just p =>
                match p motive (λ _ → Type)
                  | pair n m => Le n k

      data Row : Type where
        mkRow : Π (x : Maybe Pair) → Π (k : Nat) → Π (ok : OkMP x k) → Row

      repr Row := map open { "x" => nullable Pair, "k" => #{k} }
      """
    end

    assert {:error, msg} = check_src(mp.("integer"))
    assert msg =~ "constructor mkRow field ok compares decimal 2 and integer fields"
    assert check_src(mp.("decimal 2")) == :ok
  end

  test "a single-field map named type keeps its payload scale inside a match (#593)" do
    box = fn k ->
      """
      import "std:le.muro"

      data Box : Type where
        box : Π (n : Nat) → Box

      repr Box := map { "n" => decimal 2 }

      def OkBox : spec Π (x : Box) → Π (k : Nat) → Type :=
        λ (x : Box) → λ (k : Nat) →
          match x motive (λ _ → Type)
            | box n => Le n k

      data Row : Type where
        mkRow : Π (x : Box) → Π (k : Nat) → Π (ok : OkBox x k) → Row

      repr Row := map open { "x" => Box, "k" => #{k} }
      """
    end

    assert {:error, msg} = check_src(box.("integer"))
    assert msg =~ "constructor mkRow field ok compares decimal 2 and integer fields"
    assert check_src(box.("decimal 2")) == :ok

    mod = elixir!(box.("decimal 2"), ReprMatchBoxDecimal)

    assert {:ok, {:mkRow, {:box, 125}, 150, :tt}, table} =
             mod.decode_row(%{"x" => %{"n" => 1.25}, "k" => 1.5})

    assert mod.encode_row({:mkRow, {:box, 125}, 150, :tt}, table) ==
             %{"x" => %{"n" => 1.25}, "k" => 1.5}

    assert mod.decode_row(%{"x" => %{"n" => 1.75}, "k" => 1.5}) ==
             {:error, {[], {:constraint, :mkRow, 2, "ok"}}}
  end

  test "a tagged choice named type keeps each arm payload scale inside a match (#593)" do
    shape = fn k ->
      """
      import "std:le.muro"

      data Shape : Type where
        circ : Π (r : Nat) → Shape
        square : Π (s : Nat) → Shape

      repr Shape := circ => tuple { "circ", decimal 2 } | square => tuple { "square", decimal 2 }

      def OkShape : spec Π (x : Shape) → Π (k : Nat) → Type :=
        λ (x : Shape) → λ (k : Nat) →
          match x motive (λ _ → Type)
            | circ r => Le r k
            | square s => Le s k

      data Row : Type where
        mkRow : Π (x : Shape) → Π (k : Nat) → Π (ok : OkShape x k) → Row

      repr Row := map open { "x" => Shape, "k" => #{k} }
      """
    end

    assert {:error, msg} = check_src(shape.("integer"))
    assert msg =~ "constructor mkRow field ok compares decimal 2 and integer fields"
    assert check_src(shape.("decimal 2")) == :ok

    mod = elixir!(shape.("decimal 2"), ReprMatchShapeDecimal)

    assert {:ok, {:mkRow, {:circ, 125}, 150, :tt}, table} =
             mod.decode_row(%{"x" => {"circ", 1.25}, "k" => 1.5})

    assert mod.encode_row({:mkRow, {:circ, 125}, 150, :tt}, table) ==
             %{"x" => {"circ", 1.25}, "k" => 1.5}

    assert mod.decode_row(%{"x" => {"square", 2.5}, "k" => 1.5}) ==
             {:error, {[], {:constraint, :mkRow, 2, "ok"}}}
  end

  test "a signed alias newtype keeps its scale inside nested matches (#593)" do
    sgn = fn k ->
      """
      import "std:le.muro"

      data Sign : Type where
        below-zero : Π (m : Nat) → Sign
        from-zero : Π (m : Nat) → Sign

      repr Sign := signed decimal 2

      data Wrap : Type where
        wrap : Π (s : Sign) → Wrap

      repr Wrap := Sign

      def OkWrap : spec Π (w : Wrap) → Π (k : Nat) → Type :=
        λ (w : Wrap) → λ (k : Nat) →
          match w motive (λ _ → Type)
            | wrap s =>
                match s motive (λ _ → Type)
                  | below-zero m => Le m k
                  | from-zero m => Le m k

      data Row : Type where
        mkRow : Π (x : Wrap) → Π (k : Nat) → Π (ok : OkWrap x k) → Row

      repr Row := map open { "x" => Wrap, "k" => #{k} }
      """
    end

    assert {:error, msg} = check_src(sgn.("integer"))
    assert msg =~ "constructor mkRow field ok compares decimal 2 and integer fields"
    assert check_src(sgn.("decimal 2")) == :ok
  end

  defp check_src(src) do
    dir = tmp("chk")
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    Muro.check_file(path)
  end

  defp elixir!(src, mod) do
    dir = tmp(Atom.to_string(mod))
    path = Path.join(dir, "book.muro")
    File.write!(path, src <> "\ndef zero : run Nat := 0\n")
    assert {:ok, source} = Muro.emit_file(path, mod)

    on_exit(fn ->
      :code.delete(mod)
      :code.purge(mod)
    end)

    [{^mod, _}] = Code.compile_string(source)
    mod
  end

  defp tmp(tag) do
    dir = Path.join(System.tmp_dir!(), "muro_rm_#{tag}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
