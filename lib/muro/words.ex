defmodule Muro.Words do
  @moduledoc """
  Words and operators the parser accepts.

  `Muro.Parser` decides where a word is a keyword. `Muro.Lexer` classifies
  the same words in every position. Both read these lists, so a highlighter
  cannot drift from the grammar.
  """

  @decl ~w(def data session conform prefix meet place scheme move endpoint read talk choreography seat link relay import param axiom where)
  # A book entry on its own. `place`, `relay`, and `quotient` are
  # declaration words too; the parser tells those from a term or type by
  # what follows the word.
  @book ~w(def data param import session conform prefix axiom where)
  @pay_stop ~w(end send recv choose branch rec case on done stop put get pick0 pick1 cover where)
  @reserved ~w(end send recv choose branch rec case done stop put get pick0 pick1 cover match on Nat Bit Unit Vec dual seen)
  @proc ~w(done stop put get pick0 pick1 cover rec match end send recv choose branch on)
  @proc_start ~w(done stop put get pick0 pick1 cover rec match)
  @proto_head ~w(end send recv choose branch rec)

  # `with` is a name in `seen role with role`. It does not end a payload.
  @talk_stop ~w(over say offer)
  @talk @talk_stop ++ ~w(with)
  @choreo ~w(roles chooses shared)
  @place ~w(ambient node any fixed stay cross at buffer)
  # Keywords only as the two-word mark on a party of a meet, and `fail`
  # only as the arm after a receive. Classified here so the highlighter
  # and the parser share the spelling, the way `buffer` is.
  @may_fail ~w(may fail)
  @temporal ~w(forall always eventually leads_to implies or and not true false inbox is empty full stopped dead has first second third st nd rd th)
  # Keywords of `family name :`, of the hold rules, and of the atoms
  # `opened`, `held`, `resolved`, `earlier_resolved`, `some_resolved`,
  # and `member`. The parser reserves them only in those forms. `until`
  # is a keyword only in `held until <kind> resolved`. `once`, `for`,
  # and `every` are keywords only in `<name> once, held until <kind>
  # resolved for every key`. `reverted` is a keyword only in the rule
  # trailer `, never reverted`. `doc` is a keyword in `doc "` after a
  # constructor type and after `once` on that step, and in the book
  # clause `doc name "…"`. `def doc` is a definition, and so is a
  # constructor named `doc`. `doc` is not a declaration word: `send doc end`
  # still sends the name `doc`.
  @family ~w(per key of never held while earlier unresolved any until earlier_resolved opened resolved some_resolved once for every member reverted doc)
  # `decimal`, `signed`, `wide`, `to`, and `rounded` are keywords only in a
  # number shape. `def decimal`, `def signed`, `def wide`, `def to`, and
  # `def rounded` are names.
  @repr ~w(else boolean integer nil interned string list optional nullable tuple map_of map open timestamp minutes decimal signed wide to rounded)
  # Keywords only inside `prefix name :`. `start` is the position and
  # `pick` selects an arm. Classified here so the highlighter and the
  # parser share the spelling. The parser reserves them only in that form.
  @prefix_move ~w(start pick)

  @types ~w(Atom String Bytes Slice Buf Type Nat I64 U8 U32 U64 WBool Opt F32 Tensor Unit Empty Stream Always Trunc Quot Bit Vec run spec evidence internal)
  @nu ["ν", "nu"]
  # Keywords of `contract name :`, of `relies` after a temporal formula,
  # and of the family marks `may redeliver` and `may revert`. The parser
  # reserves them only in those forms. `init` stays an identifier: it is a
  # common constructor. `in` is already a term word (`let in`). `order` is
  # a keyword only in `in order`.
  @contract ~w(idempotent redeliver revert relies skip dense dedupe order)

  @extra_decl ["temporal", "repr", "family", "contract", "quotient"]

  # `f32` introduces a literal when a decimal follows. The parser still
  # accepts a bare `f32` as a name. The other words are the operators.
  @f32_ops ~w(f32 fneg frsqrt fadd fsub fmul fdiv fmin fmax flt fle)
  @term ~w(match matchEmpty rewrite unfold motive let in uncons coe hcom tinc tsquash trec qcls qeq qsquash qind pdiscr packI toI64 toU8 toU32 toU64 toNat asU8 asU32 asU64 asI64 bisim addi subi muli addc subc mulc divi remi eqi lti lei andi ori xori noti shli shri addt head tail refl fst snd suc tt b0 b1 wsome wtrue wfalse wnone wlink wlaw rep dual seen strCat strLen strEq bytesLen sliceLen bytesEq sliceEq bytesCat bytesGet sliceGet slice sliceUncons bytesFold sliceFold strBytes sliceUntil sliceAfter withBuf bufLen bufGet bufSet bufSwap) ++
          @f32_ops

  # `omega` is the ASCII spelling of the grade ω. It is an operator word,
  # the same way `lam` is the ASCII spelling of λ.
  @word_ops ["lam1", "lam", "Pi", "omega"]
  @pi ["Π", "Pi"]
  @lam ["λ", "lam"]
  @elam ["λ¹", "lam1", "λ", "lam"]

  @symbolic [
    ":=",
    "=>",
    "==",
    "::",
    "->",
    "-o",
    "<=",
    "λ¹",
    "⊸",
    "→",
    "×",
    "⊎",
    "≡",
    "≤",
    "⊢",
    "λ",
    "Π",
    "ω",
    "~",
    "@",
    "/",
    "*",
    "+",
    "-",
    "=",
    "<"
  ]

  @naming ~w(def data quotient session conform prefix meet place scheme talk choreography param axiom endpoint seat link temporal repr family contract) ++
            @nu

  @keywords @pay_stop ++
              @proc ++
              @talk ++
              @choreo ++
              @place ++
              @may_fail ++
              @temporal ++
              @family ++
              @contract ++
              @repr ++
              @prefix_move ++
              @term

  @lexicon (
             typed =
               Enum.map(@types, &{&1, :type}) ++
                 Enum.map(@decl ++ @nu ++ @extra_decl, &{&1, :declaration}) ++
                 Enum.map(@word_ops, &{&1, :operator}) ++
                 Enum.map(@keywords, &{&1, :keyword})

             {rows, _} =
               Enum.reduce(typed, {[], %{}}, fn {word, kind}, {rows, seen} ->
                 if Map.has_key?(seen, word) do
                   {rows, seen}
                 else
                   {[{word, kind} | rows], Map.put(seen, word, kind)}
                 end
               end)

             Enum.reverse(rows)
           )

  @kind_by Map.new(@lexicon)

  # Context groups for `muro words --json`, built from the same lists the
  # parser and lexer read. `unboxed` and `init` stay outside `@lexicon` so
  # the lexer leaves them as ordinary identifiers, while still appearing
  # here with `lexer: false` for book generators.
  @context_groups [
    {"type", @types},
    {"declaration", @decl ++ @extra_decl ++ @nu},
    {"book-entry", @book ++ @nu ++ ["unboxed"]},
    {"operator", @word_ops},
    {"term", @term},
    {"payload-stop", @pay_stop},
    {"session-reserved", @reserved},
    {"process", @proc},
    {"talk", @talk},
    {"choreography", @choreo},
    {"place", @place},
    {"may-fail", @may_fail},
    {"temporal", @temporal},
    {"family", @family},
    {"contract", @contract ++ ["init"]},
    {"repr", @repr},
    {"session-prefix", @prefix_move}
  ]

  @entries (
             by_word =
               Enum.reduce(@context_groups, %{}, fn {context, words}, acc ->
                 Enum.reduce(words, acc, fn word, inner ->
                   Map.update(inner, word, MapSet.new([context]), &MapSet.put(&1, context))
                 end)
               end)

             by_word
             |> Enum.sort_by(&elem(&1, 0))
             |> Enum.map(fn {word, contexts} ->
               base = %{
                 "word" => word,
                 "contexts" => contexts |> MapSet.to_list() |> Enum.sort(),
                 "lexer" => Map.has_key?(@kind_by, word)
               }

               case Map.fetch(@kind_by, word) do
                 {:ok, kind} -> Map.put(base, "kind", Atom.to_string(kind))
                 :error -> base
               end
             end)
           )

  @schema "muro.words/v1"

  @doc "Declaration words. Membership is exact, as in the parser."
  def decl_words, do: @decl

  def decl_word?(name) when is_binary(name), do: name in @decl

  @doc "Declaration words that end a surrounding form on their own."
  def book_words, do: @book

  @doc "Words that end a payload type."
  def pay_stop_words, do: @pay_stop

  def pay_stop?(name) when is_binary(name), do: name in @pay_stop

  @doc "Names a session argument must not take."
  def reserved_session_words, do: @reserved

  def reserved_session?(name) when is_binary(name), do: name in @reserved

  @doc "Process words. A value cannot be one of these names."
  def proc_words, do: @proc

  def proc_word?(name) when is_binary(name), do: name in @proc

  @doc "Words that open a process form, besides a bare name or a parenthesis."
  def proc_start_words, do: @proc_start

  @doc "Words that open a protocol inside a session argument."
  def proto_head_words, do: @proto_head

  def talk_words, do: @talk

  @doc "Talk words that end a payload. `with` is not one of them."
  def talk_stop_words, do: @talk_stop
  def choreo_words, do: @choreo
  def place_words, do: @place
  def may_fail_words, do: @may_fail
  def temporal_words, do: @temporal
  def family_words, do: @family
  def contract_words, do: @contract
  def repr_words, do: @repr

  def nu_words, do: @nu
  def pi_words, do: @pi
  def lam_words, do: @lam
  def elam_words, do: @elam

  def arrow_words, do: ["→", "->"]
  def times_words, do: ["×", "*"]
  def sum_words, do: ["⊎"]
  def cons_words, do: ["::"]
  def le_words, do: ["<=", "≤"]
  def equiv_words, do: ["≡", "=="]

  @doc "Linear and affine arrows, longest forms first."
  def earrow_forms, do: [{"⊸", :lin}, {"-o", :lin}, {"→", :aff}, {"->", :aff}]

  @doc "Operators, longest first. `⊢` is printed in evidence and is not a parse error."
  def operators do
    Enum.sort_by(@symbolic ++ @word_ops, &byte_size/1, :desc)
  end

  @doc "Symbolic operators. A following identifier character does not extend them."
  def symbolic_operators do
    Enum.sort_by(@symbolic, &byte_size/1, :desc)
  end

  @doc "`[]`, the nil value, as one token."
  def nil_token, do: "[]"

  @doc "`%0` and `%1`. `%10` is not one of these."
  def mult_tokens, do: ["%0", "%1"]

  @doc "Declaration words whose next name is the name being defined."
  def naming_words, do: @naming

  def naming?(word) when is_binary(word), do: word in @naming

  @doc "Every classified word and its lexer kind. The first kind wins."
  def lexicon, do: @lexicon

  def kind(word) when is_binary(word), do: Map.get(@kind_by, word)

  @doc "Schema identifier for `muro words --json`."
  def schema, do: @schema

  @doc """
  Every reserved and contextual word with its grammar contexts, sorted
  by word. Built from the same lists the parser and lexer read.
  """
  def entries, do: @entries
end
