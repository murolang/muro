---
title: Grammar
slug: grammar
order: 16
summary: The surface grammar lib/muro/parser.ex implements.
---

# Grammar

In brief: this is the grammar `lib/muro/parser.ex` implements. ASCII aliases are in parentheses. If this page and the parser disagree, the parser is the implementation and this page is wrong. `muro check` parses this grammar. The self-contained executable and `mix muro.check` use the same parser. The executable skips Mix startup. Several files can be named in one check, and `--fuel` applies to every file. See [The executable](binary.md).

```
book       ::= (import | param | axiom | nu | data | quotient | repr | talk | choreography | session | conform | prefix | place | scheme | move | endpoint | read | meet | temporal | family | contract | seat | link | doc-clause | def)*
import     ::= "import" string             -- relative, "pkg:…", or "std:…"
param      ::= "param" ident ":" tag term  -- supplied by an importing file
axiom      ::= "axiom" ident ":" tag term  -- no body; the checker requires evidence
nu         ::= ("ν" | "nu") ident binder+ ":" "Type" "where" "uncons" ":" term
data       ::= ["unboxed"] "data" ident binder* ":" telescope "where" (ident ":" term doc?)+
quotient   ::= "quotient" ident binder* ":=" term "/" term
             | "quotient" ident binder* ":" "Type" "where" ("|"? ident ":" term doc?)+
doc        ::= "doc" string             -- one line, no interpolation; erased. A line break is LF, CR, U+0085, U+2028, or U+2029, raw or escaped
doc-clause ::= "doc" ident string       -- the same string; the name is one definition in scope, documented once in the import graph
repr       ::= "repr" ident ":=" (rshape | rvariant ("|" rvariant)*)
rvariant   ::= ident "=>" rshape         -- "nil =>" names the constructor nil
rshape     ::= rtight ("else" (numeral | ident))*
rtight     ::= "boolean" | "string" | rnumber | "nil" | ":" ident | string
             | "timestamp" | "timestamp" "minutes"
             | "interned" "string"
             | ident                     -- a type with its own repr, Nat, or String
             | "list" rtight | "optional" rtight | "nullable" rtight
             | "map_of" rtight "=>" rtight
             | "tuple" "{" [rshape ("," rshape)*] "}"
             | "map" ["open"] "{" [rentry ("," rentry)*] "}"
             | "(" rshape ")"
rnumber    ::= ("integer" | "signed") ["string"] rbound
             | ("decimal" | "signed" "decimal") "string" rscale rbound
             | ("decimal" | "signed" "decimal") rscale ["rounded"] rbound
rbound     ::= ["wide" | "to" numeral]
rscale     ::= numeral
rentry     ::= (string | ":" ident) "=>" rshape
telescope  ::= "Type" | binder ("→" | "->") telescope | term ("→" | "->") "Type"
talk       ::= "talk" ident ":=" talk-term
choreography ::= "choreography" ident "roles" role ("," role)* global
role       ::= ident "shared"?         -- shared: one party for every key of a family
global     ::= message* choice?
message    ::= ident ("->" | "→") ident ":" ident pay?
choice     ::= ident "chooses" branch+
branch     ::= ident ":" (global | "end")
talk-term  ::= "over" | "(" talk-term ")" | ident
             | "say" party party pay talk-term
             | "offer" party party talk-term talk-term
party      ::= ident                  -- over, say, and offer are not parties
session    ::= "session" mult? ident sparam* ":=" (proto | "dual" sref | "seen" ident "with" ident "in" ident)
sparam     ::= "(" ident ":" "Nat" ")"
sref       ::= ident sarg*
mult       ::= "%0" | "%1"             -- default %0; %1 must finish
conform    ::= "conform" ident ":" sref ":=" proc
prefix     ::= "prefix" ident ":" psession ["at" position] ":=" pmove*
psession   ::= sref | "dual" sref | "dual" "(" sref ")"
position   ::= "start" | numeral | ident
pmove      ::= ("send" | "recv") "pick" ("b0" | "b1")
             | ("send" | "recv") pval
             | ident ("->" | "→") ident ":" ident pay?   -- on a choreography
             | ident "chooses" ident                     -- on a choreography
place      ::= "place" ident ":=" ("ambient" | "node" ident)
scheme     ::= "scheme" ident ":=" ("any" | "fixed" ident)
move       ::= "move" ("stay" | "cross") ident ":" ident
endpoint   ::= "endpoint" ident ":=" ident "at" ident
read       ::= "read" ("stay" | "cross") ident ":" ident "at" ident ":=" proc
meet-party ::= ident ("may" "fail")?
meet       ::= "meet" ident ":" meet-party "with" meet-party ("buffer" numeral)?
family     ::= "family" ident ":" ident "per" "key" "of" ident family-marks rule*
             | "family" ident ":" ident "per" "key" family-marks
                -- a choreography: the marks parse, and the checker refuses them
family-marks ::= ("may" "revert" | "may" "redeliver")*
                -- each at most once, either order. `, never reverted` needs `may revert`
contract   ::= "contract" ident ":" contract-entry ("skip")?
contract-entry ::= "idempotent" "init"
                 | "in" "order"
                 | "dense"
                 | "dedupe"   -- parsed, then refused: not in this version
rule       ::= ctor-hold ("," "never" "reverted")?
             | ident "once" doc? "," "held" "until" ident "resolved" "for" "every" "key"
ctor-hold  ::= ident "never" "held"
             | ident "held" "while" "earlier" "unresolved"
             | ident "held" "while" "any" "unresolved"
             | ident "held" "while" kind-unresolved ("," kind-span)*
             | ident "held" "until" kind-resolved ("," kind-span)*
kind-span  ::= "held" "while" kind-unresolved
             | "held" "until" kind-resolved
             | kind-unresolved
             | kind-resolved
kind-unresolved ::= ident "unresolved"   -- a constructor; earlier and any are the older while rules
kind-resolved   ::= ident "resolved"
seat       ::= "seat" ident ":" party "at" ident "in" ident
link       ::= "link" ident ":" ("stay" | "cross") ident "with" ident "in" ident
proto      ::= "end" | "(" proto ")"
             | ("send" | "recv") pay proto
             | ("send" | "recv") "(" ident ":" pay ")" proto
             | ("send" | "recv") "(" ident ":" "Bit" ")" "on" proto proto
             | ("choose" | "branch") proto proto
             | "rec" ident "." proto
             | "case" scrut ("|" ident "=>" proto)+
             | ident sarg*                   -- a session declared earlier; a rec variable takes no arguments
scrut      ::= ident | "(" ident ident ")"  -- the name just bound, or (run name)
sarg       ::= numeral | ident | "suc" sarg | "(" sarg ")"
proc       ::= "done" | "stop" | "(" proc ")"
             | "put" pval proc
             | "get" "(" ident ":" pay ")" proc fail-arm?
             | "get" "(" ident ":" "Bit" ")" "on" proc proc fail-arm?
             | ("pick0" | "pick1") proc
             | "cover" proc proc fail-arm?
             | "match" ident proc+          -- a positional arm stops before a bare fail
             | "match" ident ("|" ident ident* "=>" proc)+
             | "rec" ident "." proc
             | ident                         -- jump
fail-arm   ::= "fail" ("(" ident ":" pay ")")? proc
pay        ::= "Nat" | "Bit" | "Unit" | pay "*" pay | "(" pay ")"
             | "{" (ident ":" pay ("," ident ":" pay)*)? "}"
             | "Vec" pay pay
             | ident pay*                    -- non-indexed declared data type; arguments stop at the boundary below
pval       ::= numeral | "tt" | "b0" | "b1" | ident | "(" pval ")"
             | "(" pval "," pval ")"
             | "{" (ident "=" pval ("," ident "=" pval)*)? "}"
numeral    ::= [0-9]+
def        ::= "def" ident ":" tag term ":=" term
             | "def" ident ":" ety ":=" etm
tag        ::= "run" "internal"? | "spec" | "evidence"
ety        ::= "(" ident ":" ident ")" earrow ety
             | "done"
             | ident
earrow     ::= "⊸" | "-o" | "→" | "->"
etm        ::= eatom eatom*
eatom      ::= ("λ¹" | "lam1" | "λ" | "lam") "(" ident ":" ident ")" earrow etm
             | "dual" eatom
             | "meet" eatom eatom
             | "(" etm ")"
             | ident

term       ::= atom atom*                  -- juxtaposition is application
             | term "@" atom               -- path application (same precedence as juxtaposition)
             | term ("×" | "*") term
             | term "⊎" term               -- desugars to Either
             | term "::" term              -- desugars to cons
             | term ("→" | "->") term      -- non-dependent, = Π (_ : A) → B
             | term "~" term               -- bisimulation (also prefix "bisim")
atom       ::= "Type" | "Nat" | "String" | sliteral | "Bytes" | "Slice" | bliteral | "I64" | "F32" | "Unit" | "Empty" | "refl" | "tt" | numeral | "?"
             | "strCat" atom atom | "strLen" atom | "strEq" atom atom | "strBytes" atom
             | "bytesCat" atom atom | "bytesLen" atom | "sliceLen" atom
             | "bytesEq" atom atom | "sliceEq" atom atom
             | "bytesGet" atom atom | "sliceGet" atom atom
             | "slice" atom atom atom | "sliceUntil" atom atom | "sliceAfter" atom atom
             | "sliceUncons" atom
             | "bytesFold" atom atom atom atom | "sliceFold" atom atom atom atom
             | "Buf" atom | "withBuf" atom atom atom atom atom
             | "bufLen" atom | "bufGet" atom atom | "bufSet" atom atom atom | "bufSwap" atom atom atom
             | suc | pi | lam | let | match | matchEmpty | rewrite | idt | coe | hcom
             | trunc | "tinc" atom | "tsquash" atom atom atom | "trec" atom atom atom atom atom
             | quot | "qcls" atom | "qeq" atom atom atom atom | "qsquash" atom atom atom
             | "qind" atom atom atom atom atom atom atom
             | "pdiscr" atom atom
             | stream | unfold | uncons
             | "fst" atom | "snd" atom          -- sugar for let
             | "head" atom | "tail" atom
             | word
             | f32
             | "Tensor" atom atom | "addt" atom atom | "packI" atom atom
             | "Always" atom atom atom
             | "bisim" atom atom
             | "[]"                        -- desugars to nil
             | "(" term ")" | "(" term "," term ")"
             | ident

word       ::= "U8" | "U32" | "U64" | "WBool" | "wtrue" | "wfalse" | "wnone"
             | "Opt" atom | "wsome" atom | "wlink" atom | "wlaw"
             | "toU8" atom | "toU32" atom | "toU64" atom | "toI64" atom | "toNat" atom
             | "noti" atom | "asU8" atom | "asU32" atom | "asU64" atom | "asI64" atom
             | "addi" atom atom | "subi" atom atom | "muli" atom atom
             | "addc" atom atom | "subc" atom atom | "mulc" atom atom
             | "divi" atom atom | "remi" atom atom
             | "eqi" atom atom | "lti" atom atom | "lei" atom atom
             | "andi" atom atom | "ori" atom atom | "xori" atom atom
             | "shli" atom atom | "shri" atom atom
f32        ::= "f32" f32dec
             | "fneg" atom | "frsqrt" atom
             | "fadd" atom atom | "fsub" atom atom | "fmul" atom atom | "fdiv" atom atom
             | "fmin" atom atom | "fmax" atom atom
             | "flt" atom atom | "fle" atom atom
f32dec     ::= sign? digits ("." digits)? exp?   -- a digit run is required; "." alone is not a decimal
sign       ::= "+" | "-"
digits     ::= [0-9]+
exp        ::= ("e" | "E") sign? digits
numeral    ::= digit+                 -- the token "0" is zero; any other digit string is a closed numeral
suc        ::= "suc" "(" term ")" | "suc" atom
trunc      ::= "Trunc" atom
quot       ::= "Quot" atom atom
stream     ::= "Stream" atom
unfold     ::= "unfold" atom atom         -- seed, then a stream λ or a family pair
uncons     ::= "uncons" atom
qty        ::= "+" | "-" | "%0" | "%1" | ε  -- ε = %0 = affine (default); %1 must be used
grade      ::= "0" | numeral | "ω" | "omega" | "[" point "," point "]"
point      ::= "0" | numeral | "ω" | "omega"   -- not a nested interval; no leading zero
binder     ::= "(" qty ident ":" term ")"
             | "(" ident ":" "(" grade "," grade ")" term ")"  -- unmarked; the pair is evidence
pi         ::= ("Π" | "Pi") binder ("→" | "->") term
lam        ::= ("λ" | "lam") binder ("→" | "->") term
let        ::= "let" "(" ident "," ident ")" "=" term "in" term

match      ::= "match" term "motive" mot
               "|" "0" "=>" term
               "|" "suc" ident "=>" term
             | "match" term "motive" mot
               "|" "tt" "=>" term
             | "match" term "motive" mot
               "|" "wtrue" "=>" term
               "|" "wfalse" "=>" term
             | "match" term "motive" mot
               "|" "wsome" ident "=>" term
               "|" "wnone" "=>" term
             | "match" term "motive" mot
               ("|" ident ident* "=>" term)+
matchEmpty ::= "matchEmpty" term "motive" mot
rewrite    ::= "rewrite" term "motive" mot "in" term
mot        ::= "(" ("λ" | "lam")? (ident | binder) ("→" | "->") term ")"
               -- nested λ in the body cover index binders (Vec / Fin)
idt        ::= "{" term ("≡" | "==") term ":" term "}"
             | "{" term ("≡" | "==") term ":" "(" ident ":" "I" ")" ("→" | "->") term "}"
coe        ::= "coe" atom atom ivl-line atom
hcom       ::= "hcom" atom atom ivl-line atom ivl-line ivl-line ivl-line
ivl-line   ::= "(" ("λ" | "lam") (ident | "(" ident ":" "I" ")") ("→" | "->") term ")"

sliteral   ::= '"' (scalar | escape)* '"'
escape     ::= "\\" | "\"" | "\n" | "\u{" hex+ "}"   -- one Unicode scalar, not a surrogate
bliteral   ::= 'b"' (octet | bexp)* '"'
bexp       ::= "\\" | "\"" | "\n" | "\r" | "\t" | "\x" hex hex   -- one octet, 00 through FF
ident      ::= [A-Za-z_][A-Za-z0-9_-]*
comment    ::= "--" through end of line
space      ::= [ \t\n\r] | comment
```

## Notes the grammar does not say loudly enough

`axiom` parses a name, a tag, and a type, and it has no body. The grammar accepts `run`, `run internal`, `spec`, and `evidence`. The checker requires `evidence`. Any other tag is `<name>: an axiom is evidence`.

`f32` followed by a decimal is a literal. The decimal has an optional sign, a run of digits, an optional dot and a second run of digits, and an optional exponent. A missing digit run is not a decimal, so `f32 .5`, `f32 5.`, and `f32 1e` are refused. A bare name `f32` is an identifier. `f32 nan`, `f32 inf`, a hex spelling, and a value that does not round to a finite binary32 are refused. `f32 -0.0` needs the space: `-` continues an identifier, so `f32-0.0` is one name.

Application is juxtaposition (`f a b`). `motive`, `in`, and `def` never start an argument. Digits start atoms, so `| 0 =>` parses. A single arm `| tt => u` with no binders always parses as a match on `Unit` (because `tt` is the reserved kernel `Unit` value in term position, a single-constructor `data` type whose sole nullary constructor is named `tt` cannot be matched as data); two or more arms, or a `tt` arm with field binders, stay a data match. `wtrue` then `wfalse` is a match on `WBool`. `wsome` then `wnone` is a match on `Opt`. Those heads are the kernel constructors, and the arms are in that order. A later data production does not take them. A session `case` and a process `match` accept `| 0 =>` through `| w =>` as arm labels. The label is the decimal spelling that was written, so `| 00 =>` is `00` and it is not the arm `0`.

`I`, `i0`, and `i1` name the Cartesian interval sort and its two endpoints in term positions when no binder in scope and no declaration in the book defines that name (`I` as a constructor of `Bit` and `i0` or `i1` as bound variable names keep their declared or bound meanings). `{a ≡ b : (i : I) → A}` is a dependent path type (`(_ : I)` when `A` does not mention `i`). `λ (i : I) → t` is path abstraction when no binder in scope and no non-constructor declaration in the book defines `I` (so `λ (i : I) → t` remains path abstraction when a data constructor is named `I`). `p @ r` is path application, at the same tight left-associative precedence as juxtaposition (`h x @ i` is `(h x) @ i`, and `f p @ i x` is `((f p) @ i) x`). `coe r s (λ i → A) e` (also `(λ (i : I) → A)`) is Cartesian coercion from `r : I` to `s : I` along a Kan type line `A` applied to `e`. `hcom r s (λ j → A) x (λ k → u0) (λ k → u1) (λ j → cap)` is 1-axis binary homogeneous composition from `r` to `s` evaluated at `x : I` with opposing `x = i0` and `x = i1` tubes `u0`, `u1` and cap `cap`. `Trunc A` is the small propositional truncation of `A : Type` (in `spec`). `tinc a` injects `a : A` into `Trunc A`, `tsquash x y r` connects `x, y : Trunc A` along `r : I` (`tsquash x y i0` reduces to `x` and `tsquash x y i1` reduces to `y`), and `trec A B h f e` eliminates `e : Trunc A` into `B : Type` given `h : Π (x : B) → Π (y : B) → {x ≡ y : (_ : I) → B}` and `f : A → B` (`trec A B h f (tinc a)` reduces to `f a`). `Quot A R` is the small set-quotient of `A : Type` by `R : Π (_ : A) → Π (_ : A) → Type` (in `spec`). `qcls a` injects `a : A` into `Quot A R`, `qeq a b rel r` connects `qcls a` and `qcls b` along `r : I` given `rel : R a b` (`qeq a b rel i0` reduces to `qcls a` and `qeq a b rel i1` reduces to `qcls b`), `qsquash p q r` connects parallel paths `p, q : {x ≡ y : (_ : I) → Quot A R}` along `r : I` (`qsquash p q i0` reduces to `p` and `qsquash p q i1` reduces to `q`), and `qind A R B h f resp e` eliminates `e : Quot A R` into a set-valued motive `B : Π (_ : Quot A R) → Type` given `h : Π (z : Quot A R) → isSet (B z)`, `f : Π (a : A) → B (qcls a)`, and `resp : Π (a : A) → Π (b : A) → Π (rel : R a b) → {f a ≡ f b : (i : I) → B (qeq a b rel i)}` (`qind A R B h f resp (qcls a)` reduces to `f a`). `pdiscr b p` witnesses disjointness of `0` and `suc` on `Nat` along a path (`b : Nat` in `spec` and `p : {0 ≡ suc b : (_ : I) → Nat}` give `pdiscr b p : Empty` in `spec` and `evidence`, with no reduction rule).

`unboxed` is a keyword only as the word immediately before `data`. `def unboxed` is a definition, and a constructor may be named `unboxed`. A keyword is a whole word. `successor`, `reflect`, `ttl`, and `Natural` are identifiers; `suc`, `refl`, `tt`, and `Nat` are not. `->` ends a word, so `Nat->Nat` is an arrow. Inside a `repr` body the words `boolean`, `string`, `integer`, `nil`, `list`, `optional`, `nullable`, `tuple`, `map`, `open`, `interned`, `map_of`, `else`, `timestamp`, `minutes`, `decimal`, and `signed` are keywords. `string` is a standalone shape for `String`, and also appears in `interned string`, `integer string`, `decimal string`, and `signed string`. `wide` and `to` are keywords only as the bound of a number shape. `rounded` is a keyword only after the scale of `decimal`. `muro words --json` (`mix muro.words --json`) prints the full machine-readable list of reserved and contextual words (schema `muro.words/v1`), generated from `Muro.Words`. In a term, `String`, `strCat`, `strLen`, `strEq`, `Bytes`, `Slice`, `bytesCat`, `bytesLen`, `sliceLen`, `bytesEq`, `sliceEq`, `bytesGet`, `sliceGet`, `slice`, `sliceUntil`, `sliceAfter`, `sliceUncons`, `bytesFold`, `sliceFold`, and `strBytes` are keywords. `Buf`, `withBuf`, `bufLen`, `bufGet`, `bufSet`, and `bufSwap` are keywords. `slice` is that keyword, so it does not steal a longer name such as `sliceLen`. A core string has the escapes `\\`, `\"`, `\n`, and `\u{…}`. A bytes literal is `b"…"` with `\\`, `\"`, `\n`, `\r`, `\t`, and `\xHH`. `\xHH` is exactly two hex digits. `\u{…}` is not a bytes escape. `ab"…"` is a name and then a string. A `repr` string and an import path stay a raw span: a backslash is a character, and a quote ends the span. They are not a bytes literal. `else` binds looser than `list`, `optional`, `nullable`, and `map_of`; parentheses group a shape. Outside that body they are identifiers, so `def else : run Nat := 0`, `def timestamp : run Nat := 0`, `def decimal : run Nat := 0`, `def signed : run Nat := 0`, `def wide : run Nat := 0`, `def to : run Nat := 0`, `def rounded : run Nat := 0`, a constructor `interned`, and `data map_of` are definitions. `nil =>` at the start of a variant names the constructor `nil`.

`end`, `send`, `recv`, `choose`, `branch`, `rec`, `case`, `done`, `stop`, `put`, `get`, `pick0`, `pick1`, `cover`, `b0`, and `b1` are keywords inside a `session` or a `conform`. Outside that form they are identifiers, so `def end : run Nat := 0` is a definition. `prefix` is a keyword in `prefix name :`. `at` there ends the session use and is not an argument, so `frames 3 at 1` is the session `frames` at `3`, then position `1`. A move is `send` or `recv`, then `pick b0` or `pick b1`, or the payload value a `put` writes. `def prefix : run Nat := 0` is a definition. When the name after the colon is a choreography and not a session, a move is an interaction written as the choreography writes it: `a -> b : label`, with the payload type when it is not `Unit`, or `p chooses label`. A move begins on a name followed by `->`, `→`, or `chooses`. The page is [Choreography](choreography.md#a-legal-prefix). `start` and `pick` are keywords in that form: `at start`, and `send pick b0`. The lexer classifies them in every position. `def start : run Nat := 0` and `def pick : run Nat := 0` are definitions. `match` is a keyword in a process, where it chooses the next action, and in a term, where it is the eliminator. Parentheses group a nested protocol or process: `recv Nat (send Nat end)`. `send` and `recv` name one payload type and one continuation. `put` writes a value of that type. `get` names the type. `choose` and `branch` still name two protocols. `dual` is a keyword in `session name := dual name` and in an endpoint function (`dual s`). Outside those forms it is an identifier, so `def dual : run Nat := 0` is a definition. The mark on a dual session is the named session's mark when it is omitted. `seen` is a keyword in `session name := seen party with party in talk`. `with` there names the other party, and `in` names the description. Outside that form `seen` is an identifier, so `def seen : run Nat := 0` is a definition. `meet` and `with` are keywords in `meet name : left with right`. `meet` is also the keyword in an endpoint function (`meet s t`). `with` is also the keyword between the two parties of a `seen` session. Outside those forms they are identifiers, so `def meet : run Nat := 0` and `def with : run Nat := 0` are definitions. `may` and `fail` are keywords in `party may fail` on either party of that meeting, and `buffer` stays last. `fail` is also the failure arm after a completed `get`, `get … on`, or `cover`: `get (r : Report) done fail done`, or `fail (e : Reason)` when the arm names a reason. `get Nat fail` is a call of a process named `fail`. Outside those forms `may` and `fail` are identifiers, so `def may : run Nat := 0` and `def fail : run Nat := 0` are definitions, and `may fail` in a `run` term is an application. `may fail` on a talk, a choreography, a link, a seat, an endpoint, an endpoint function, or a process is `may fail is only a mark on a party of a meet`. A positional `match` stops before a bare `fail`. `get (b : Bit) match b done done fail done` is two arms and then the failure arm of that `get`. `(fail)` and `| b0 => fail` remain a process named `fail`. A positional `match` with no arm yet, whose next word is `fail`, is `expected a process`. The lexer classifies `may` and `fail` in every position, because they are lexicon words. They are keywords only in the meeting mark and in the failure arm. `down` is not a keyword.

A payload type is `Nat`, `Bit`, `Unit`, a pair, a record of named fields, a vector, or a non-indexed declared data type applied to the payload types written after it (`send Bool end`, `send (Maybe Nat) end`). `Vec` is the vector form, so a data type of that name is not written there. A pair is a tuple, and `*` in a payload associates to the right, so `send Nat * Bit end` is `send (Nat * Bit) end`. A record is a map whose keys are the names written there, in that order, and that order is the type: `{x : Nat, y : Nat}` and `{y : Nat, x : Nat}` are different types. `{}` is the empty record. A repeated name is refused. A key is a name in the type. `Vec Nat n` is a vector whose length is the name `n`. `Vec Nat 2` is a vector of that numeral length. The element is one payload type, so a pair element is parenthesized: `Vec (Nat * Bit) n`. `Nat`, `Bit`, `Unit`, and `Vec` are those types only where a payload is written. Outside a payload, `Bit` is an identifier, so `def Bit : run Nat := 0` is a definition, and so is `def Vec : run Nat := 0`. A payload value is a numeral, `tt`, `b0`, `b1`, a pair `(v, w)`, a record `{ name = v }`, `rep`, a constructor (`true`, `(just 0)`, `(cons 0 nil)`), a variable bound by an enclosing `get`, or the application of an in-scope `run` definition (`(effective self)`, `(bump 0)` when `bump` calls an earlier `run`, or a bare run name). The sent value is the value that definition computes from its arguments. A `run` that calls itself or a later `run` is not a put source. `rep n 0` is a vector of the length `n` whose element is `0`. `rep` is that value only where a payload value is written. The type of a value is the type of what was written, in that order.

A payload argument stops before a token that begins something else. The words are `def`, `data`, `session`, `conform`, `prefix`, `meet`, `place`, `scheme`, `move`, `endpoint`, `read`, `talk`, `choreography`, `seat`, `link`, `relay`, `import`, `param`, `axiom`, `where`, `nu`, `ν`, `end`, `send`, `recv`, `choose`, `branch`, `rec`, `case`, `on`, `done`, `stop`, `put`, `get`, `pick0`, `pick1`, `cover`, `over`, `say`, and `offer`. `temporal <name> :`, `family <name> :`, `repr <name> :=`, and `quotient <name> ... :` / `:=` stop as well. A role continuation stops: a name followed by `->`, `→`, `chooses`, or `:`. That colon is a branch label, and `end` closes a choice. `)` and `}` stop. A recursion variable in scope is the continuation, not an argument (`send Bool X`). `(` and `{` still open a payload. Parentheses group one that would otherwise be read as what follows (`(Reply)`, `(Maybe (List Nat))`). Omitting `end` after the payload is a parse error at that point, and the message says `end` was expected. The next declaration stays where it is. A vector length is a numeral or a name, and a token from this list is not a length. The checker takes exactly as many arguments as the declaration has parameters. `Reply takes 0 arguments, given 2` is that refusal, and one parameter is `argument`.

Value binding: `get (k : Type) continuation` receives a value of that type and binds it to `k`. The continuation can send that name at that type. `get (k : Nat) (put k done)` sends back the value it received. The innermost binding of a name is the one that is sent. Every payload type is data, so the bound value can be sent more than once. `recv (n : Nat) continuation` binds `n` for the payloads in the continuation. `recv (n : Nat) (send (Vec Nat n) end)` receives a nat and then sends a vector of that length. `send (n : Nat)` binds the same way. `recv (Nat)` and `recv (Vec Nat n)` name a type and do not bind. `send (d : Nat) {d ≤ w}` is an evidence payload: the sender owes `d ≤ w`. The left side of the bound is the name just bound, and the right side is a numeral or a nat bound earlier. `<=` is the same as `≤`. The payload is `Nat`. The name is in scope in its bound only. `recv (d : Nat) {d ≤ w}` receives that nat. `put` writes the nat alone. `recv (b : Bit) on S T` receives a bit. `b0` continues as `S` and `b1` continues as `T`. `send (b : Bit) on S T` sends that bit. `get (b : Bit) on P Q` offers both arms and binds the bit in each. The sender writes `put b0` or `put b1`. A variable does not select an arm, and neither does a computed bit. `get (b : Bit) (match b P Q)` is a process. The scrutinee is the name that `get` just bound. A bit has two arms, `b0` then `b1`. A declared data type has one arm per constructor, in declaration order. The arms are processes with no constructor names, or `|` followed by the constructor, one name per field, and `=>`. A nat received under a numeral bound has one arm per numeral from `0` through that bound, written `| 0 =>` … `| w =>` in that order, or as positional processes in the same order. The binder count is the field count. A bit stays two processes, `b0` then `b1`, and the same two names may be written. Each arm conforms to the one continuation. The processes may differ, and the received value chooses which process runs. `match` outside a process is the term `match`. `on` is a keyword only after that bit binder. Outside that form it is an identifier, so `def on : run Nat := 0` is a definition. `case f | bytes => S | headers => T` is the continuation of the `send` or `recv` that bound `f`. The arms are constructors, in declaration order. `case (late f) | true => S | false => T` applies the `run` `late` to that name. `case` outside a protocol is an identifier, so `def case : run Nat := 0` is a definition. `recv (n : Nat) on` is refused: a next action is chosen by a bit. `get Bit on` is refused: a bit index is bound. `rec X. S` is that protocol again where `X` stands. The name is an identifier, then a dot, then the body. `X` alone is that continuation. The same form repeats a process: `rec X. P`, and `X` is the jump. A variable must sit under an action of its own `rec`. `rec X. X` is refused. A name in a process with no `rec` is refused. A name in a protocol is a call of a session declared earlier. Its arguments are nat values: a numeral, a name, `suc` of an argument, or a parenthesized application such as `(bump 0)`. A parameter is `(k : Nat)` before `:=`. `(send …)` after a name is the next protocol, not an argument, so `choose ack (send Nat end)` is `ack` and then that send. `choose (ack) (frames 3)` writes two arms when the second arm would otherwise look like an argument. `dual ping` may name a session declared later. `dual (stream 0)` is the dual of that application. `rec` is a keyword only inside a protocol or a process, so `def rec : run Nat := 0` is a definition.

`talk`, `over`, `say`, and `offer` are keywords in `talk name := …`. `over` finishes the description. `say` is one party sending one payload, then one continuation. A party off that `say` has the continuation's session. `offer` is one party choosing, and it still has two arms. A party off an `offer` has a session when both arms are the same description. A party is a name. `over`, `say`, and `offer` are not party names. A name in a description is another description. Outside that form they are identifiers, so `def talk : run Nat := 0` and `def say : run Nat := 0` are definitions. The mark on a `seen` session is the mark written there. An omitted mark is `%0`.

`choreography` is a keyword only when a name follows. There is no `:=`. `roles` and `chooses` are keywords only inside the body, so `def roles : run Nat := 0` and `def chooses : run Nat := 0` are definitions, and so is `def choreography : run Nat := 0`. `shared` is a mark only right after a role of the `roles` list, and not when the role is followed by `->`, `→`, `chooses`, or `:`: `roles a, shared` followed by `shared -> a : x` is a role named `shared`. `def shared : run Nat := 0` is a definition. A constructor `choreography : Box` is not the declaration. A message is `a -> b : label`, and `→` is the same arrow. The payload is optional and defaults to `Unit`. It is a `pay`, and it does not bind a name. A payload on a message stops at the same boundary as a session payload: a declaration word or entry, a name followed by `->`, `→`, `chooses`, or `:`, a protocol word, `over`, `say`, `offer`, or a closer. That name is the next interaction, not an argument. A choice ends the sequence. Each branch is `label: ` and a global type. `label: end` is the empty global type. `end` after a finished nested choice closes that choice, so the next label belongs to the outer one. `end ->` is a role named `end` sending, and `end:` is a branch label. A choice of one branch parses and is refused. The page is [Choreography](choreography.md).

`ambient` and `node` are keywords on the right of a `place`. `any` and `fixed` are keywords on the right of a `scheme`. `stay` and `cross` are keywords in a `move`, and in a `link`. Outside those forms they are identifiers, so `def stay : run Nat := 0` is a definition. A `place` names `ambient` or `node` followed by a node name. A `scheme` is `any`, or `fixed` followed by a place name. A `move` states `stay` or `cross`, then a scheme name, then a place name.

`at` is a keyword in an `endpoint`, in a `read`, and in a `seat`. An `endpoint` names a session and a scheme: `endpoint name := session at scheme`. A `read` states `stay` or `cross`, then a process name, an endpoint name, `at`, a place name, and a process. A `seat` names a party, a place, and a description: `seat name : party at place in talk`. A `link` states `stay` or `cross`, then two seats, `in`, and that description: `link name : stay seat with seat in talk`. Outside those forms `endpoint`, `read`, `at`, `seat`, and `link` are identifiers, so `def seat : run Nat := 0` and `def link : run Nat := 0` are definitions. The same place stays. Two places cross once. The payload stays on the session.

`%0` and `%1` are whole tokens. `%10` is not `%1` followed by `0`. On a session, an unmarked session is `%0`, and `%1` requires the process to finish. On a Π or λ binder, an unmarked binder is `%0`, and `%1` requires the variable to be used. Both marks are the affine quantity. The λ mark and the Π mark must agree.

A grade pair is written on an unmarked binder, `(n : (1, 0) Nat)`. The first grade is the run use and the second is the type use. `ω` and `omega` are the same grade. An interval is inclusive, and its ends are points. `[2, 1]` is empty. `(x : (0, 1))` is still a pair, because no type follows the grades. A `+`, `-`, or `%` mark is not written together with a grade pair. The pair is evidence. Emit erases it.

An endpoint function has no mode tag. Its type starts with `(`. `(s : ping) ⊸ ping` is a linear arrow (`-o` is the same arrow). `(s : ping) → ping` is affine. `λ¹` (`lam1`) binds the endpoint linearly. `λ` (`lam`) binds it affinely. The arrow after `λ` may be `→` or `⊸`; the multiplicity is the lambda's. `done` is the meeting. `dual` and `meet` are keywords in that body: `dual s`, `meet s t`. `+`, `-`, and `%` on an endpoint binder are refused. The function is evidence. The named session may repeat, and its payload may be a declared data type. `dual` keeps `rec` and that payload. A following `def`, `session`, or `meet name :` is the next entry.

Inside a `data` block each constructor declaration `ident ":" term` begins on its own line; that is how an application stops before the next constructor. `doc "…"` may follow that type. The string is one line, with no interpolation, and it is erased. A line break is LF, CR, U+0085, U+2028, or U+2029, written raw or as `\u{…}` of any spelling. Any other scalar a core string accepts is kept, including tab and `\u{0}`. The family paragraph below says where `doc` is a keyword. A nat field may carry a numeral bound before the arrow, `(slot : Nat) {slot ≤ 1}`. The left side is that field and the right side is a canonical decimal. The page is [Terms](language.md#a-bounded-field). On one line, `f x : Nat` inside `{ … }` is the application `f x` followed by the type. A following line that starts with `session`, `conform`, or `prefix`, or with a `place`, `scheme`, `move`, `endpoint`, `read`, `meet`, `temporal`, `family`, `contract`, `quotient`, `talk`, `choreography`, `repr`, `seat`, or `link` entry, ends that type the same way. A constructor may be named `talk`, `choreography`, `place`, `scheme`, `move`, `endpoint`, `read`, `meet`, `temporal`, `family`, `contract`, `quotient`, `repr`, `seat`, or `link`: the entry forms are `talk name :=`, `choreography name` followed by `roles`, `place name :=`, `scheme name :=`, `move stay` or `move cross`, `endpoint name :=`, `read stay` or `read cross`, `prefix name :`, `meet name :`, `temporal name :`, `family name :`, `contract name :`, `quotient name ... :` or `quotient name ... :=`, `repr name :=`, `seat name :`, and `link name :`. `talk : Type`, `choreography : Box`, `meet : Type`, `temporal : Box`, `family : Box`, `contract : Box`, `quotient : Box`, `repr : Box`, `seat : Type`, and `link : Type` are constructors. `buffer` is a keyword only after the right-hand process of `meet name :`, and only with a numeral. `def buffer : run Nat := 0` is a definition. `def repr : run Nat := 0` is a definition. The host shape of a data type is [Host representations](repr.md).

`temporal` is a keyword only in `temporal name :`. The declaration names a meeting and a formula: `always`, `eventually`, or `leads_to`. `always (P implies eventually Q)` is `P leads_to Q`. Inside that declaration, `always`, `eventually`, `leads_to`, `implies`, `or`, `and`, `not`, `true`, `false`, `at`, `has`, `is`, `inbox`, `head`, `empty`, `full`, `done`, `stopped`, `dead`, `forall`, and the ordinals `first`, `second`, `third`, `4th`, `5th`, … are keywords. `<=` is `≤`. Outside that form they are identifiers, so `def always : run Nat := 0` is a definition and a constructor may be named `leads_to`. `dead` is a keyword only in `role dead`. `def dead : run Nat := 0` and a process named `dead` stay names. The lexer classifies `dead` in every position, with `done` and `stopped`. A proposition is `implies`, then `or`, then `and`, then `not`. `implies` associates to the right. A nested `always` is a proposition atom and binds like `not`: its operand is an atom, `not`, or a parenthesised proposition. `P implies always Q` is the same proposition as `P implies (always Q)`. `always P and Q` is `(always P) and Q`, and `always P implies Q` is `(always P) implies Q`. `always (P and Q)` is the wide form. `eventually`, `leads_to`, and `forall` after `implies` stay `nested temporal operator`. `forall (x : T). formula` binds `x` as a value in the propositions. Over a family of a choreography, `done k (a -> b : label)` and `done k (p chooses label)` are atoms: `done` followed by a key and `(`, then an interaction written as the choreography writes it, then `)`. `done done` stays the role atom. There is no `under fair`. After the formula, `relies` names one closed-list entry: `relies idempotent init`, `relies in order`, or `relies dense`. `relies` is a keyword only there. `skip` does not follow it. The page is [Temporal](temporal.md). The contract is [State machines](fsm.md#an-external-contract).

`family` is a keyword only in `family name :`. The declaration names a buffered meeting and a closed kind: `family name : meeting per key of kind`, then one rule for each constructor. `may redeliver` and `may revert` may follow the kind, before the rules, in either order, each at most once. `may` is a keyword in those marks. `redeliver` and `revert` are keywords only there. Either mark in a `run` term is an application. `def may : run Nat := 0`, `def redeliver : run Nat := 0`, `def revert : run Nat := 0`, and `def reverted : run Nat := 0` stay definitions. A second copy is `duplicate family mark may redeliver` or `duplicate family mark may revert`. A line that is only the mark, including one written after a finished family, is `may revert is only a mark on a family`, and the same sentence names `may redeliver`. `skip` after the mark is `skip is a mark on a contract entry, not on may revert`. A constructor written in the rule position is still a rule. A rule is `name never held`, `name held while earlier unresolved`, `name held while any unresolved`, `name held while <kind> unresolved`, `name held until <kind> resolved`, `<name> once`, or `<name> once, held until <kind> resolved for every key`. The last two are one step for the family, not a constructor. `<name> once` has no hold: it is open from the start, and it may end `, never reverted`. The comma is required, and the `until` names one constructor. `doc "…"` may follow a constructor's type, and it may follow `once` before that comma. The string is one line and is not interpolated. A second `doc` is refused, and so is a line break (LF, CR, U+0085, U+2028, or U+2029, raw or escaped) or `#{`. It is erased: the checker and every code backend ignore it. The family JSON outline and the Mermaid diagram keep it. `doc "` is the constructor doc and the once-step doc. A book clause `doc name "…"` is separate, and it uses this same string. `doc` is not a keyword in any other place. `def doc : run Nat := 0` is a definition, a constructor may be named `doc`, and `packed : Box doc` applies `Box` to the variable `doc`. A constructor type that applies `doc` to a string is written `(doc "…")`. A finished constructor rule may end `, never reverted`. The comma is required. `worker held until front resolved, never reverted` and `front never held, never reverted` are that mark. It is a fact about that constructor on a family that is also `may revert`. A family without `may revert` is refused with `never reverted needs may revert: every kind is already one-way`. A second trailer is `duplicate rule mark never reverted`. Words after the trailer are `never reverted ends the rule`. The trailer with no hold before it is `never reverted follows a hold rule`. The trailer on a `for every key` step is `never reverted marks a constructor or a once step with no hold`. The mark sits on the rule because a fact about one constructor is already written there, a comma already continues a rule, and `never` is reserved in that position. The family mark stays `may revert`, and a constructor with no trailer keeps the revert that mark already gives it. `once`, `for`, and `every` are keywords only in that rule. `member` is a keyword in the atom `member key`. A comma continues a named list: `held while front unresolved, schema unresolved` and `held until front resolved, schema resolved`. Repeating `held` switches mode, so `held until front resolved, held while front unresolved` is both tests, and the same kind may be in both. `while earlier` and `while any` are the two older rules, so a constructor spelled `earlier` or `any` is not a `while` target. An `until` rule may name those constructors: `held until earlier resolved`, `held until any resolved`. A constructor spelled `until` or `while` is a kind in the other form: `held while until unresolved`, `held until while resolved`. `per`, `key`, `of`, `never`, `while`, `earlier`, `any`, `until`, `unresolved`, `reverted`, `once`, `for`, and `every` are keywords of that form. `reverted` is a keyword only in `, never reverted`. `any` is also the keyword on the right of a `scheme`. `held` is a keyword on a rule and in the atom `held key kind`. `opened` and `resolved` are keywords in `opened key kind` and `resolved key kind`, and in `opened <step>` and `resolved <step>` when that name is a `for every key` step. `member key` is membership. `earlier_resolved key kind` is the instances of that key and constructor created before the one opening. `some_resolved key kind` is one resolved instance of that key and kind. Outside those forms they are identifiers, so `def family : run Nat := 0`, `def per : run Nat := 0`, `def held : run Nat := 0`, `def any : run Nat := 0`, `def until : run Nat := 0`, `def earlier_resolved : run Nat := 0`, `def some_resolved : run Nat := 0`, `def once : run Nat := 0`, `def for : run Nat := 0`, `def every : run Nat := 0`, `def member : run Nat := 0`, and `def reverted : run Nat := 0` are definitions. `opened done` is still the role atom: the next word is `done`, `stopped`, `dead`, `at`, or `has`. A constructor `family : Box` is not the declaration. The page is [Temporal](temporal.md#a-keyed-family). `family name : plan per key`, with no `of` and no rule, ranges over the choreography `plan` ([Choreography](choreography.md#a-family-of-a-choreography)). `may redeliver` and `may revert` on a family of a choreography are refused: `may redeliver is a mark on a family of a meeting`, and the same sentence names `may revert`.

`contract` is a keyword only in `contract name :`. The entry is one name from a closed list. This version accepts `idempotent init`, `in order`, and `dense`. `skip` may follow that entry, and it is a keyword only there. `dedupe` parses as a name of the list and is refused: it is not in this version. An unknown word is refused. `idempotent`, `in`, `order`, `dense`, and `dedupe` are keywords only in that entry. `in` is already the word in `let in`. `init` stays an identifier, so `def init : run Nat := 0` is a definition, and `init` remains a constructor. `def contract : run Nat := 0`, `def idempotent : run Nat := 0`, `def skip : run Nat := 0`, `def dense : run Nat := 0`, `def dedupe : run Nat := 0`, `def in : run Nat := 0`, and `def order : run Nat := 0` stay definitions. A constructor `contract : Box` is not the entry. The page is [State machines](fsm.md#an-external-contract).

A `ν` block has one destructor, `uncons`. `ν Stream (A : Type)` is checked for shape and dropped. Any other name declares a family: its binders are the indices, at least one, and the type of `uncons` must be the family applied to them in order, `→` the body ([Streams](streams.md#declared-families)).

`?` is an unsolved goal. It parses. It never checks. `mix muro.fill` replaces a `?` that is the whole body of one definition. See [Terms](language.md#holes) and [Fill](fill.md).

Not in the surface (present in the kernel AST only): annotations `{e : A}`, raw de Bruijn.

## Operator tightness (approximate)

From the Pratt parser in `lib/muro/parser.ex`:

| Construct | Binding |
| --- | --- |
| juxtaposition (app) | tightest |
| `::` | tight |
| `×` / `*` | |
| `⊎` | |
| `~` | |
| `→` / `->` | loosest among these |

## Binder quantities

```
Π (n : Nat) → …        affine (default), and the variable may be unused
Π (%0 n : Nat) → …     the same affine binder, written out
Π (%1 n : Nat) → …     affine, and the variable must be used once
Π (+ n : Nat) → …      reuse, if the type WHNFs to Data
Π (- e : IsEven n) → … erased
Π (n : (1, 0) Nat) → … grade 1 computationally, unused in the type
Π (n : (ω, 0) Nat) → … any number of run uses, on a copyable type
```

## Identity, match, rewrite

```
{plus (half n) (half n) ≡ n : Nat}

match n motive (λ x → P)
  | 0 => tz
  | suc p => ts

match u motive (λ _ → P)
  | tt => tu

match b motive (λ _ → Nat)
  | wtrue => tz
  | wfalse => ts

match o motive (λ _ → A)
  | wsome n => n
  | wnone => d

match m motive (λ _ → A)
  | nothing => d
  | just a  => a

matchEmpty e motive (λ _ → P)

rewrite eq motive (λ z → P) in t
```

`refl` checks against `{x ≡ y : A}` only when `x` and `y` convert.

## Surface quotients

`quotient` desugars in `lib/muro/quotient.ex` into walled `spec` and `evidence` definitions over `Quot` without extending the kernel AST or requiring `import "std:path.muro"`. Both forms are checked by `Muro.Check` and `Muro.Agree`. The quotient is `spec` and erased before runtime emission. Each data-emitting backend retains Form B's raw carrier `Q-raw` only when reachable from the code, live types, data declarations, protocols, or `repr`s that backend actually consumes after its own erasure:

- `quotient Q (p1 : P1) ... := Carrier / Rel` (Form A) declares `Q : spec ... := Quot Carrier Rel` together with `evidence` definitions `Q-cls`, `Q-eq`, `Q-pathIsProp`, `Q-isSet`, `Q-rec`, `Q-ind`, `Q-indPath`, `Q-map`, and `Q-map2`.
- `quotient Q (p1 : Type) ... : Type where ...` (Form B; every header parameter must have type `Type`) accepts point constructors ending in `Q p1 ...` and equation constructors ending in `{lhs ≡ rhs : Q p1 ...}` or `{lhs ≡ rhs : (_ : I) → Q p1 ...}` (inside `where`, point constructors omit the header parameters `p1 ...`; outside `where`, the generated top-level `evidence` definitions take `(-p1 : Type) ...` explicitly). It generates a raw carrier `Q-raw`, a `spec` one-step congruence relation `Q-rel`, and raw-carrier `evidence` helpers `Q-cls`, `Q-eq`, `Q-ind`, and `Q-indPath`, all internal to the defining file (`Muro.Ast.Visibility` rejects cross-file references across every declaration and AST form). Importing files use the public algebraic surface: `Q`, `Q-pathIsProp`, `Q-isSet`, lifted `evidence` point and path constructors, an algebraic set recursor `Q-rec` (one branch per point constructor and one path obligation per equation constructor, reducing by `refl` on point constructors), and algebraic path induction `Q-elimPath` (one branch per point constructor, with no raw-carrier exposure). Data-emitting backends prune unreachable `Q-raw` declarations after their own erasure via `Muro.Emit.QuotientRaw`, while Elixir and `Muro.Run.eval` never emit unused `data` declarations and retain `Q-raw` for runtime lookup.

Next: [Examples](examples.md).
