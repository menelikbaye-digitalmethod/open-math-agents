import Mathlib

/-!
# Can we make cryptography signature algorithm based on hardness of isomorphism?

Source: https://mathoverflow.net/questions/371362 (joro, CC BY-SA 4.0).
Credit: @tempico

The source asks whether a digital signature scheme (in a clarifying comment the
author says the main interest is a trapdoor function, usable also for encryption
like RSA) can be based on the hardness of an isomorphism problem, with security
at least NP-hard.  The cryptographic construction itself (a public function f
with secret inverse, signing a message m by f inverse of m, verification by
f applied to the signature, and computational infeasibility for an adversary)
is not given a precise mathematical form in the source: no definition of a
signature scheme, of an adversary, or of security is provided.  So that central
question is not formalized here; any formalization would have to invent these
notions and would state far more than the source does.

The crisp formal content of the source is the hardness of the concrete
isomorphism problem it proposes as the basis of such a scheme.  In the note
added 2020-09-15 the source names two candidate problems, CIRCUIT ISOMORPHISM
and FORMULA ISOMORPHISM, and quotes, for formula isomorphism, the published
claims of Bauland and Hemaspaandra (Isomorphic Implication, Theory of
Computing Systems 44 (2009), 117-139, p. 1): the formula isomorphism problem
is in Σ₂ᵖ, NP-hard, and unlikely to be Σ₂ᵖ-complete.  The first two of these
are the cited paper's claims, which the source quotes; the last the paper
itself presents as an expectation rather than as a theorem.

`main` below states exactly those first two published claims, for the formula
isomorphism problem rendered as a language over the binary alphabet: the
problem is in the second level Σ₂ᵖ of the polynomial hierarchy, and it is
NP-hard under polynomial-time many-one reductions.

Not formalized, with reasons:

* the clause that formula isomorphism is unlikely to be Σ₂ᵖ-complete: this is
  a published remark of the cited paper, quoted by the source, but the paper
  presents it as an informal expectation (a heuristic statement, not a proved
  theorem), so it is not a mathematical claim and is not formalized here;
* circuit isomorphism: the source names it as the second candidate but makes
  no precise complexity claim about it (the linked answer, MO 238743, reports
  per J. Grochow that circuit isomorphism is coNP-hard and in Σ₂ᵖ, in
  particular not known to be NP-hard), so no NP-hardness claim about circuit
  isomorphism is stated here;
* the hedged belief that Isomorphism of Polynomials has only
  graph-isomorphism-level security, and the remark that NP-hardness of
  Hamiltonian Cycle is used in zero-knowledge proofs;
* the central question about the existence of the signature scheme itself.

Formalization conventions (all standard, kept explicit because Mathlib has no
complexity classes yet):

* the machine model is the standard deterministic one-tape Turing machine
  over the tape alphabet {0, 1, blank}, with state set the natural numbers,
  initial state 0, and halting when the transition function is undefined;
  after halting, configurations are unchanged, so halting within t steps is
  expressed as being halted after exactly t steps;
* polynomial bounds are positive linear polynomials c * n ^ k + c;
* NP uses the standard verifier (certificate) definition: a language is in NP
  when some machine always halts in polynomial time on every input and
  accepts exactly the strings having a polynomially-bounded witness;
* Σ₂ᵖ uses the standard characterization by a polynomial-time predicate
  under an existential followed by a universal quantifier over
  polynomially-bounded strings;
* NP-hardness is under polynomial-time many-one reductions;
* instances are encoded as binary strings by the explicit injective
  self-delimiting encodings below (each block determines its own length, so
  the encoding is uniquely decodable, and it is straightforwardly computable
  and decodable in polynomial time);
* an instance of the formula isomorphism problem is the pair of formulas
  alone: its variable set is the set of variables occurring in the two
  formulas (the standard convention), not a separate component of the input.
  The variable set is thus determined by the instance, and its size is at
  most the number of variable occurrences and hence at most the input length.
  This bound is what makes the Σ₂ᵖ-membership claim provable as stated: a
  permutation of the occurring variables can be described by listing the
  image of each occurring variable, every occurring index has a binary
  representation of length at most the input length, and the number of
  occurring variables is at most the input length, so such a description has
  length at most quadratic in the input length, a polynomial bound of the
  kind a Σ₂ᵖ witness must satisfy.

These classes and notions are invariant, up to polynomial simulation, under
the usual changes of the model of computation, so the choice of the one-tape
model does not affect the claims.
-/

namespace OMA.S_mo_371362

/-! ## A standard one-tape Turing machine model -/

/-- Tape symbols: the two bits and the blank. -/
inductive Sym
  | zero | one | blank

/-- Head movement directions. -/
inductive Dir
  | L | R

def symBit : Sym → Bool
  | Sym.zero => false
  | Sym.one => true
  | Sym.blank => false

def symOf : Bool → Sym
  | false => Sym.zero
  | true => Sym.one

/-- True exactly on nonblank symbols. -/
def nonBlank : Sym → Bool
  | Sym.blank => false
  | Sym.zero => true
  | Sym.one => true

def symsOf : List Bool → List Sym := List.map symOf
def bitsOf : List Sym → List Bool := List.map symBit

/-- A machine configuration: state, tape contents left of the head (stored
reversed), the symbol under the head, and the tape contents to the right. -/
structure Cfg where
  st : ℕ
  left : List Sym
  head : Sym
  right : List Sym

/-- A deterministic one-tape Turing machine: a transition function from state
and read symbol to a next state, a written symbol, and a move; no transition
means halting.  The initial state is 0. -/
structure TM where
  trans : ℕ → Sym → Option (ℕ × Sym × Dir)

/-- One step of a machine; a halted configuration is a fixed point. -/
def step (M : TM) (c : Cfg) : Cfg :=
  match M.trans c.st c.head with
  | none => c
  | some (q, s, Dir.L) =>
    match c.left with
    | [] => { st := q, left := [], head := Sym.blank, right := s :: c.right }
    | a :: l => { st := q, left := l, head := a, right := s :: c.right }
  | some (q, s, Dir.R) =>
    match c.right with
    | [] => { st := q, left := s :: c.left, head := Sym.blank, right := [] }
    | b :: r => { st := q, left := s :: c.left, head := b, right := r }

/-- Running a machine for a given number of steps from a configuration. -/
def run (M : TM) : ℕ → Cfg → Cfg
  | 0, c => c
  | n + 1, c => run M n (step M c)

/-- The machine has halted in this configuration.  Since a halted
configuration is a fixed point of `step`, `halted M (run M t c)` says that the
machine halts within t steps. -/
def halted (M : TM) (c : Cfg) : Prop := M.trans c.st c.head = none

/-- Initial configuration: state 0, the head on the first symbol of the input
(or on the blank square for the empty input), the rest of the input to the
right, blank tape everywhere else. -/
def initCfg : List Sym → Cfg
  | [] => { st := 0, left := [], head := Sym.blank, right := [] }
  | s :: r => { st := 0, left := [], head := s, right := r }

/-- Output convention: on halting, the output is the maximal prefix of nonblank
squares from the head position rightwards, read as bits. -/
def outBits (c : Cfg) : List Bool :=
  bitsOf ((c.head :: c.right).takeWhile nonBlank)

/-- Acceptance convention for verifiers: the output is the single bit true. -/
def accepts (c : Cfg) : Prop := outBits c = [true]

/-- The verifier input for a string x and a witness w: x, then a blank
separator, then w. -/
def pairTape (x w : List Bool) : List Sym :=
  symsOf x ++ [Sym.blank] ++ symsOf w

/-- The predicate input for strings x, y, z: x, blank, y, blank, z. -/
def tripleTape (x y z : List Bool) : List Sym :=
  symsOf x ++ [Sym.blank] ++ symsOf y ++ [Sym.blank] ++ symsOf z

/-! ## The classes NP and Σ₂ᵖ, and NP-hardness -/

/-- The class NP, in the standard verifier (certificate) form: a language L of
binary strings is in NP when there is a machine M and constants c, k, d, e
such that M always halts within c * n ^ k + c steps on every input x with
witness w (n = |x| + |w| + 1 the length of the tape contents), and a string x
belongs to L exactly when some witness w of length at most d * |x| ^ e + d is
accepted. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (c k d e : ℕ) (M : TM),
    (∀ x w : List Bool,
      halted M (run M (c * (x.length + 1 + w.length) ^ k + c) (initCfg (pairTape x w)))) ∧
    (∀ x : List Bool,
      x ∈ L ↔ ∃ w : List Bool,
        w.length ≤ d * x.length ^ e + d ∧
        accepts (run M (c * (x.length + 1 + w.length) ^ k + c) (initCfg (pairTape x w))))

/-- The second level Σ₂ᵖ of the polynomial hierarchy, in its standard
characterization by a polynomial-time predicate under an existential followed
by a universal quantifier: a language L of binary strings is in Σ₂ᵖ when there
is a machine M and constants c, k, d, e, f, g such that M always halts within
c * n ^ k + c steps on every input x, y, z (n = |x| + |y| + |z| + 2), and a
string x belongs to L exactly when there is a string y of length at most
d * |x| ^ e + d such that every string z of length at most f * |x| ^ g + f is
accepted. -/
def InSigma2P (L : Set (List Bool)) : Prop :=
  ∃ (c k d e f g : ℕ) (M : TM),
    (∀ x y z : List Bool,
      halted M (run M (c * (x.length + 1 + y.length + 1 + z.length) ^ k + c)
        (initCfg (tripleTape x y z)))) ∧
    (∀ x : List Bool,
      x ∈ L ↔ ∃ y : List Bool,
        y.length ≤ d * x.length ^ e + d ∧
        ∀ z : List Bool, z.length ≤ f * x.length ^ g + f →
          accepts (run M (c * (x.length + 1 + y.length + 1 + z.length) ^ k + c)
            (initCfg (tripleTape x y z))))

/-- Polynomial-time many-one reduction from L to K: a machine M and
constants c, k such that on every input x the machine halts within
c * |x| ^ k + c steps, and, writing f for the function it computes, membership
of x in L is equivalent to membership of f x in K. -/
def polyRed (L K : Set (List Bool)) : Prop :=
  ∃ (c k : ℕ) (M : TM),
    (∀ x : List Bool,
      halted M (run M (c * x.length ^ k + c) (initCfg (symsOf x)))) ∧
    (∀ x : List Bool,
      x ∈ L ↔ outBits (run M (c * x.length ^ k + c) (initCfg (symsOf x))) ∈ K)

/-- NP-hardness: every language in NP reduces to K by a polynomial-time
many-one reduction. -/
def NPHard (K : Set (List Bool)) : Prop :=
  ∀ L : Set (List Bool), InNP L → polyRed L K

/-! ## Boolean formulas and formula isomorphism -/

/-- Boolean formulas over the variables x 0, x 1, x 2, ..., built with
negation, conjunction, and disjunction. -/
inductive Formula
  | fvar (i : ℕ)
  | fneg (φ : Formula)
  | fand (φ ψ : Formula)
  | forl (φ ψ : Formula)

/-- The Boolean function computed by a formula. -/
def Formula.eval : Formula → (ℕ → Bool) → Bool
  | Formula.fvar i, x => x i
  | Formula.fneg φ, x => !Formula.eval φ x
  | Formula.fand φ ψ, x => Formula.eval φ x && Formula.eval ψ x
  | Formula.forl φ ψ, x => Formula.eval φ x || Formula.eval ψ x

/-- The set of variables occurring in a formula. -/
def Formula.occ : Formula → Finset ℕ
  | Formula.fvar i => ({i} : Finset ℕ)
  | Formula.fneg φ => Formula.occ φ
  | Formula.fand φ ψ => Formula.occ φ ∪ Formula.occ ψ
  | Formula.forl φ ψ => Formula.occ φ ∪ Formula.occ ψ

/-- The variable set of an instance: the variables occurring in either of the
two formulas. -/
def isoVars (F1 F2 : Formula) : Finset ℕ := Formula.occ F1 ∪ Formula.occ F2

/-- The assignment obtained from x by permuting the variables of the set us
according to pi: a variable i of the set receives the value x (pi i), and a
variable outside the set is left unchanged.  Since pi ranges over the whole
symmetric group on us, replacing pi by its inverse permutes in the opposite
direction and yields an equivalent existence statement. -/
def permAssign (us : Finset ℕ) (pi : {i // i ∈ us} ≃ {i // i ∈ us}) (x : ℕ → Bool) : ℕ → Bool :=
  fun i => if h : i ∈ us then x ((pi ⟨i, h⟩) : ℕ) else x i

/-- Formula isomorphism, the standard notion: two formulas are isomorphic
when some permutation of the variables occurring in them makes them
equivalent, that is, there is pi in the symmetric group on the occurring
variables such that F1 and F2 with its variables permuted by pi compute the
same function. -/
def formulaIso (F1 F2 : Formula) : Prop :=
  ∃ pi : {i // i ∈ isoVars F1 F2} ≃ {i // i ∈ isoVars F1 F2},
    ∀ x : ℕ → Bool,
      Formula.eval F1 x = Formula.eval F2 (permAssign _ pi x)

/-! ## The problem as a language over the binary alphabet -/

/-- Standard binary representation of a natural number, most significant bit
first; for n ≥ 1 it starts with the bit true. -/
def natBits (n : ℕ) : List Bool :=
  match n with
  | 0 => []
  | n + 1 => natBits ((n + 1) / 2) ++ [(n + 1) % 2 == 1]
termination_by n
decreasing_by omega

/-- Self-delimiting binary encoding of a natural number: as many bits false
as the binary representation has bits, then a bit true, then the binary
representation.  Each block below is self-delimiting, so every encoding
determines its own parse and is injective. -/
def encNat (n : ℕ) : List Bool :=
  List.replicate (natBits n).length false ++ true :: natBits n

/-- Encoding of a formula: a two-bit constructor tag followed by the
encodings of the immediate subformulas (and, for variables, by the encoding
of the index). -/
def encFormula : Formula → List Bool
  | Formula.fvar i => false :: false :: encNat i
  | Formula.fneg φ => false :: true :: encFormula φ
  | Formula.fand φ ψ => true :: false :: (encFormula φ ++ encFormula ψ)
  | Formula.forl φ ψ => true :: true :: (encFormula φ ++ encFormula ψ)

/-- Encoding of an instance of the formula isomorphism problem: the two
formulas.  The variable set of the instance is determined by the formulas
themselves, so no separate variable count is encoded, and the number of
variables is bounded by the input length. -/
def encIsoInst (F1 F2 : Formula) : List Bool :=
  encFormula F1 ++ encFormula F2

/-- The formula isomorphism problem as a language over the binary alphabet:
the set of (encodings of) instances in which the two formulas are isomorphic.
Strings that are not the encoding of any instance do not belong to the
language. -/
def formulaIsoLang : Set (List Bool) :=
  {s | ∃ F1 F2 : Formula, encIsoInst F1 F2 = s ∧ formulaIso F1 F2}

/-- The two crisp claims of Bauland and Hemaspaandra that the source quotes for
the formula isomorphism problem: it is in the second level Σ₂ᵖ of the
polynomial hierarchy, and it is NP-hard.  The remaining clause of the
quotation, that the problem is unlikely to be Σ₂ᵖ-complete, is a published
remark of the cited paper, but an expectation rather than a theorem, and so is
not formalized. -/
theorem main : InSigma2P formulaIsoLang ∧ NPHard formulaIsoLang := by
  sorry

end OMA.S_mo_371362
