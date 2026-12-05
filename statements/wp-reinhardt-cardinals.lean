import Mathlib

/-!
# Reinhardt cardinals

Source: https://en.wikipedia.org/wiki/Reinhardt_cardinal
Credit: @jeanfw

Question, as the source states it: "Without assuming the axiom of choice, can a
nontrivial elementary embedding V → V exist?"

Reading chosen (the source's first formulation, section "Definition"): add a new function
symbol j to the language of ZF, with axioms stating that j is an elementary embedding of
V, and Separation and Collection for all formulas involving j. The question is whether
this theory, ZF(j) with j nontrivial, is consistent. By the completeness and
Löwenheim–Skolem theorems (the language is countable) this is the existence of a
countable model, i.e. of a membership relation `E` and a map `j` on `ℕ`.

The schemes range over all formulas of the language with `j`, with parameters. This is
essential: without Separation and Collection for formulas mentioning `j`, such embeddings
exist under mild hypotheses. The axiom of choice is not assumed (Kunen's theorem refutes
the statement over ZFC). The positive form is stated; the answer is not known.
-/

namespace OMA.S_wp_reinhardt_cardinals

open FirstOrder

/-- A countable structure for set theory: a binary relation on `ℕ`. -/
abbrev Membership := ℕ → ℕ → Prop

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

inductive EmbeddingSymbol : ℕ → Type
  | j : EmbeddingSymbol 1

/-- The language of set theory: one binary relation symbol. -/
def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := MembershipSymbol

/-- The language of set theory with one extra unary function symbol `j`. -/
def embLanguage : Language where
  Functions := EmbeddingSymbol
  Relations := MembershipSymbol

abbrev setStructure (E : Membership) : setLanguage.Structure ℕ where
  funMap f _ := Empty.elim f
  RelMap r v :=
    match r with
    | .mem => E (v 0) (v 1)

abbrev embStructure (E : Membership) (j : ℕ → ℕ) : embLanguage.Structure ℕ where
  funMap f v :=
    match f with
    | .j => j (v 0)
  RelMap r v :=
    match r with
    | .mem => E (v 0) (v 1)

/-- Satisfaction of a formula of the language of set theory in `(ℕ, E)`. -/
def Satisfies (E : Membership) {n : ℕ} (φ : setLanguage.Formula (Fin n))
    (v : Fin n → ℕ) : Prop :=
  letI := setStructure E
  φ.Realize v

/-- Satisfaction of a formula of the language with `j` in `(ℕ, E, j)`. -/
def SatisfiesEmb (E : Membership) (j : ℕ → ℕ) {n : ℕ}
    (φ : embLanguage.Formula (Fin n)) (v : Fin n → ℕ) : Prop :=
  letI := embStructure E j
  φ.Realize v

section Axioms

variable (E : Membership) (j : ℕ → ℕ)

def IsEmptySet (a : ℕ) : Prop :=
  ∀ x, ¬ E x a

def IsSubset (a b : ℕ) : Prop :=
  ∀ x, E x a → E x b

def IsPair (p a b : ℕ) : Prop :=
  ∀ x, E x p ↔ x = a ∨ x = b

def IsUnion (u a : ℕ) : Prop :=
  ∀ x, E x u ↔ ∃ y, E y a ∧ E x y

def IsSuccessor (s a : ℕ) : Prop :=
  ∀ x, E x s ↔ E x a ∨ x = a

def IsInductive (a : ℕ) : Prop :=
  (∃ e, IsEmptySet E e ∧ E e a) ∧
  ∀ x, E x a → ∃ s, IsSuccessor E s x ∧ E s a

/-- Separation for every formula of the language with `j`, with parameters. -/
def SatisfiesSeparation : Prop :=
  ∀ (n : ℕ) (φ : embLanguage.Formula (Fin (n + 1))) (v : Fin n → ℕ) (a : ℕ),
    ∃ b, ∀ x, E x b ↔ E x a ∧ SatisfiesEmb E j φ (Fin.cons x v)

/-- Collection for every formula of the language with `j`, with parameters. -/
def SatisfiesCollection : Prop :=
  ∀ (n : ℕ) (φ : embLanguage.Formula (Fin (n + 2))) (v : Fin n → ℕ) (a : ℕ),
    (∀ x, E x a → ∃ y, SatisfiesEmb E j φ (Fin.cons x (Fin.cons y v))) →
    ∃ b, ∀ x, E x a → ∃ y, E y b ∧ SatisfiesEmb E j φ (Fin.cons x (Fin.cons y v))

/-- ZF without the axiom of choice, with Separation and Collection for all formulas
involving `j`: extensionality, empty set, pairing, union, power set, infinity,
foundation and the two schemes. -/
def ModelsZFWithEmbedding : Prop :=
  (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
  (∃ a, IsEmptySet E a) ∧
  (∀ a b, ∃ p, IsPair E p a b) ∧
  (∀ a, ∃ u, IsUnion E u a) ∧
  (∀ a, ∃ p, ∀ x, E x p ↔ IsSubset E x a) ∧
  (∃ a, IsInductive E a) ∧
  (∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x) ∧
  SatisfiesSeparation E j ∧ SatisfiesCollection E j

/-- `j` is an elementary embedding of the universe into itself: it preserves the truth
of every formula of the language of set theory (without `j`), with parameters. -/
def IsElementaryEmbedding : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin n)) (v : Fin n → ℕ),
    Satisfies E φ v ↔ Satisfies E φ (j ∘ v)

/-- `j` is nontrivial: it is not the identity. -/
def IsNontrivial : Prop :=
  ∃ x, j x ≠ x

end Axioms

/-- Is ZF, extended by a nontrivial elementary embedding `j : V → V` with Separation and
Collection for formulas involving `j`, consistent? Stated as the existence of a
countable model. -/
theorem main : ∃ (E : Membership) (j : ℕ → ℕ),
    ModelsZFWithEmbedding E j ∧ IsElementaryEmbedding E j ∧ IsNontrivial j := by
  sorry

end OMA.S_wp_reinhardt_cardinals
