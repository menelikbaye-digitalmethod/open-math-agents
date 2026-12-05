import Mathlib.ModelTheory.Semantics

/-!
# Erdős Problem 1170

Source: https://www.erdosproblems.com/1170
Credit: @Cameron-Lyons. The first-order ZFC model and ordinal definitions
are adapted from the project's statement of the open coloring axiom problem.

Consistency is expressed by a countable model, using first-order completeness
and downward Löwenheim–Skolem. Its domain is coded by the natural numbers.
All ordinals, colorings, homogeneous sets, and order isomorphisms below are
sets of the model with its own membership relation.
-/

namespace OMA.S_erdos_1170

open FirstOrder

abbrev Membership := ℕ → ℕ → Prop

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := MembershipSymbol

abbrev setStructure (E : Membership) : setLanguage.Structure ℕ where
  funMap f _ := Empty.elim f
  RelMap r v :=
    match r with
    | .mem => E (v 0) (v 1)

def Satisfies (E : Membership) {n : ℕ} (φ : setLanguage.Formula (Fin n))
    (v : Fin n → ℕ) : Prop :=
  letI := setStructure E
  φ.Realize v

section InternalSets

variable (E : Membership)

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

def IsOrderedPair (p a b : ℕ) : Prop :=
  ∃ l r, IsPair E l a a ∧ IsPair E r a b ∧ IsPair E p l r

def GraphValue (f a b : ℕ) : Prop :=
  ∃ p, E p f ∧ IsOrderedPair E p a b

/-- A function whose graph, domain and codomain are all elements of the model. -/
def IsFunction (f a b : ℕ) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ E y b ∧ IsOrderedPair E p x y) ∧
  ∀ x, E x a → ∃! y, E y b ∧ GraphValue E f x y

def HasBijection (a b : ℕ) : Prop :=
  ∃ f, IsFunction E f a b ∧
    ∀ y, E y b → ∃! x, E x a ∧ GraphValue E f x y

def SatisfiesSeparation : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) (v : Fin n → ℕ) (a : ℕ),
    ∃ b, ∀ x, E x b ↔ E x a ∧ Satisfies E φ (Fin.cons x v)

def SatisfiesReplacement : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) (v : Fin n → ℕ) (a : ℕ),
    (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y v))) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y v))

/-- ZFC, with the two schemes tested on all first-order formulas with parameters. -/
def ModelsZFC : Prop :=
  (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
  (∃ a, IsEmptySet E a) ∧
  (∀ a b, ∃ p, IsPair E p a b) ∧
  (∀ a, ∃ u, IsUnion E u a) ∧
  (∀ a, ∃ p, ∀ x, E x p ↔ IsSubset E x a) ∧
  (∃ a, IsInductive E a) ∧
  (∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x) ∧
  SatisfiesSeparation E ∧ SatisfiesReplacement E ∧
  (∀ a, (∀ x, E x a → ∃ y, E y x) →
    ∃ u f, IsUnion E u a ∧ IsFunction E f a u ∧
      ∀ x y, E x a → GraphValue E f x y → E y x)

def IsTransitiveSet (a : ℕ) : Prop :=
  ∀ x y, E x a → E y x → E y a

def IsOrdinal (a : ℕ) : Prop :=
  IsTransitiveSet E a ∧ (∀ x, E x a → IsTransitiveSet E x) ∧
    ∀ x y, E x a → E y a → x = y ∨ E x y ∨ E y x

def IsCardinal (a : ℕ) : Prop :=
  IsOrdinal E a ∧ ∀ b, E b a → ¬ HasBijection E b a

def IsOmega (a : ℕ) : Prop :=
  IsOrdinal E a ∧ IsInductive E a ∧ ∀ b, IsInductive E b → IsSubset E a b

def IsNextCardinal (a b : ℕ) : Prop :=
  IsCardinal E b ∧ E a b ∧
    ∀ c, E a c → E c b → ¬ IsCardinal E c

/-- The red class of a two-coloring of the unordered pairs of κ.
The complementary pairs form the other color class. -/
def IsRedClass (κ red : ℕ) : Prop :=
  ∀ p, E p red → ∃ x y, E x κ ∧ E y κ ∧ x ≠ y ∧ IsPair E p x y

def IsRed (red x y : ℕ) : Prop :=
  ∃ p, E p red ∧ IsPair E p x y

/-- The membership order induced on H has order type α, witnessed by a
bijection belonging to the model. -/
def HasOrderType (H α : ℕ) : Prop :=
  ∃ f, IsFunction E f α H ∧
    (∀ x, E x H → ∃! i, E i α ∧ GraphValue E f i x) ∧
    ∀ i j x y, E i α → E j α → GraphValue E f i x → GraphValue E f j y →
      (E i j ↔ E x y)

/-- The arrow relation κ → (α)²₂ inside the model. -/
def PairPartition (κ α : ℕ) : Prop :=
  ∀ red, IsRedClass E κ red →
    ∃ H, IsSubset E H κ ∧ HasOrderType E H α ∧
      ∃ color : Bool, ∀ x y, E x H → E y H → x ≠ y →
        (IsRed E red x y ↔ color = true)

end InternalSets

/-- Is it consistent with ZFC that ω₂ → (α)²₂ for every α < ω₂? -/
theorem main : ∃ E : Membership, ModelsZFC E ∧
    ∃ ω ω₁ ω₂, IsOmega E ω ∧ IsNextCardinal E ω ω₁ ∧
      IsNextCardinal E ω₁ ω₂ ∧ ∀ α, E α ω₂ → PairPartition E ω₂ α := by
  sorry

end OMA.S_erdos_1170
