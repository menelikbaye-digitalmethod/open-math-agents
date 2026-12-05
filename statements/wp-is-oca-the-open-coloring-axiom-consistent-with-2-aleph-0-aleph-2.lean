import Mathlib

namespace OMA.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2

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

def HasInjection (a b : ℕ) : Prop :=
  ∃ f, IsFunction E f a b ∧
    ∀ x y z, GraphValue E f x z → GraphValue E f y z → x = y

def IsNextCardinal (a b : ℕ) : Prop :=
  IsCardinal E b ∧ E a b ∧
    ∀ c, E a c → E c b → ¬ IsCardinal E c

/-- The internal reals are subsets of the internal natural numbers. Agreement
below an internal natural number describes a basic Cantor neighborhood. -/
def SamePrefix (n x y : ℕ) : Prop :=
  ∀ k, E k n → (E k x ↔ E k y)

/-- An internal open symmetric relation on distinct pairs in X. -/
def IsOpenGraph (omega X G : ℕ) : Prop :=
  (∀ p, E p G → ∃ x y, E x X ∧ E y X ∧ x ≠ y ∧ IsOrderedPair E p x y) ∧
  (∀ x y, GraphValue E G x y → GraphValue E G y x) ∧
  ∀ x y, GraphValue E G x y →
    ∃ n, E n omega ∧
      ∀ u v, E u X → E v X → u ≠ v →
        SamePrefix E n x u → SamePrefix E n y v → GraphValue E G u v

/-- Todorcevic's dichotomy for all sets of reals in a model of ZFC. -/
def ModelsOpenColoring (omega reals : ℕ) : Prop :=
  ∀ X G, IsSubset E X reals → IsOpenGraph E omega X G →
    (∃ U, IsSubset E U X ∧ ¬ HasInjection E U omega ∧
      ∀ x y, E x U → E y U → x ≠ y → GraphValue E G x y) ∨
    (∃ c, IsFunction E c X omega ∧
      ∀ x y k, GraphValue E c x k → GraphValue E c y k → ¬ GraphValue E G x y)

def ModelsLargeContinuumOpenColoring : Prop :=
  ∃ omega alephOne alephTwo reals : ℕ, IsOmega E omega ∧
    IsNextCardinal E omega alephOne ∧ IsNextCardinal E alephOne alephTwo ∧
    (∀ a, E a reals ↔ IsSubset E a omega) ∧
    ¬ HasInjection E reals alephTwo ∧ ModelsOpenColoring E omega reals

end InternalSets

/-- The consistency question for the full Todorcevic Open Coloring principle
with continuum strictly larger than the second uncountable cardinal. -/
theorem main : ∃ E : Membership, ModelsZFC E ∧ ModelsLargeContinuumOpenColoring E := by
  sorry

end OMA.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2
