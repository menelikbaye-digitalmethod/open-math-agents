import Mathlib

namespace OMA.S_wp_consistency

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

def SmallerThan (a κ : ℕ) : Prop :=
  ∃ b, E b κ ∧ HasBijection E b a

def IsSmallPowerset (S κ target : ℕ) : Prop :=
  ∀ x, E x S ↔ IsSubset E x target ∧ SmallerThan E x κ

/-- A proper internal ultrafilter closed under the internally small intersections. -/
def IsCompleteUltrafilter (U S κ : ℕ) : Prop :=
  E S U ∧
  (∀ e, IsEmptySet E e → ¬ E e U) ∧
  (∀ A, E A U → IsSubset E A S) ∧
  (∀ A B, E A U → IsSubset E A B → IsSubset E B S → E B U) ∧
  (∀ A, IsSubset E A S → E A U ∨
    ∃ B, E B U ∧ ∀ x, E x B ↔ E x S ∧ ¬ E x A) ∧
  (∀ F, IsSubset E F U → SmallerThan E F κ →
    ∃ A, E A U ∧ ∀ x, E x A ↔ E x S ∧ ∀ B, E B F → E x B)

def IsFine (U S target : ℕ) : Prop :=
  ∀ a, E a target → ∃ A, E A U ∧ ∀ x, E x A ↔ E x S ∧ E a x

/-- Normality is closure under diagonal intersections of internal families. -/
def IsNormal (U S target : ℕ) : Prop :=
  ∀ f, IsFunction E f target U →
    ∃ A, E A U ∧ ∀ x, E x A ↔ E x S ∧
      ∀ a B, E a x → GraphValue E f a B → E x B

def HasLargeCardinal (requireNormal : Bool) : Prop :=
  ∃ κ omega, IsCardinal E κ ∧ IsOmega E omega ∧ E omega κ ∧
    ∀ target, IsCardinal E target → (κ = target ∨ E κ target) →
      ∃ S U, IsSmallPowerset E S κ target ∧ IsCompleteUltrafilter E U S κ ∧
        IsFine E U S target ∧ (requireNormal = true → IsNormal E U S target)

end InternalSets

/-- A countable model of the theory witnesses consistency by first-order completeness. -/
def HasModel (requireNormal : Bool) : Prop :=
  ∃ E : Membership, ModelsZFC E ∧ HasLargeCardinal E requireNormal

/-- The consistency of a strongly compact cardinal implies that of a supercompact cardinal. -/
theorem main : HasModel false → HasModel true := by
  sorry

end OMA.S_wp_consistency
