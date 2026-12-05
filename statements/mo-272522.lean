import Mathlib

/-! # Factorization in the Omnific Integers
https://mathoverflow.net/questions/272522

In Mathlib's well-ordered-support convention, exponents are negated relative to Conway normal form. We work uniformly in the ordered additive group of exponents. -/
namespace OMA.S_mo_272522

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

def Om (x : HahnSeries G ℝ) : Prop :=
  (∀ a, 0 < a → x.coeff a = 0) ∧ ∃ n : ℤ, x.coeff 0 = n

def OmUnit (x : HahnSeries G ℝ) : Prop := Om x ∧ ∃ y, Om y ∧ x * y = 1

def OmIrred (x : HahnSeries G ℝ) : Prop := Om x ∧ ¬ OmUnit x ∧
  ∀ a b, Om a → Om b → x = a*b → OmUnit a ∨ OmUnit b

/-- Even allowing an arbitrary unit and irreducible (not necessarily prime) factors, no infinite monomial has a factorization. -/
theorem main : ∀ (G : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (g : G), g < 0 → ¬ ∃ (u : HahnSeries G ℝ) (L : List (HahnSeries G ℝ)),
    OmUnit u ∧ (∀ x ∈ L, OmIrred x) ∧ u * L.prod = HahnSeries.single g 1 := by sorry

end OMA.S_mo_272522
