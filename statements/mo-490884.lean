import Mathlib

/-!
# Choosing points in an affine space in general position

Source: https://mathoverflow.net/questions/490884
Credit: @datdzrgb
-/

namespace OMA.S_mo_490884

theorem main :
    ∀ (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
      (I : Type*) (p : Ideal A) (m : I → Ideal A),
      p.IsPrime → ¬ p.IsMaximal →
      (∀ i, (m i).IsMaximal ∧ p ≤ m i) →
      p = (⨅ i, m i) →
      ∃ J : Set I, p = (⨅ i : J, m i) ∧
        ∀ q : Ideal A, q.IsPrime → ¬ q.IsMaximal →
          q = (⨅ i : {i // i ∈ J ∧ q ≤ m i}, m i) → q = p := by
  sorry

end OMA.S_mo_490884
