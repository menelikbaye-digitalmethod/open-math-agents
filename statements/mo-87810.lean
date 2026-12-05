import Mathlib

/-! # Extension by zero and quasi-coherence
Source: https://mathoverflow.net/questions/87810
-/

namespace OMA.S_mo_87810

open scoped TensorProduct

/-- On an affine étale test object `Spec B` over `Spec R`, the extension by zero
of the structure module on `D(t)` is viewed inside the structure module.
Its sections are functions on `Spec B` whose germs vanish off the inverse
image of `D(t)`. A germ at `p` vanishes exactly if some element outside `p`
annihilates the function. -/
def zeroExtension (R : Type*) [CommRing R] (t : R)
    (B : Type*) [CommRing B] [Algebra R B] : Submodule R B where
  carrier := {b | ∀ p : Ideal B, p.IsPrime → algebraMap R B t ∈ p →
    ∃ s : B, s ∉ p ∧ s * b = 0}
  zero_mem' := by
    intro p hp ht
    exact ⟨1, fun h => hp.ne_top (Ideal.eq_top_of_isUnit_mem p h isUnit_one), mul_zero _⟩
  add_mem' := by
    intro x y hx hy p hp ht
    obtain ⟨s, hs, hsx⟩ := hx p hp ht
    obtain ⟨v, hv, hvy⟩ := hy p hp ht
    refine ⟨s * v, fun h => (hp.mem_or_mem h).elim hs hv, ?_⟩
    calc
      (s * v) * (x + y) = v * (s * x) + s * (v * y) := by ring
      _ = 0 := by simp [hsx, hvy]
  smul_mem' := by
    intro r x hx p hp ht
    obtain ⟨s, hs, hsx⟩ := hx p hp ht
    refine ⟨s, hs, ?_⟩
    rw [Algebra.smul_def, mul_left_comm, hsx, mul_zero]

/-- Extension by zero along a principal open immersion preserves quasi-coherence
for the structure module on that open, expressed by the necessary affine localization
comparison on global sections. This is the assertion to be disproved. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] (t : R), t ≠ 0 → ¬ IsUnit t →
      Nonempty ((Localization.Away t ⊗[R] zeroExtension R t R) ≃ₗ[R]
        zeroExtension R t (Localization.Away t)) := by sorry

end OMA.S_mo_87810
