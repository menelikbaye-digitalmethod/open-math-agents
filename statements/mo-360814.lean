import Mathlib

/-! # The Fontaine–Mazur conjecture for GL₁ over ℚ
https://mathoverflow.net/questions/360814

The question takes the finite-order times cyclotomic-power description as known.
We start from that description, writing the finite-order part on a finite Galois
extension `L`. On the finite étale scheme `Spec L`, geometric étale H⁰ is the
space of functions on the geometric points; the twist multiplies the permutation
action by the indicated power of the cyclotomic character.
-/
namespace OMA.S_mo_360814

noncomputable def cyc (p : ℕ) [Fact p.Prime] :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ℚ_[p]ˣ :=
  (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).comp
    ((cyclotomicCharacter (AlgebraicClosure ℚ) p).comp
      { toFun := AlgEquiv.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl })

theorem main : ∀ (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (η : (L ≃ₐ[ℚ] L) →* ℚ_[p]ˣ) (r : ℤ)
    (χ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* ℚ_[p]ˣ),
    (∀ g, χ g = η (g.restrictNormal L) * cyc p g ^ r) →
    ∃ f : (L →ₐ[ℚ] AlgebraicClosure ℚ) → ℚ_[p], f ≠ 0 ∧
      ∀ (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
        (x : L →ₐ[ℚ] AlgebraicClosure ℚ),
        (↑(cyc p g ^ r) : ℚ_[p]) * f (g.symm.toAlgHom.comp x) =
          (↑(χ g) : ℚ_[p]) * f x := by
  sorry

end OMA.S_mo_360814
