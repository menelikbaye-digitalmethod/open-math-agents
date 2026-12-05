import Mathlib

/-!
# MathOverflow 386465

Source: https://mathoverflow.net/questions/386465

Let `p, q ∈ ℂ[x,y]` have constant nonzero Jacobian, and write
`p = s₁ + k₁`, `q = s₂ + k₂` for the symmetric and skew-symmetric parts
with respect to the involution `β : (x,y) ↦ (x,-y)`.
Is the inclusion `ℂ[s₁, k₁, s₂, k₂] ⊆ ℂ[x,y]` flat?
-/

open MvPolynomial

namespace OMA.S_mo_386465

/-- The involution of `ℂ[x,y]` sending `y` to `-y`. -/
noncomputable def beta :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval (fun i => if i = 0 then X 0 else -X 1)

/-- The Jacobian `p_x q_y - p_y q_x`. -/
noncomputable def jacobian (p q : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q

theorem main :
    ∀ (p q : MvPolynomial (Fin 2) ℂ),
      (∃ c : ℂ, c ≠ 0 ∧ jacobian p q = C c) →
        let s1 := (2 : ℂ)⁻¹ • (p + beta p)
        let k1 := (2 : ℂ)⁻¹ • (p - beta p)
        let s2 := (2 : ℂ)⁻¹ • (q + beta q)
        let k2 := (2 : ℂ)⁻¹ • (q - beta q)
        Module.Flat (↥(Algebra.adjoin ℂ ({s1, k1, s2, k2} : Set (MvPolynomial (Fin 2) ℂ))))
          (MvPolynomial (Fin 2) ℂ) := by
  sorry

end OMA.S_mo_386465
