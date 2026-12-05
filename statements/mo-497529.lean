import Mathlib

open scoped Pointwise

namespace OMA.S_mo_497529

/--
Let a finite group G act on the right on the complex polynomial ring by linear
substitutions, and suppose a nonzero polynomial f transforms under a subgroup H
according to a degree-one character χ of H. For any set of representatives t_i of
the right H-cosets let F = ∏ i, f^{t_i}. The question asks whether the scalar T(g)
with F^g = T(g) F always equals the transfer ∏ i, χ(t_i g t_{i^g}^{-1}).
The given G-action extends its restriction to H. In Lean the t_i are the inverses
of the representatives in a left transversal, which range over all right transversals.

The question asks, “does it always happen that $T(g) = \tau(g)$ for all $g \in G$?”
Source: https://mathoverflow.net/questions/497529
-/
theorem main :
    ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (n : ℕ)
      (ρ : Gᵐᵒᵖ →* (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
      (χ : H →* ℂˣ) (f : MvPolynomial (Fin n) ℂ),
      (∀ g i, (ρ (MulOpposite.op g) (MvPolynomial.X i)).IsHomogeneous 1) →
      f ≠ 0 →
      (∀ h : H, ρ (MulOpposite.op (h : G)) f = (χ h : ℂ) • f) →
      ∀ (T : H.LeftTransversal) (g : G) (c : ℂˣ),
        let _ := H.fintypeQuotientOfFiniteIndex
        let F := ∏ q : G ⧸ H, ρ (MulOpposite.op (T.2.leftQuotientEquiv q : G)⁻¹) f
        ρ (MulOpposite.op g) F = (c : ℂ) • F ↔ c = MonoidHom.transfer χ g := by
  sorry

end OMA.S_mo_497529
