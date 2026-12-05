import Mathlib

/-!
# The extension of the 3-adic numbers by a 13th root of 3^5

Source: https://mathoverflow.net/questions/432708
Credit: @t1c1

The asker takes K = ℚ_p(a) with a = p^((p^2+1)/(p^3-1)). In the worked case p = 3, where
[K : ℚ_3] = (p^3 - 1)/2 = 13, the asker states that this factor corresponds to a cyclic
extension with Galois group Z_13, and so lists only abelian groups as the possible Galois group
of the splitting field. `main` states the claim about K for p = 3.
Conventions: the exponent (p^2+1)/(p^3-1) = 10/26 is 5/13 in lowest terms, so a is a root of
a^13 = 3^5 in an algebraic closure of ℚ_[3] (all such roots are conjugate); K is the
intermediate field ℚ_[3]⟮a⟯; a cyclic Galois extension means `IsGalois` together with a cyclic
group of ℚ_[3]-algebra automorphisms of K.
-/

namespace OMA.S_mo_432708

open IntermediateField

theorem main : ∀ a : AlgebraicClosure ℚ_[3], a ^ 13 = 3 ^ 5 →
    IsGalois ℚ_[3] ℚ_[3]⟮a⟯ ∧ IsCyclic (ℚ_[3]⟮a⟯ ≃ₐ[ℚ_[3]] ℚ_[3]⟮a⟯) := by
  sorry

end OMA.S_mo_432708
