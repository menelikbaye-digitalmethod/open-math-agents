import Mathlib

/-!
# The proposed quadratic relation for level 11 modular forms

https://mathoverflow.net/questions/208017

The weights 1, 1 and 2 in the question correspond to the usual modular
weights 2, 2 and 4. In the complex graded ring for Γ₀(11), no nonzero form
of weight 4 has its square equal to a polynomial of total degree 2 in two
forms of weight 2. This rules out the relation with the stated degree.
-/

open scoped DirectSum

noncomputable section

namespace OMA.S_mo_208017

abbrev Level11Form :=
  ModularForm (CongruenceSubgroup.Gamma0 11 : Subgroup (GL (Fin 2) ℝ))

theorem main :
    ∀ (φ : Fin 2 → Level11Form 2) (C : Level11Form 4) (P : MvPolynomial (Fin 2) ℂ),
      C ≠ 0 → P.totalDegree = 2 →
        (DirectSum.of Level11Form 4 C) ^ 2 ≠
          MvPolynomial.aeval (fun i => DirectSum.of Level11Form 2 (φ i)) P := by
  sorry

end OMA.S_mo_208017
