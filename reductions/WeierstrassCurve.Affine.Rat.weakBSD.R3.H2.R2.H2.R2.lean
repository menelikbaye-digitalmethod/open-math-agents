import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2
-- Credit: @hafidh561

/-!
# Splitting the residual analytic step into the two classical BSD inputs

The target combines two standard theorems, both absent from the pinned Mathlib.

`H1` is the rank-zero direction of Coates--Wiles (1977, DOI 10.1007/BF01402975) for the CM
curve `y^2 = x^3 - n^2 x`: a meromorphic continuation whose order at `s = 1` is zero has
only torsion rational points.

`H2` is the classical Fermat descent direction for congruent numbers: a primitive integer
solution of `r s (r - s) (r + s) = n w^2` exhibits a rational point of infinite order on
the same twist.

The two inputs are independent: the first is analytic (central nonvanishing implies rank
zero), the second is arithmetic (a triangle implies positive rank).  Their composition
closes the step.  Neither statement mentions the target, the other hypothesis, or `main`.
-/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2

/-- Coates--Wiles rank zero for the congruent-number twists. -/
def H1 : Prop :=
  ∀ (n : ℕ) (v : VariableChange ℚ) (L : ℂ → ℂ), Squarefree n →
    HasseWeil.HasMeromorphicContinuation
      (v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)) L →
    meromorphicOrderAt L 1 = 0 →
    ∀ P : ((v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)).toAffine).Point,
      IsOfFinAddOrder P

/-- Fermat's descent: a primitive quartic solution gives a point of infinite order. -/
def H2 : Prop :=
  ∀ (n : ℕ) (v : VariableChange ℚ), Squarefree n →
    (∃ r s w : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      r * s * (r - s) * (r + s) = (n : ℤ) * w ^ 2) →
    ∃ P : ((v • (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ)).toAffine).Point,
      ¬ IsOfFinAddOrder P

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2.H2 := by
  intro h1 h2 n v L hn hout
  dsimp only
  intro hL hz r s w hs hsr hc ho heq
  obtain ⟨P, hP⟩ := h2 n v hn ⟨r, s, w, hs, hsr, hc, ho, heq⟩
  exact hP (h1 n v L hn hL hz P)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2
