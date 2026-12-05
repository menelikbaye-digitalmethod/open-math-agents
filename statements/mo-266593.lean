import Mathlib

/-!
# Specialization Theorem for function fields
Source: https://mathoverflow.net/questions/266593

Unconditional injectivity at good reduction is false. We express a collision
using two integral affine sections: specialization on these points is just
evaluation of their coordinates. The base field is itself a function field.
-/
namespace OMA.S_mo_266593
open WeierstrassCurve
noncomputable section
abbrev K := RatFunc ℚ
abbrev R := Polynomial K
abbrev F := RatFunc K
abbrev gen : R →+* F := algebraMap R F
noncomputable abbrev sp : R →+* K := Polynomial.evalRingHom 0

/-- There is a good specialization from `ℚ(u)(t)` to `ℚ(u)` identifying two
distinct points of the generic Mordell–Weil group. -/
theorem main : ∃ (W : WeierstrassCurve.Affine R) (x y x' y' : R),
    (W.map gen).Δ ≠ 0 ∧ (W.map sp).Δ ≠ 0 ∧
    ∃ (h : (W.map gen).Nonsingular (gen x) (gen y))
      (h' : (W.map gen).Nonsingular (gen x') (gen y'))
      (k : (W.map sp).Nonsingular (sp x) (sp y))
      (k' : (W.map sp).Nonsingular (sp x') (sp y')),
      Affine.Point.some _ _ h ≠ Affine.Point.some _ _ h' ∧
      Affine.Point.some _ _ k = Affine.Point.some _ _ k' := by sorry
end
end OMA.S_mo_266593
