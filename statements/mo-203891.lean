import Mathlib

/-! # Do J-holomorphic curves "very nearly" fail to be an immersion near the bubbling points?
https://mathoverflow.net/questions/203891
-/
namespace OMA.S_mo_203891

/-- Fubini–Study squared stretch of a homogeneous lift, in the affine domain coordinate.
The target uses the squared norm of the exterior product with the derivative;
the inverse source metric contributes the first factor. -/
noncomputable def stretch (x y z : ℂ → ℂ) (s : ℂ) : ℝ :=
  (1 + ‖s‖^2)^2 * (‖x s * deriv y s - y s * deriv x s‖^2 +
    ‖x s * deriv z s - z s * deriv x s‖^2 + ‖y s * deriv z s - z s * deriv y s‖^2) /
    (‖x s‖^2 + ‖y s‖^2 + ‖z s‖^2)^2

theorem main : ∀ s t : ℂ, ‖s‖ ≤ 1 → ‖t‖ ≤ 1 → t ≠ 0 →
  (1/9 : ℝ) ≤ stretch (fun w => w^2) (fun _ => t) id s := by sorry
end OMA.S_mo_203891
