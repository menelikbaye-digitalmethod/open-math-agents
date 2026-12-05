import Mathlib
/-! # Solutions to Δu ≥ u²
https://mathoverflow.net/questions/314092

Test the proposed implication on global warped plane metrics dx² + a(x)²dy².
Hopf–Rinow completeness is expressed by boundedness in coordinates of the
endpoints reachable from the origin in bounded time with speed at most one
(equivalently, relative compactness of intrinsic balls).
-/
namespace OMA.S_mo_314092
open Set
 def CompleteWarp (a : ℝ → ℝ) : Prop := ∀ R : ℝ, 0 < R → ∃ B : ℝ, ∀ (x y : ℝ → ℝ) (t : ℝ), t ∈ Icc 0 R → x 0 = 0 → y 0 = 0 → ContDiff ℝ 1 x → ContDiff ℝ 1 y → (∀ s ∈ Icc 0 t, (deriv x s)^2 + (a (x s) * deriv y s)^2 ≤ 1) → |x t| ≤ B ∧ |y t| ≤ B
noncomputable def lap (a : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s => a s * deriv (fun z => u (z,y)) s) x / a x + deriv (deriv (fun z => u (x,z))) y / (a x)^2
theorem main : ∀ (a : ℝ → ℝ), ContDiff ℝ ⊤ a → (∀ x, 0 < a x) → CompleteWarp a → ∀ u : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ u → (∀ p, 0 ≤ u p) → (∀ x y, (u (x,y))^2 ≤ lap a u x y) → ∀ p, u p = 0 := by sorry
end OMA.S_mo_314092
