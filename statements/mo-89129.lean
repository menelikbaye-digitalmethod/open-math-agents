import Mathlib

/-!
# Connected weighted minimum regions on the closed unit disk
Identify the real plane with the complex plane. Quasiconvexity of every pairwise
difference is sufficient for all the regions to be connected whenever nonempty.
In fact it is necessary and sufficient for all the regions to be convex.

Source: https://mathoverflow.net/questions/89129
-/

namespace OMA.S_mo_89129

def disk : Set ℂ := Metric.closedBall 0 1

def region {n : ℕ} (f : Fin n → ℂ → ℝ) (a : Fin n → ℝ) (i : Fin n) : Set ℂ :=
  {x ∈ disk | ∀ j, f i x + a i ≤ f j x + a j}

theorem main : ∀ (n : ℕ) (f : Fin n → ℂ → ℝ), (∀ i, ContinuousOn (f i) disk) →
    (∀ i x, x ∈ disk → 0 ≤ f i x) →
    ((∀ i j, QuasiconvexOn ℝ disk (fun x => f i x - f j x)) ↔
      (∀ a i, Convex ℝ (region f a i))) ∧
    ((∀ i j, QuasiconvexOn ℝ disk (fun x => f i x - f j x)) →
      ∀ a i, (region f a i).Nonempty → IsConnected (region f a i)) := by sorry

end OMA.S_mo_89129
