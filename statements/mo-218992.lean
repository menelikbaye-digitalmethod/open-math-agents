import Mathlib

namespace OMA.S_mo_218992

open Filter
open scoped ENNReal Topology

theorem main :
    ∀ (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X] (p : ℝ≥0∞) (hp : 1 < p), p ≠ ⊤ →
      letI : Fact (1 ≤ p) := ⟨hp.le⟩
      (∀ T : X →L[𝕜] lp (fun _ : ℕ => 𝕜) p, IsCompactOperator T) ↔
      ∀ f : ℕ → X →L[𝕜] 𝕜,
        (∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (s : Finset ℕ),
          ∑ i ∈ s, ‖f i x‖ ^ p.toReal ≤ (C * ‖x‖) ^ p.toReal) →
        TendstoUniformlyOn (fun N x => ∑ i ∈ Finset.range N, ‖f i x‖ ^ p.toReal)
          (fun x => ∑' i, ‖f i x‖ ^ p.toReal) atTop (Metric.closedBall 0 1) := by sorry

end OMA.S_mo_218992
