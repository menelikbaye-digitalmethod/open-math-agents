import Mathlib

open scoped Topology
open Asymptotics Filter

namespace OMA.S_mo_432601

theorem main : ∀ (n k : ℕ),
    ∃ (f g : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (fun x => f x - g x) =o[𝓝 0] (fun x => ‖x‖ ^ k) ∧
      (∀ x, x ≠ 0 → f 0 < f x) ∧
      (∀ x, x ≠ 0 → g x < g 0) := by
  sorry

end OMA.S_mo_432601
