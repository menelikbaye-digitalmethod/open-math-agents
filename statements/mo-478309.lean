import Mathlib
/-! # Uniform radius for parallel translates of geodesics
https://mathoverflow.net/questions/478309

Compact-parameter formulation: A parametrizes the unit initial data above K;
B parametrizes closed unit disk directions in a bundle chart. F records the
parallel path for the displacement s times the disk vector, in the metrized
smooth path space P. The second conclusion is local in the initial data.
-/
namespace OMA.S_mo_478309
open Set Topology
 theorem main : ∀ {A B P : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] [PseudoMetricSpace P]
    (F : A × B × ℝ → P) (g : A → P), Continuous F → Continuous g →
    (∀ a b, F (a,b,0) = g a) → ∀ η : ℝ, 0 < η →
    (∃ ε : ℝ, 0 < ε ∧ ∀ a b s, |s| ≤ ε → dist (F (a,b,s)) (g a) < η) ∧
    (∀ a : A, ∀ r : ℝ, 0 < r →
      (∀ b s, |s| ≤ r → dist (F (a,b,s)) (g a) < η) →
      ∀ᶠ a' in 𝓝 a, ∀ b s, |s| ≤ r/2 → dist (F (a',b,s)) (g a') < η) := by sorry
end OMA.S_mo_478309
