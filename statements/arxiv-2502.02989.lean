import Mathlib

/-!
# Scaling the interior Minkowski sausage

Anna Rozanova-Pierrat, Alexander Teplyaev, Steffen Winter, and Martina Zähle,
*Fractal curvatures and short-time asymptotics of heat content*, Proposition 1.
https://arxiv.org/abs/2502.02989

For a bounded domain whose boundary has positive finite relative Minkowski
content, scaling the sausage width by z scales its leading volume by z to the
power n minus d.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace OMA.S_arxiv_2502_02989

noncomputable def sausageVolume {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : ℝ :=
  (volume {x | x ∈ Ω ∧ Metric.infDist x (frontier Ω) < r}).toReal

theorem main : ∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {d z M : ℝ},
    IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    (n : ℝ) - 1 ≤ d → d < n → 0 < z → 0 < M →
    Tendsto (fun r : ℝ => sausageVolume Ω r / r ^ ((n : ℝ) - d))
      (𝓝[>] 0) (𝓝 M) →
    (fun r => sausageVolume Ω (z * r) - z ^ ((n : ℝ) - d) * sausageVolume Ω r)
      =o[𝓝[>] 0] (fun r => r ^ ((n : ℝ) - d)) := by
  sorry

end OMA.S_arxiv_2502_02989
