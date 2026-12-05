import Mathlib

/-! # Can a nonlinear dynamical system be rewritten in terms of constraints?
Source: https://mathoverflow.net/questions/330578
-/
namespace OMA.S_mo_330578

abbrev Plane := ℝ × ℝ
noncomputable def field (p : Plane) : Plane := (-p.1, -p.2 - p.1^2)
noncomputable def orbit (t : ℝ) (p : Plane) : Plane :=
  (Real.exp (-t) * p.1, Real.exp (-t) * (p.2 - p.1^2) + (Real.exp (-t) * p.1)^2)
noncomputable def M : Set Plane := {p | p.2 = 0}

/-- A planar counterexample with the regular line constraint `y = 0`. Even restricting initial states to the line, no evolution of a scalar parameter decoded into that line can reproduce the ambient trajectories. -/
theorem main :
  (∀ p, orbit 0 p = p) ∧
  (∀ p t, HasDerivAt (fun s => orbit s p) (field (orbit t p)) t) ∧
  (∀ p, Filter.Tendsto (fun t => orbit t p) Filter.atTop (nhds (0,0))) ∧
  (0,0) ∈ M ∧ (∀ p, field p = 0 → p ∈ M) ∧
  (∀ K : Set Plane, IsCompact K → (∀ t : ℝ, 0 ≤ t → orbit t '' K = K) → K ⊆ M) ∧
  ¬ ∃ (decode : ℝ → Plane) (init : Plane → ℝ) (evolve : ℝ → ℝ → ℝ),
    (∀ u, decode u ∈ M) ∧
    ∀ p ∈ M, ∀ t : ℝ, 0 ≤ t → decode (evolve t (init p)) = orbit t p := by sorry

end OMA.S_mo_330578
