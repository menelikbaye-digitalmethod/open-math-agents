import Mathlib

/-!
# Images of convex combinations of two gradients

Source: https://mathoverflow.net/questions/460281 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

On ℝᵈ we use the usual coordinate gradient: its i-th entry is the derivative
along the i-th coordinate line. Smoothness on the compact set is expressed by
a smooth ambient extension, and convexity is imposed on the specified set.
-/

namespace OMA.S_mo_460281

open Set
open scoped ContDiff

abbrev Space (d : ℕ) := Fin d → ℝ

noncomputable def grad {d : ℕ} (u : Space d → ℝ) (x : Space d) : Space d :=
  fun i => deriv (fun t => u (Function.update x i t)) (x i)

theorem main : ∀ (d : ℕ) (C D : Set (Space d)) (u v : Space d → ℝ),
    IsCompact C → Convex ℝ C → ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
    ConvexOn ℝ C u → ConvexOn ℝ C v → grad u '' C = D → grad v '' C = D →
    Convex ℝ D → ∀ weight ∈ Ioo (0:ℝ) 1,
      (fun x => (1-weight) • grad u x + weight • grad v x) '' C = D := by
  sorry

end OMA.S_mo_460281
