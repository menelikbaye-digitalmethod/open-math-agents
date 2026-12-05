import Mathlib
/-! # Codimension k homeomorphism extensions
https://mathoverflow.net/questions/172584

A countable dense correspondence criterion. Use rational coordinate points on the source;
only their images, not a map of the continuum, are quantified over in the test.
-/
namespace OMA.S_mo_172584
open Filter Topology
abbrev Space (m : ℕ) := Fin m → ℝ
abbrev Qpts (m : ℕ) := Fin m → ℚ
def inc {m : ℕ} (q : Qpts m) : Space m := fun i => q i

theorem main : ∀ (n k : ℕ) (D : Set (Space (n+k))), IsCompact D →
    ∀ [ChartedSpace (Space n) D] (f : D ≃ₜ D),
    (∃ g : Space (n+k) ≃ₜ Space (n+k), ∀ x : D, g x = (f x : Space (n+k))) ↔
    ∃ b : Qpts (n+k) → Space (n+k), DenseRange b ∧
      (∀ x : Space (n+k), ∃ y, Tendsto b (comap inc (𝓝 x)) (𝓝 y)) ∧
      (∀ y : Space (n+k), ∃ x, Tendsto inc (comap b (𝓝 y)) (𝓝 x)) ∧
      (∀ x : D, Tendsto b (comap inc (𝓝 (x : Space (n+k)))) (𝓝 (f x : Space (n+k)))) := by sorry
end OMA.S_mo_172584
