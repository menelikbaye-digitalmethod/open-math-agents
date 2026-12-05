import Mathlib

namespace OMA.S_mo_222046

open Filter Topology

/-- MathOverflow 222046, "Notion of convergence on a dense subset"
https://mathoverflow.net/questions/222046

For functions on `X = ℝ` define `fₙ →' f` iff there is a dense set `D ⊆ ℝ` with `fₙ(x) → f(x)`
for all `x ∈ D`. The asker checks the limit-space axioms for `→'` and asks whether it also
satisfies the subsequence principle (iii): if every subsequence of `(fₙ)` has a further
subsequence `→'`-converging to `f`, then `fₙ →' f`. We state that principle. -/
theorem main : ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ D : Set ℝ, Dense D ∧
      ∀ x ∈ D, Tendsto (fun j => f (φ (ψ j)) x) atTop (𝓝 (g x))) →
    ∃ D : Set ℝ, Dense D ∧ ∀ x ∈ D, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  sorry

end OMA.S_mo_222046
