import Mathlib

/-! # Absolutely summable sequences are sinc-summable
If the complex sequence is absolutely summable, its sinc-weighted series tends
to its ordinary sum as h tends to zero (in particular from above). This is a
sufficient condition, not a characterization of all square-summable sequences.
Source: https://mathoverflow.net/questions/79332
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_79332
open Filter
open scoped Topology

theorem main : ∀ (x : ℕ → ℂ), Summable (fun n => ‖x n‖) →
  Tendsto (fun h : ℝ => ∑' n : ℕ, (Real.sinc ((n : ℝ)*h) : ℂ) * x n)
    (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (∑' n, x n)) := by sorry

end OMA.S_mo_79332