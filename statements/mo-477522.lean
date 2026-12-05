import Mathlib

namespace OMA.S_mo_477522

open Polynomial
open scoped BigOperators Polynomial

noncomputable def chosen (a : ℕ → ℝ) (s : Finset ℕ) : ℝ[X] :=
  ∑ i ∈ s, C (a i) * X ^ i

noncomputable def options (n : ℕ) (a : ℕ → ℝ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range (n + 1)).powerset.filter (fun s => s.Nonempty ∧ (chosen a s).Splits)

noncomputable def intervals (n : ℕ) (a : ℕ → ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun ij => ij.1 ≤ ij.2 ∧ (chosen a (Finset.Icc ij.1 ij.2)).Splits)

/-- To count the nonempty real-rooted selections, it suffices to test the
quadratically many intervals of consecutive terms. The formula counts exactly
the intervals whose polynomial splits over the reals. -/
theorem main :
    ∀ (n : ℕ) (a : ℕ → ℝ),
      (∀ i ≤ n, 0 < a i) → (chosen a (Finset.range (n + 1))).Splits →
      (options n a).card = (intervals n a).card := by
  sorry

end OMA.S_mo_477522
