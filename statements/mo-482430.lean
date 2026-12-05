import Mathlib

/-!
# The upper bound in the sixth step of Erdős and Rényi's perfect matching argument

Source: https://mathoverflow.net/questions/482430
Credit: @davidNbreslauer

The question includes a factor of n in both upper cutoffs and asks whether the displayed
big-O bound follows. We use the corrected range specified in the question. The logarithm
is natural and the numerator uses log((log n)²).
-/

namespace OMA.S_mo_482430

/-- The strict upper bound on both r and k in the question. -/
noncomputable def cutoff (n : ℕ) : ℝ :=
  8 * n * Real.log ((Real.log n) ^ 2) / (Real.log n) ^ 2

/-- For a real bound u, the naturals strictly below u form the range of its natural ceiling. -/
noncomputable def total (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range ⌈cutoff n⌉₊,
    ∑ k ∈ Finset.Ico (r + 1) ⌈cutoff n⌉₊,
      (n : ℝ) ^ (k + r) / ((k.factorial : ℝ) * (r.factorial : ℝ)) *
        (∑ s ∈ Finset.Icc (r + 8) (k * r),
          ((k * r).choose s : ℝ) * (Real.log n / (n : ℝ)) ^ s) /
        (n : ℝ) ^ k

theorem main : total =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (Real.exp 2 - 8)) := by
  sorry

end OMA.S_mo_482430
