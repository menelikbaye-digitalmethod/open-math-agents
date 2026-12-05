import Mathlib

/-!
# Accumulated discrete energy error

Harsh Sharma, Jeff Borggaard, Mayuresh Patil, and Craig Woolsey,
*Performance Assessment of Energy-preserving, Adaptive Time-step Variational Integrators*,
Section 3.3, equations (28) and (29).
https://arxiv.org/abs/2108.05420

The total energy drift after a positive number of adaptive steps is the sum of
the signed one-step errors. Its absolute value is bounded by the sum of the
absolute errors and by the number of steps times their maximum.
-/

namespace OMA.S_arxiv_2108_05420

def stepError (E : ℕ → ℝ) (i : ℕ) : ℝ := E (i + 1) - E i

noncomputable def maxStepError (E : ℕ → ℝ) (k : ℕ) (hk : 0 < k) : ℝ :=
  ((Finset.range k).image (fun i ↦ |stepError E i|)).max'
    ((show (Finset.range k).Nonempty from ⟨0, Finset.mem_range.mpr hk⟩).image _)

theorem main : ∀ (E : ℕ → ℝ) (k : ℕ) (hk : 0 < k),
    E k = E 0 + ∑ i ∈ Finset.range k, stepError E i ∧
    |E k - E 0| ≤ ∑ i ∈ Finset.range k, |stepError E i| ∧
    (∑ i ∈ Finset.range k, |stepError E i|) ≤
      (k : ℝ) * maxStepError E k hk := by
  sorry

end OMA.S_arxiv_2108_05420
