import Mathlib

/-!
# Chapter X, Section 2, Proposition 1 of Stein's harmonic analysis

Source: https://mathoverflow.net/questions/315759
Credit: @pankajarm

What is stated: the selection step the asker doubts in Stein's proof. In the question one has
functions g'_k in L^p supported in the unit cube and a fixed compact set B with
|B ∩ {M g'_k > k}| / ‖g'_k‖_p^p → ∞. Write a k for the measure |B ∩ {M g'_k > k}| (so
0 ≤ a k ≤ C with C = |B|) and b k for ‖g'_k‖_p^p (positive). The Lean statement says: whenever
0 ≤ a k ≤ C, 0 < b k and a k / b k → ∞, there is a reindexing φ : ℕ → ℕ (a subsequence with
repetitions allowed) with φ j → ∞, with ∑_j a (φ j) divergent and ∑_j b (φ j) convergent. Taking
f_j = g'_{φ j} and R_j = φ j this is exactly Stein's claim: R_j → ∞,
E_j = B ∩ {M f_j > R_j} has ∑ |E_j| = ∞, and ∑ ‖f_j‖_p^p < ∞. So the answer to the asker's question
(is there an adjustment making the sum of the p-th powers of the norms finite) is yes, and no
change of magnitudes or dilation is needed, only repetition.
Reading choices: the measures and norms are abstracted to real sequences a and b, since the step
uses nothing else; C is the (finite) measure of the compact set B; divergence of a series of
nonnegative reals is stated as non-summability; R_j → ∞ is `Tendsto φ atTop atTop`. The asker's
worry (norms ‖g'_k‖_p = k) cannot occur: boundedness of a k forces b k → 0.
Asks left out: none of the rest of Stein's proof is formalised (the maximal operator, the
translation lemma); only the doubted selection step is.
How it is settled: proved in the proof file by choosing indices k_j ≥ j with a/b ≥ 2^j and
repeating the j-th chosen term about 1 / a (k_j) times.
-/

namespace OMA.S_mo_315759

open Filter

theorem main : ∀ (a b : ℕ → ℝ) (C : ℝ), (∀ k, 0 ≤ a k ∧ a k ≤ C) → (∀ k, 0 < b k) →
    Tendsto (fun k => a k / b k) atTop atTop →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ¬ Summable (fun j => a (φ j)) ∧
      Summable (fun j => b (φ j)) := by sorry

end OMA.S_mo_315759
