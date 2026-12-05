import Mathlib

/-!
# Preserving symmetric separation in a discrete-phase Ramsey reduction

Source: https://mathoverflow.net/questions/507151
Credit: @harryxo

The first alternative asks whether the phase labels of the Ramsey reduction
can be chosen to have all their ratios in the two sign phases. Indeed, an
infinite subsequence has a constant chosen minimizer, so every vertex can
keep phase one and the original symmetric separation survives.

Formalization notes

* The complex Banach space is represented by a complete complex normed
  space with infinite dimension. The input hypotheses are that the vectors
  lie on the unit sphere and obey both sign bounds at distinct indices.
* A chosen minimizer on each pair of increasing indices is an element of
  `Fin M`. The minimizer hypothesis compares it with every grid phase and
  allows ties, so the result applies to any selection of minimizers.
* The conclusion gives the infinite set, constant phase and vertex phases.
  It states the requested sign-ratio condition and both bounds on the
  rephased vectors.
-/

namespace OMA.S_mo_507151

universe u

noncomputable def phase (M : ℕ) (j : Fin M) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)) ^ j.val

theorem main : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
    ¬ FiniteDimensional ℂ E → ∀ (ε : ℝ), 0 < ε → ∀ (x : ℕ → E),
    (∀ n, ‖x n‖ = 1) →
    (∀ n m, n ≠ m → 1 + ε ≤ ‖x n - x m‖ ∧ 1 + ε ≤ ‖x n + x m‖) →
    ∀ (M : ℕ), 2 ≤ M → ∀ (k : ℕ → ℕ → Fin M),
    (∀ n m, n < m → ∀ j : Fin M,
      ‖x n - phase M (k n m) • x m‖ ≤ ‖x n - phase M j • x m‖) →
    ∃ I : Set ℕ, I.Infinite ∧ ∃ (d : Fin M) (α : ℕ → Fin M),
      (∀ n ∈ I, ∀ m ∈ I, n < m →
        phase M (k n m) = phase M d * (phase M (α n))⁻¹ * phase M (α m)) ∧
      (∀ n ∈ I, ∀ m ∈ I, n ≠ m →
        (phase M (α n))⁻¹ * phase M (α m) ∈ ({1, -1} : Set ℂ) ∧
        1 + ε ≤ ‖phase M (α n) • x n - phase M (α m) • x m‖ ∧
        1 + ε ≤ ‖phase M (α n) • x n + phase M (α m) • x m‖) := by
  sorry

end OMA.S_mo_507151
