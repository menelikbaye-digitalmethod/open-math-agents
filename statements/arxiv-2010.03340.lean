import Mathlib

/-!
# Dense subsequences with bounded increments of the annealed mean

Xaver Kriechbaum, *Subsequential tightness for branching random walk in
random environment*, Lemma 4.
https://arxiv.org/abs/2010.03340

The deterministic argument takes the annealed mean of the maximum as
its input. Its monotonicity and linear upper growth on the time grid
are the properties supplied by Lemmas 2 and 3. For each δ > 0, the
subsequence has the same slope bound and bounded expected increments
as in Lemma 4.
-/

namespace OMA.S_arxiv_2010_03340

noncomputable def timeGrid (L : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  η + (n : ℝ) / L

theorem main :
    ∀ (mean : ℝ → ℝ) (L : ℕ) (η δ : ℝ),
      0 < L → 0 ≤ η → η < 1 / (L : ℝ) → 0 < δ →
      Monotone mean →
      (∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ,
        mean (timeGrid L η n) - mean (timeGrid L η 0) ≤ c * (n : ℝ)) →
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Filter.limsup (fun j : ℕ => timeGrid L η (k j) / (j : ℝ)) Filter.atTop
          ≤ (1 + δ) / (L : ℝ) ∧
        ∃ M : ℝ, ∀ j : ℕ,
          let Δ := mean (timeGrid L η (k j) + 1 / (L : ℝ)) - mean (timeGrid L η (k j))
          0 ≤ Δ ∧ Δ ≤ M := by
  sorry

end OMA.S_arxiv_2010_03340
