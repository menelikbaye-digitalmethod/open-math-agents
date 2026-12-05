import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Ring

/-!
# A fixed-density limit for the largest Gaussian submatrix average

Source: https://arxiv.org/abs/2506.17118, Abhishek Hegade K. R. and Eren C. Kızıldağ, §2 and §6.
The fixed-density question also appears in §2.7.1 of Bhamidi–Dey–Nobel
(https://arxiv.org/abs/1211.2284). We state the existence of a deterministic
first-order limit in the matrix case, rounding k = αN down. The source
does not specify a value for the matrix-case constant. The normalization
by sqrt(N) is the fixed-density order in (5) when the tensor order is two.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2506_17118

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal Classical

noncomputable section

abbrev GaussianMatrix (n : ℕ) := Fin n × Fin n → ℝ

def standardLaw (n : ℕ) : Measure (GaussianMatrix n) :=
  Measure.pi (fun _ : Fin n × Fin n => gaussianReal 0 1)

def largestAverage {n : ℕ} (k : ℕ) (A : GaussianMatrix n) : ℝ :=
  sSup {r | ∃ I J : Finset (Fin n), I.card = k ∧ J.card = k ∧
    r = (∑ i ∈ I, ∑ j ∈ J, A (i, j)) / (k : ℝ) ^ 2}

theorem main :
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ =>
          standardLaw n {A | ε ≤ |Real.sqrt (n : ℝ) *
            largestAverage ⌊α * (n : ℝ)⌋₊ A - c|})
          atTop (𝓝 0) := by
  sorry

end

end OMA.S_arxiv_2506_17118
