import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1911_11246

/-- A Boolean word, read as a sequence of signs. -/
def sign {n : ℕ} (a : Fin n → Bool) (j : ℕ) : ℝ :=
  if h : j < n then if a ⟨j, h⟩ then 1 else -1 else 0

/-- Aperiodic autocorrelation at lag (n-u), with the index (u) as in (2.11). -/
def corr {n : ℕ} (a : Fin n → Bool) (u : ℕ) : ℝ :=
  ∑ j ∈ Finset.range u, sign a j * sign a (j + n - u)

/-- Reciprocal merit factor, with nonzero lags indexed in reverse order. -/
noncomputable def reciprocalMerit {n : ℕ} (a : Fin n → Bool) : ℝ :=
  (2 * ∑ u ∈ Finset.Ico 1 n, corr a u ^ 2) / (n : ℝ) ^ 2

def expectation {n : ℕ} (p : (Fin n → Bool) → ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ a, p a * f a

/-- Proposition 5 of Jonathan Jedwab, *The mean and variance of the reciprocal
merit factor of four classes of binary sequences*
(https://arxiv.org/abs/1911.11246). For any law on binary words, the first two
moments of the squared autocorrelations give the mean and variance of the
reciprocal merit factor. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ p : (Fin n → Bool) → ℝ,
      (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
      let s := Finset.Ico 1 n
      let E := ∑ u ∈ s, expectation p (fun a => corr a u ^ 2)
      let V := ∑ u ∈ s, ∑ v ∈ s, expectation p (fun a => corr a u ^ 2 * corr a v ^ 2)
      let mean := expectation p reciprocalMerit
      let variance := expectation p (fun a => (reciprocalMerit a - mean) ^ 2)
      (n : ℝ) ^ 2 * mean = 2 * E ∧ (n : ℝ) ^ 4 * variance = 4 * (V - E ^ 2) := by
  sorry

end OMA.S_arxiv_1911_11246
