import Mathlib

/-!
# Spectrum of the single-card chain of the hit-and-run top-to-random shuffle

Source: https://arxiv.org/abs/2009.04977, Lemma 2.1 (Samuel Boardman, Daniel Rudolf and
Laurent Saloff-Coste, "The hit-and-run version of top-to-random")

Following the position of a single card under the hit-and-run version of the top-to-random
shuffle of n cards gives a Markov chain on the positions 1, ..., n whose transition matrix K is
written out explicitly in Section 2.2 of the paper: with S(j) = (1/n) * (1/j + ... + 1/n),
K(i, i) = S(i) + (i - 1)/n, K(i, j) = S(i) for j < i and K(i, j) = S(j) for j > i.

Lemma 2.1 gives the eigenvalues and eigenvectors of this stochastic matrix: the constant vector
has eigenvalue 1, and for i = 1, ..., n - 1 the vector whose first n - i entries are -1/(n - i),
whose next entry is 1 and whose remaining entries are 0 has eigenvalue 1 - i/n.

Modelling notes. Positions are 0-indexed by `Fin n`, so the entry at `a b` below is the paper's
K(a + 1, b + 1). The theorem states that K is stochastic (nonnegative entries, K applied to the
constant vector 1 gives 1, which is also the eigenvector statement for the eigenvalue 1), the
eigenvector equations for i = 1, ..., n - 1, and that the numbers 1 - i/n with 0 ≤ i < n are all
the eigenvalues of K. Only this lemma is formalized, not the paper's total variation mixing
time results or the questions it leaves open.
-/

namespace OMA.S_arxiv_2009_04977

open Matrix

/-- The paper's S(j) = (1/n) * ∑_{k = j}^{n} 1/k, for a 1-indexed position j. -/
noncomputable def tail (n j : ℕ) : ℝ := (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc j n, (1 / (k : ℝ))

/-- The transition matrix of the single-card chain; the entry at `a b` is the paper's
K(a + 1, b + 1). -/
noncomputable def K (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun a b =>
  if a = b then tail n ((b : ℕ) + 1) + ((a : ℕ) : ℝ) / (n : ℝ)
  else if b < a then tail n ((a : ℕ) + 1)
  else tail n ((b : ℕ) + 1)

/-- The paper's vector Ψ_i for 1 ≤ i ≤ n - 1: the first n - i entries are -1/(n - i), the next
entry is 1 and the remaining entries are 0. -/
noncomputable def Ψ (n i : ℕ) : Fin n → ℝ := fun c =>
  if (c : ℕ) < n - i then -1 / ((n : ℝ) - (i : ℝ))
  else if (c : ℕ) = n - i then 1
  else 0

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ a b : Fin n, 0 ≤ K n a b) ∧
    K n *ᵥ (fun _ => (1 : ℝ)) = (fun _ => (1 : ℝ)) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ n - 1 → K n *ᵥ Ψ n i = (1 - (i : ℝ) / (n : ℝ)) • Ψ n i) ∧
    (∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → K n *ᵥ v = μ • v →
      ∃ i : ℕ, i < n ∧ μ = 1 - (i : ℝ) / (n : ℝ)) := by
  sorry

end OMA.S_arxiv_2009_04977
