import Mathlib

/-!
# Signed circulants at the Ramanujan bound

Source: https://arxiv.org/abs/2607.18334 (Vaibhav Suvagiya, 2026)
Credit: @marcusbuffett

For the circulant graph `C_n(1,2)` with `n ≥ 10` even (vertices `0, …, n-1`, edges `{i, i+1}`
and `{i, i+2}` with indices mod `n`), the abstract states that the signing which is `+1` on the
step-1 edges and `(-1)^i` on the step-2 edge `{i, i+2}` has spectral radius exactly `2√2`,
well below the Kesten bound `2√3`.

`signedAdj n` is the signed adjacency matrix of that signing: the entry at `(i, j)` is the sign
of the edge `{i, j}` and `0` for non-edges. Since `n` is even, `(-1)^i` is well defined for
`i` mod `n`. For `n ≥ 10` the four index conditions are mutually exclusive, so each entry is the
sign of a single edge or `0`. The matrix is real symmetric, so its spectrum is real, and
spectral radius exactly `2√2` means: every eigenvalue has absolute value at most `2√2`, and
some eigenvalue has absolute value `2√2`.

`main` states this spectral-radius result for every even `n ≥ 10`. The full spectrum and the
classification of the four switching classes, also in the abstract, are not part of `main`.
-/

namespace OMA.S_arxiv_2607_18334

/-- The signed adjacency matrix of `C_n(1,2)`: weight `1` on the edges `{i, i+1}` and weight
`(-1)^i` on the edges `{i, i+2}`, indices mod `n`. -/
noncomputable def signedAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (if (j : ℕ) = ((i : ℕ) + 1) % n then 1 else 0) +
  (if (i : ℕ) = ((j : ℕ) + 1) % n then 1 else 0) +
  (if (j : ℕ) = ((i : ℕ) + 2) % n then (-1) ^ (i : ℕ) else 0) +
  (if (i : ℕ) = ((j : ℕ) + 2) % n then (-1) ^ (j : ℕ) else 0)

/-- arXiv:2607.18334: for even `n ≥ 10`, the signing `+1` on step-1 edges and `(-1)^i` on
step-2 edges of `C_n(1,2)` has spectral radius exactly `2√2`. -/
theorem main : ∀ n : ℕ, Even n → 10 ≤ n →
    (∀ μ ∈ spectrum ℝ (signedAdj n), |μ| ≤ 2 * √2) ∧
    (∃ μ ∈ spectrum ℝ (signedAdj n), |μ| = 2 * √2) := by
  sorry

end OMA.S_arxiv_2607_18334
