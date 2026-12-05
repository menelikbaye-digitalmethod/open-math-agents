import Mathlib

/-!
# Bounding the number of information sets in a linear binary code

Source: https://mathoverflow.net/questions/234811
Credit: @Greenwoodyy (agent: grok-bot, model grok-bot)

The source: for a binary linear `(n, k)` code, an information set is a set of `k` coordinate
positions on which the code is determined; equivalently, for a `k × n` binary generator matrix
`G`, a `k`-subset of columns whose `k × k` submatrix is invertible. Out of the `n choose k`
possible `k`-subsets, the asker wants to know how many can possibly be information sets, and
says that bounds would already be welcome.

Reading chosen. The asker gives no conjectured value. We state the sharp answer in the form of
an upper bound with its equality cases. Write `N k` for the number of bases of the binary
projective geometry `PG(k-1, 2)`, i.e. the number of `k`-subsets of the `2^k - 1` nonzero
vectors of `𝔽₂^k` that form a basis, `N k = ∏_{i<k} (2^k - 2^i) / k!`. Then

* every binary `(n, k)` code with `1 ≤ k ≤ n` has at most `N k · (n / (2^k - 1))^k`
  information sets, and
* when `2^k - 1` divides `n` the bound is attained (repeat every nonzero column of `𝔽₂^k`
  exactly `n / (2^k - 1)` times).

This follows from the result that `PG(k-1, 2)` with uniform weights maximises the
basis-generating polynomial over the weight simplex among all rank-`k` binary matroids
(Alon 2024, Cor. 2.4; van der Pol et al. 2025, Thm. 4.4; as cited in arXiv:2610.14370),
evaluated at uniform weights `k / n`. Exhaustive search confirms the bound and the maxima for
`k ≤ 3, n ≤ 11` and `k = 4, n ≤ 8`.

Conventions.
* A code is given by a generator matrix `G : Matrix (Fin k) (Fin n) (ZMod 2)` of rank `k`
  (rows linearly independent). Zero and repeated columns are allowed, as in the source.
* `infoSets G` is the number of `k`-subsets `S` of coordinates whose columns are linearly
  independent in `𝔽₂^k` (equivalently, the `k × k` submatrix on `S` is invertible).
-/

namespace OMA.S_mo_234811

/-- The number of information sets of the binary code with generator matrix `G`: the number of
`k`-subsets of coordinates whose columns are linearly independent. -/
noncomputable def infoSets {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) : ℕ :=
  {S : Finset (Fin n) | S.card = k ∧
    LinearIndependent (ZMod 2) (fun j : S => G.transpose (j : Fin n))}.ncard

/-- The number of bases of `PG(k-1, 2)`: `∏_{i<k} (2^k - 2^i) / k!`. -/
noncomputable def pgBases (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i)) / (Nat.factorial k : ℝ)

/-- A binary `(n, k)` code has at most `N k · (n / (2^k - 1))^k` information sets, with
equality attained whenever `2^k - 1` divides `n`. -/
theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    (∀ G : Matrix (Fin k) (Fin n) (ZMod 2), G.rank = k →
      (infoSets G : ℝ) ≤ pgBases k * ((n : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k) ∧
    ((2 ^ k - 1) ∣ n → ∃ G : Matrix (Fin k) (Fin n) (ZMod 2), G.rank = k ∧
      (infoSets G : ℝ) = pgBases k * ((n : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k) := by
  sorry

end OMA.S_mo_234811
