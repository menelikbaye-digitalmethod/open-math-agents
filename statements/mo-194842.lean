import Mathlib

/-!
# Is $LIS(\pi)+LIS(\sigma)+LIS(\sigma\pi^{-1})$ lower bounded?

Source: https://mathoverflow.net/questions/194842
Credit: @faddat

The question: `LIS` stands for the length of the longest increasing subsequence and Greek letters
stand for permutations from the symmetric group `S_n`.  The asker argues that if two of
`LIS(π)`, `LIS(σ)`, `LIS(σ π⁻¹)` are small then the third should be large, and writes:
`It feels like if two of them are too small, then the third one should be well compensated so
that the summation is somewhat lower bounded. ... By the symmetry between LIS and LDS, I would
guess the proposed lower bound is of order same as √n.  If the proposed inequality is disproved,
will there be a function f(LIS(π), LIS(σ), LIS(σ π⁻¹)) ... still lower bounded ...?`

Formalisation choices.  The precise claim asked about (`the proposed inequality`) is the lower
bound of order `√n` for the sum: there is a constant `c > 0` such that for every `n` and all
permutations `π, σ` of an `n`-element set,
`LIS(π) + LIS(σ) + LIS(σ π⁻¹) ≥ c √n`.  That is the statement `main` below, stated as asked
(it is false: the true order of the minimum is `n^(1/3)`).

A permutation of `{0, ..., n-1}` is `π : Equiv.Perm (Fin n)`, read as the sequence
`π 0, π 1, ..., π (n-1)`.  An increasing subsequence is a set `S` of positions on which `π` is
strictly increasing (`StrictMonoOn π S`), its length is `S.card`, and `lis π` is the largest such
length.  The product `σ π⁻¹` is the composition of maps `i ↦ σ (π⁻¹ i)`, which is `σ * π⁻¹` in
Mathlib's group structure on `Equiv.Perm`.
-/

namespace OMA.S_mo_194842

open Classical in
/-- The length of the longest increasing subsequence of the permutation `π`, viewed as the
sequence `π 0, π 1, ..., π (n-1)`: the largest size of a set of positions on which `π` is
strictly increasing. -/
noncomputable def lis {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun S : Finset (Fin n) => StrictMonoOn π (↑S : Set (Fin n)))).sup Finset.card

/-- The proposed lower bound of order `√n` for `LIS(π) + LIS(σ) + LIS(σ π⁻¹)`. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (π σ : Equiv.Perm (Fin n)),
    c * Real.sqrt n ≤ ((lis π + lis σ + lis (σ * π⁻¹) : ℕ) : ℝ) := by
  sorry

end OMA.S_mo_194842
