import Mathlib

/-!
# Rank and frequency of permutations

Source: https://mathoverflow.net/questions/330365 (H. A. Helfgott)
Credit: @CydeWeys

Part (a) of the question associates to each permutation `π` of `[n] = {1, ..., n}` the
skew-symmetric `n × n` matrix `A(π)` with entries
* `A(π)_{i, j} = 1` if `j > i` and `π(j) > π(i)`,
* `A(π)_{i, j} = -1` if `j < i` and `π(j) < π(i)`,
* `A(π)_{i, j} = 0` otherwise,

and asks for an upper bound on the number of permutations `π` whose matrix `A(π)` has small
rank (at most `r`, e.g., `r ≤ δ n` for `0 < δ < 1`).

We formalize Part (a) via the explicit non-asymptotic upper bound
`∑_{b = 1}^{min(n, 2r + 1)} C(n - 1, b - 1) * b!` for all `n ≥ 1` and `r : ℕ`, corresponding to
splitting `[n]` into at most `2r + 1` descending blocks (`π(i + 1) = π(i) - 1`). At `r = 0` this
bound evaluates to `1`, matching the unique rank-zero reflection `π(k) = n + 1 - k`.

Not stated here: Part (b) on words of length `2n` in `x_i, x_i⁻¹`.
-/

namespace OMA.S_mo_330365

/-- The skew-symmetric `n × n` matrix `A(π)` over `ℝ` attached to a permutation `π` of `Fin n`:
`A(π)_{i, j} = 1` if `i < j` and `π i < π j`, `-1` if `j < i` and `π j < π i`, and `0`
otherwise. -/
noncomputable def permMatrix {n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i < j ∧ π i < π j then 1
    else if j < i ∧ π j < π i then -1
    else 0

/-- For every `n ≥ 1` and every `r : ℕ`, the number of permutations `π` of `Fin n` whose matrix
`permMatrix π` has rank at most `r` is at most
`∑ b ∈ Finset.Icc 1 (min n (2 * r + 1)), (n - 1).choose (b - 1) * b.factorial`. -/
theorem main :
    ∀ (n r : ℕ), 1 ≤ n →
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => (permMatrix π).rank ≤ r).card ≤
        ∑ b ∈ Finset.Icc 1 (min n (2 * r + 1)), (n - 1).choose (b - 1) * b.factorial := by
  sorry

end OMA.S_mo_330365
