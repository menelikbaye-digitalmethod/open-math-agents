import Mathlib

/-!
# The expected number of longest increasing subsequences grows like exp(c √n)

Source: https://mathoverflow.net/questions/510595
Credit: Sudharsan Rajendiran

For a permutation `π` of `{0, ..., n-1}` let `L_n(π)` be the length of a longest increasing
subsequence of `π` and `M_n(π)` the number of distinct increasing subsequences of `π` of length
`L_n(π)`. For a uniformly random `π`, the asker shows `E M_n ≤ exp((4 - 4 log 2 + o(1)) √n)` and
asks whether there is a rigorous lower bound of the form `E M_n ≥ exp(c √n)` for some `c > 0`;
numerical work of Krabbe, Schawe and Hartmann (arXiv:2003.12847) cited by the asker suggests that
`E M_n` grows roughly like `exp(c √n)`. We state this suggested lower bound (the direction is the
one the asker and the cited numerics point to; the question itself is posed as a question).
Since `M_1 = 1`, the bound can only hold for large `n`, so it is stated for all `n ≥ N` with
some `N`.

Conventions: an increasing subsequence is a set `s` of positions with `π i < π j` whenever
`i < j` are in `s` (for a permutation, distinct subsequences correspond to distinct position
sets); `E M_n` is the average of `M_n` over all `n!` permutations.
-/

namespace OMA.S_mo_510595

/-- The positions `s` form an increasing subsequence of `π`. -/
abbrev IsIncr {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → π i < π j

/-- Length of a longest increasing subsequence. -/
def lis {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (IsIncr π)).sup Finset.card

/-- Number of increasing subsequences of maximal length. -/
def numLIS {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (((Finset.univ : Finset (Finset (Fin n))).filter (IsIncr π)).filter
    (fun s => s.card = lis π)).card

/-- The expectation of `M_n` for a uniformly random permutation. -/
noncomputable def EM (n : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), (numLIS π : ℝ)) / (Nat.factorial n : ℝ)

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.exp (c * Real.sqrt n) ≤ EM n := by
  sorry

end OMA.S_mo_510595
