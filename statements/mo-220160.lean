import Mathlib

/-!
# Additive combinatorics and a Diophantine equation

Source: https://mathoverflow.net/questions/220160
Credit: @zarnab222-dev

For a sequence (n_k), 1 <= k <= N, of distinct positive integers the source sets
A_N(v) = #{(k, l) in {1, ..., N}^2 : k /= l, n_k - n_l = v} and remarks that trivially
sum_v A_N(v)^2 <= N^3, by the fact that all n_k are different.
This states that inequality for every N and every such sequence.
Conventions: indices run over Fin N; A_N(v) vanishes unless v is one of the differences n_k - n_l with
k /= l, so the sum over all integers v is the finite sum over that set of differences, used below.
-/

namespace OMA.S_mo_220160

/-- A_N(v), the number of ordered pairs (k, l), k /= l, with n_k - n_l = v. -/
def A {N : ℕ} (n : Fin N → ℕ) (v : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ (n p.1 : ℤ) - n p.2 = v).card

/-- The set of differences n_k - n_l with k /= l, outside of which A_N vanishes. -/
def diffs {N : ℕ} (n : Fin N → ℕ) : Finset ℤ :=
  (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).image fun p => (n p.1 : ℤ) - n p.2

theorem main : ∀ (N : ℕ) (n : Fin N → ℕ), (∀ k, 0 < n k) → Function.Injective n →
    ∑ v ∈ diffs n, A n v ^ 2 ≤ N ^ 3 := by
  sorry

end OMA.S_mo_220160
