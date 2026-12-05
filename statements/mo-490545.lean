import Mathlib

/-!
# Maximum number of circular permutations of n objects with no common subsequence of size k

Source: https://mathoverflow.net/questions/490545
Credit: @JeremyDevs

Question (MathOverflow 490545). Given an integer `k ∈ [n]`, let `f(n,k)` denote the maximum
number of circular permutations of `n` objects such that each pair of them have no common
contiguous subsequence of size `k` (read clockwise). Is there any formula or bound for `f(n,k)`?
It seems that `f(n,k) ≤ (k-1)! * binom(n-1, k-1) = (n)_k / n`.

`main` formalizes this bound: `n * f(n,k) ≤ (n)_k`.

Conventions:
* Positions on the circle are `ZMod n` and the objects are also `ZMod n`; a circular permutation
  is represented by a permutation `σ` of `ZMod n` (position ↦ object), two representatives
  differing by a rotation of positions giving the same circular permutation.
* The contiguous subsequence of size `k` starting at position `i` is the tuple
  `j ↦ σ (i + j)` for `j : Fin k` (`window σ i`); the windows of `σ` do not depend on the chosen
  representative up to rotation.
* A family of circular permutations with pairwise no common contiguous subsequence of size `k`
  is a finite set `F` of permutations such that distinct members have no common window (in
  particular `F` contains at most one representative of each circular permutation).
* `(n)_k` is `n.descFactorial k`; the bound `f(n,k) ≤ (n)_k / n` is stated without division as
  `n * F.card ≤ n.descFactorial k`, for `1 ≤ k ≤ n`.
* The exact values (e.g. `f(n,2) = n - 1` except `n = 4, 6`, discussed in the answer) are not
  formalized.
-/

namespace OMA.S_mo_490545

/-- The contiguous subsequence of size `k` of `σ` starting at position `i`. -/
def window {n : ℕ} (k : ℕ) (σ : Equiv.Perm (ZMod n)) (i : ZMod n) : Fin k → ZMod n :=
  fun j => σ (i + (j : ℕ))

/-- A family of circular permutations of `n` objects, pairwise without a common contiguous
subsequence of size `k`, has at most `(n)_k / n` members. -/
theorem main : ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ F : Finset (Equiv.Perm (ZMod n)),
    (∀ σ ∈ F, ∀ τ ∈ F, σ ≠ τ → ∀ i j : ZMod n, window k σ i ≠ window k τ j) →
    n * F.card ≤ n.descFactorial k := by
  sorry

end OMA.S_mo_490545
