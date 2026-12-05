import Mathlib.Algebra.Order.Group.Nat

/-!
# Largest number of k-arithmetic progressions without a (k+1)-arithmetic progression

Source: https://mathoverflow.net/questions/123502 (Marcin Kotowski, 4 March 2013); the claim
stated here is from an answer to it.
Credit: @yhay81

The question asks for the largest number of `k`-term arithmetic progressions in a set with no
`(k+1)`-term arithmetic progression. An answer builds such sets: for `B ≥ 2k`, let `A` be
the set of natural numbers whose base-`B` digits all lie in `{0, 1, ..., k-1}`; it says that
"it's not hard to show" that `A` has no arithmetic progression of length `k+1`. That claim is
stated here. The `j`-th base-`B` digit of `n` is `n / B^j % B`, so `n ∈ A` means that
`n / B^j % B < k` for every `j`. A progression of length `k+1` with nonzero difference is
listed in increasing order as `a, a + d, ..., a + k d` with `d > 0`.

Not stated here: that answer's use of the density Hales-Jewett theorem to count `k`-term
progressions, the other answer's bounds, and the question's extremal count itself.
-/

namespace OMA.S_mo_123502

theorem main :
    ∀ k B : ℕ, 2 * k ≤ B → ∀ a d : ℕ, 0 < d →
      ¬ ∀ i ≤ k, ∀ j : ℕ, (a + i * d) / B ^ j % B < k := by
  sorry

end OMA.S_mo_123502
