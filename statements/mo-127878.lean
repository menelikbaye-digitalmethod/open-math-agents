import Mathlib

/-!
# Cogrowth and value of its series at the critical exponent

Source: https://mathoverflow.net/questions/127878
Credit: @bry789123-star

The post sets up cogrowth with a free group `F` on `k` generators and `S_n`, the
elements of `F` written as words of exactly `n` letters, and states the count
`|S_n| = 2k(2k-1)^(n-1)` for `n ≥ 1`. That count is what is stated here: the number
of elements of the free group on `k` generators whose reduced word has length `n`
(`FreeGroup.norm`). The post's actual question, about the possible values of the
cogrowth series at the critical exponent, is not what is stated.
-/

namespace OMA.S_mo_127878

theorem main : ∀ (k n : ℕ), 1 ≤ n →
    Set.ncard {g : FreeGroup (Fin k) | g.norm = n} = 2 * k * (2 * k - 1) ^ (n - 1) := by
  sorry

end OMA.S_mo_127878
