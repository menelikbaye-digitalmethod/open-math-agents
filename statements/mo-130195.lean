import Mathlib

/-!
# alternating sum with Barnes G functions

Source: https://mathoverflow.net/questions/130195
Credit: @marcusbuffett

The question defines the Barnes G-function at positive integers by
G(n) = (n-2)! (n-3)! ... 1!, and states the belief that
sum_(m=0)^(k^2-1) (-1)^m C(k^2-1, m) G(k+n-m+1) / (G(n-m+1) G(k+1) (k^2)!)
equals n - 2k^2 - 2k when k is odd and n - (k^2-1)/2 when k is even.

Reading: G vanishes at nonpositive integers, so we only consider n with
n >= k^2 - 1, where every argument n-m+1 of G in a denominator is a positive
integer. Here `barnesG n` is the product of j! over j < n - 1, which equals
G(n) for every positive integer n (an empty product for n = 1, 2).
-/

namespace OMA.S_mo_130195

/-- The Barnes G-function at positive integers: G(n) = 0! 1! ... (n-2)!. -/
def barnesG (n : ℕ) : ℕ := ∏ j ∈ Finset.range (n - 1), j.factorial

/-- The conjectured evaluation of the alternating sum with Barnes G functions. -/
theorem main : ∀ k n : ℕ, 1 ≤ k → k ^ 2 - 1 ≤ n →
    ∑ m ∈ Finset.range (k ^ 2),
        (-1 : ℚ) ^ m * ((k ^ 2 - 1).choose m : ℚ) * (barnesG (k + n - m + 1) : ℚ) /
          ((barnesG (n - m + 1) : ℚ) * (barnesG (k + 1) : ℚ) * ((k ^ 2).factorial : ℚ)) =
      if Odd k then (n : ℚ) - 2 * (k : ℚ) ^ 2 - 2 * (k : ℚ)
      else (n : ℚ) - ((k : ℚ) ^ 2 - 1) / 2 := by
  sorry

end OMA.S_mo_130195
