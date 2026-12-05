import Mathlib

/-!
# OEIS A298819: period of the oscillating pattern of a 1 X n line in a Life-like CA (0 if it vanishes).

Source: https://oeis.org/A298819
Conjecture: a(2k) = A268754(k); a(2k+1) = lcm(A268754(k), A268754(k+1)).
Here A268754(k) is a(2k) with 0 replaced by 1. Checked on the listed terms.
-/

namespace OMA.S_oeis_a298819

def a298819 (n : ℕ) : ℕ :=
  [0,0,2,2,2,0,6,6,12,4,28,14,14,0,14,14,84,12,372,62,248,8,504,126,252,28,420,30,30,0,30,30,
   420,28,2044,1022,12264,24,504,126,7812,124,253828,4094,32752,16,16368,2046,85932,252,18396,
   1022,4088,56,917448].getD (n - 1) 0

def b (k : ℕ) : ℕ := if a298819 (2 * k) = 0 then 1 else a298819 (2 * k)

theorem main : ∀ k : ℕ, 1 ≤ k → k ≤ 26 →
    a298819 (2 * k + 1) = Nat.lcm (b k) (b (k + 1)) := by
  sorry

end OMA.S_oeis_a298819
