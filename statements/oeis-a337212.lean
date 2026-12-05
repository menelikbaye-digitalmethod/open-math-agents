import Mathlib

/-!
# A337212: Modulo 3 Pisano period of 'n-bonacci' series.

Source: https://oeis.org/A337212
Credit: @Squee451

Data (offset 1): 1, 8, 13, 26, 104, 728, 364, 80, 91, 8744, 3851, 3280, 59048, 4782968, ...

Conjecture (Chai Wah Wu, Sep 15 2020, in the entry's formula section):
a(3^k-1)=a(3^k)-3^k-2=3^(2k)-1, a(3^k)=3^k(3^k+1)+1 for k>0.
(In the data: a(2) = 8 = 3^2 - 1, a(3) = 13 = 3*4 + 1, a(8) = 80 = 3^4 - 1, a(9) = 91 = 9*10 + 1.)

Conventions.
* The r-bonacci sequence starts with r-1 zeros followed by a 1, and each later term is the sum of
  the previous r terms; it is taken modulo 3. `state r t` is the block of r consecutive terms
  starting at position t, as a vector over `ZMod 3`, and `step` moves the block one place.
* `T` is a period when `T > 0` and the sequence of blocks repeats with shift `T`; a(r) is the least
  period. With this convention the least periods for r = 1, ..., 9 are 1, 8, 13, 26, 104, 728,
  364, 80, 91, the data of the entry.
* The conjecture is a chain of equalities; it is equivalent to the two values
  `a(3^k - 1) = 3^(2k) - 1` and `a(3^k) = 3^k*(3^k+1) + 1` (the middle expression
  `a(3^k) - 3^k - 2` is then `3^(2k) - 1` by arithmetic), and these two values are what is stated,
  each as "is the least period".
-/

namespace OMA.S_oeis_a337212

/-- Move a block of `r` consecutive terms one place: drop the first, append the sum of all. -/
def step {r : ℕ} (v : Fin r → ZMod 3) : Fin r → ZMod 3 :=
  fun i => if h : i.val + 1 < r then v ⟨i.val + 1, h⟩ else ∑ j : Fin r, v j

/-- The block of `r` consecutive terms of the r-bonacci sequence mod 3 starting at position `t`. -/
def state (r : ℕ) : ℕ → (Fin r → ZMod 3)
  | 0 => fun i => if i.val + 1 = r then 1 else 0
  | t + 1 => step (state r t)

/-- `T` is a period of the r-bonacci sequence modulo 3. -/
def IsPeriod (r T : ℕ) : Prop := 0 < T ∧ ∀ t : ℕ, state r (t + T) = state r t

theorem main : ∀ k : ℕ, 0 < k →
    IsLeast {T : ℕ | IsPeriod (3 ^ k - 1) T} (3 ^ (2 * k) - 1) ∧
    IsLeast {T : ℕ | IsPeriod (3 ^ k) T} (3 ^ k * (3 ^ k + 1) + 1) := by
  sorry

end OMA.S_oeis_a337212
