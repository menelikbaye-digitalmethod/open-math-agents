import Mathlib

/-!
# A351657: Period of the Fibonacci n-step sequence mod n.

Source: https://oeis.org/A351657
Credit: @Squee451

Data (offset 1): 1, 3, 13, 10, 781, 728, 137257, 36, 273, 212784, 28531167061, 42640, ...
(and a(16) = 136, from the entry's comments).

The entry's formula section has three conjectures of Chai Wah Wu, Feb 22 2022. This statement is
Conjecture 2, in full: a(2^k) = 2^(k-1)*(1+2^k) = A007582(k).
(In the data: a(2) = 3, a(4) = 10 = 2*5, a(8) = 36 = 4*9, a(16) = 136 = 8*17.)
Conjecture 1 (prime n) and Conjecture 3 (prime powers) are not part of this statement.

Conventions.
* The Fibonacci r-step sequence starts with r-1 zeros followed by a 1, and each later term is the
  sum of the previous r terms; it is taken modulo r. `state r t` is the block of r consecutive
  terms starting at position t, as a vector over `ZMod r`, and `step` moves the block one place.
* `T` is a period when `T > 0` and the sequence of blocks repeats with shift `T`; a(r) is the least
  period. With this convention the least periods for r = 2, 3, 4, 8, 16 are 3, 13, 10, 36, 136.
* The conjecture is stated for `k ≥ 1`, where the exponent `k - 1` is a natural number, as
  "`2^(k-1)*(1+2^k)` is the least period for `r = 2^k`".
-/

namespace OMA.S_oeis_a351657

/-- Move a block of `r` consecutive terms one place: drop the first, append the sum of all. -/
def step {r : ℕ} (v : Fin r → ZMod r) : Fin r → ZMod r :=
  fun i => if h : i.val + 1 < r then v ⟨i.val + 1, h⟩ else ∑ j : Fin r, v j

/-- The block of `r` consecutive terms of the r-step Fibonacci sequence mod `r` at position `t`. -/
def state (r : ℕ) : ℕ → (Fin r → ZMod r)
  | 0 => fun i => if i.val + 1 = r then 1 else 0
  | t + 1 => step (state r t)

/-- `T` is a period of the r-step Fibonacci sequence modulo `r`. -/
def IsPeriod (r T : ℕ) : Prop := 0 < T ∧ ∀ t : ℕ, state r (t + T) = state r t

theorem main : ∀ k : ℕ, 1 ≤ k →
    IsLeast {T : ℕ | IsPeriod (2 ^ k) T} (2 ^ (k - 1) * (1 + 2 ^ k)) := by
  sorry

end OMA.S_oeis_a351657
