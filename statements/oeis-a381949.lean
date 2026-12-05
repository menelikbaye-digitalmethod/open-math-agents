import Mathlib

/-!
# OEIS A381949: smallest non-perfect-power k > 1 with congruence speed of k^n equal to n

Source: https://oeis.org/A381949
Credit: Sudharsan Rajendiran

A373387(m) is the constant congruence speed of the tetration base `m` (radix 10): writing
`m^^b` for the tower of `b` copies of `m`, the number of trailing decimal digits on which `m^^b`
and `m^^(b+1)` agree grows, for all large `b`, by a constant amount `V(m)` at each step
(A373387 is `-1` for multiples of 10). A381949(n) is the smallest integer `k > 1`, not a perfect
power, with `A373387(k^n) = n` (offset 1; data 2, 7, 55, 5, 95, 95, 385, 95, ...). The entry
states the conjecture (probabilistic argument) that `a(n)` is a multiple of 5 for every `n > 2`.

Conventions: `tet m b = m^^b` with `tet m 0 = 1`; `nu10 x = min(v_2(x), v_5(x))` is the number of
trailing zeros of `x ≠ 0`. `HasSpeed m V` says `10 ∤ m` and, for all `b ≥ B` (some `B`),
`nu10(m^^(b+2) - m^^(b+1)) = nu10(m^^(b+1) - m^^b) + V`; the speed is then unique. Perfect power
means `j^e` with `e ≥ 2`. The conjecture is stated for every least element of the defining set
(i.e. for `a(n)` whenever it exists).
-/

namespace OMA.S_oeis_a381949

/-- Tetration: `tet m b = m^^b`, with `tet m 0 = 1`. -/
def tet (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 => m ^ tet m b

/-- The number of trailing decimal zeros of a positive integer. -/
def nu10 (x : ℕ) : ℕ := min (padicValNat 2 x) (padicValNat 5 x)

/-- `m` (not a multiple of 10) has constant congruence speed `V`. -/
def HasSpeed (m V : ℕ) : Prop :=
  ¬ 10 ∣ m ∧ ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    nu10 (tet m (b + 2) - tet m (b + 1)) = nu10 (tet m (b + 1) - tet m b) + V

/-- `k` is a perfect power `j^e` with `e ≥ 2`. -/
def IsPerfectPower (k : ℕ) : Prop := ∃ j e : ℕ, 2 ≤ e ∧ j ^ e = k

/-- Conjecture: for `n > 2`, A381949(n) is a multiple of 5. -/
theorem main :
    ∀ n : ℕ, 2 < n → ∀ k : ℕ,
      IsLeast {k : ℕ | 1 < k ∧ ¬ IsPerfectPower k ∧ HasSpeed (k ^ n) n} k → 5 ∣ k := by
  sorry

end OMA.S_oeis_a381949
