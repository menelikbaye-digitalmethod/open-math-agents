import Mathlib

/-!
# A381015: a(n) = n + (number of trailing 0's of n)

Source: https://oeis.org/A381015

OEIS A381015 (offset 1; data 1, 2, ..., 9, 11, 11, 12, ...) is `a(n) = n + A122840(n)`, where
A122840(n) is the number of trailing decimal zeros of `n`. The entry comments:

* Constant congruence speed of (10^n + 1)^n, i.e., a(n) = A373387((10^n + 1)^n).
* Since 10^n + 1 is never a perfect power by Catalan's conjecture (Mihăilescu's theorem), it
  follows that if 10 does not divide n, then (10^n + 1)^n is exactly an n-th perfect power with a
  constant congruence speed of a(n) = n.

Formalized is the conjunction of these two claims, for every `n ≥ 1`:
1. the constant congruence speed of `(10^n + 1)^n` is `n + (number of trailing zeros of n)`;
2. if `10 ∤ n`, then `(10^n + 1)^n` is exactly an `n`-th perfect power (the largest `k` with
   `(10^n + 1)^n = m^k` for some `m` is `k = n`), and its constant congruence speed is `n`.
The cited fact (10^n + 1 is never a perfect power) is not a conjunct; it is OEIS A062397.

Conventions. A373387(a) is the constant congruence speed of the tetration base `a` in radix 10
(Ripa, https://doi.org/10.7546/nntdm.2022.28.3.441-457): writing `a^^h` for the power tower of
height `h` (`a^^0 = 1`, `a^^(h+1) = a^(a^^h)`), the number of rightmost decimal digits on which
`a^^h` and `a^^(h+1)` agree (the largest `k` with `10^k ∣ a^^(h+1) - a^^h`) grows, for every
large enough `h`, by the same amount `s` at each step; `s` is the speed. This is the modelling
of `OMA.S_oeis_a387664`. The base `(10^n + 1)^n` is `1 mod 10`, so the `-1` convention of
A373387 for multiples of 10 does not arise. The number of trailing zeros of `n ≥ 1` is
`min (v_2 n) (v_5 n)`.
-/

namespace OMA.S_oeis_a381015

/-- Tetration: `tower a 0 = 1`, `tower a (h + 1) = a ^ tower a h`. -/
def tower (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => a ^ tower a h

/-- Number of rightmost decimal digits on which `a^^h` and `a^^(h+1)` agree, i.e. the largest
`k` with `10^k ∣ a^^(h+1) - a^^h` (the difference is positive for `a ≥ 2`). -/
def agreeingDigits (a h : ℕ) : ℕ :=
  let D := tower a (h + 1) - tower a h
  min (D.factorization 2) (D.factorization 5)

/-- `a` has constant congruence speed `s`: from some height on, each step up the tower adds
exactly `s` agreeing digits. The speed, when it exists, is unique. -/
def HasConstantSpeed (a s : ℕ) : Prop :=
  ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → agreeingDigits a (h + 1) = agreeingDigits a h + s

/-- Number of trailing zeros of `n` in base 10 (A122840, for `n ≥ 1`). -/
def trailingZeros (n : ℕ) : ℕ := min (n.factorization 2) (n.factorization 5)

theorem main : ∀ n : ℕ, 1 ≤ n →
    HasConstantSpeed ((10 ^ n + 1) ^ n) (n + trailingZeros n) ∧
    (¬ 10 ∣ n → IsGreatest {k : ℕ | ∃ m : ℕ, (10 ^ n + 1) ^ n = m ^ k} n ∧
      HasConstantSpeed ((10 ^ n + 1) ^ n) n) := by
  sorry

end OMA.S_oeis_a381015
