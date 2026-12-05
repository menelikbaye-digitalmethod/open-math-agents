import Mathlib

/-!
# OEIS A011965: second differences of Bell numbers as sums of a binary recursion

Source: https://oeis.org/A011965
`a(n) = Bell(n+2) - 2*Bell(n+1) + Bell(n)` (second differences of the Bell numbers A000110),
offset 0, terms 1, 2, 7, 27, 114, 523, 2589, ...
Conjecture (Mikhail Kurkov, Jan 27 2022): `a(n) = Sum_{k=0..2^n - 1} b(k)` for `n ≥ 0`, where
`b(2n+1) = b(n) + b(A025480(n-1))`, `b(2n) = b(n - 2^f(n)) + b(2n - 2^f(n)) + b(A025480(n-1))`
for `n > 0`, with `b(0) = b(1) = 1` and `f(n) = A007814(n)`. Also
`b((4^n - 1)/3) = A141154(n+1)`.
Here A025480 is `c(2n) = n`, `c(2n+1) = c(n)`; A007814(n) is the exponent of the highest power of
2 dividing `n`; and A141154 (offset 1) is given by the l.g.f.
`log(1 + Sum_{n≥1} (n-1)! x^n) = Sum_{n≥1} A141154(n) x^n / n`.

Conventions. Bell numbers are `Nat.bell` and `a` is computed in `ℤ`. `b` is defined by the two
recursions above (indices `2n+1` and `2n` with `n > 0`, together with `b(0) = b(1) = 1`); every
index on the right is smaller than the left one, which is the termination argument. `f(n)` is
`padicValNat 2 n` for `n > 0`. A141154 is defined through its l.g.f.: with
`F = 1 + Sum_{k≥1} (k-1)! x^k` and `L = log F = Sum c(n) x^n / n`, the identity `L' F = F'` reads
`c(m) + Sum_{k=1..m-1} (k-1)! c(m-k) = m!`, which determines `c(m)` for `m ≥ 1`; the definition
below is that recurrence (the value at `0` is not used), and it gives 1, 1, 4, 17, 91, 574, ...,
the listed terms. Both parts of the conjecture are stated, the second for every `n ≥ 0` (the
entry gives no range; numerically it holds for `n = 0..11`, and the first part for `n = 0..22`).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a011965

/-- A011965: the second differences of the Bell numbers. -/
def a (n : ℕ) : ℤ :=
  (Nat.bell (n + 2) : ℤ) - 2 * (Nat.bell (n + 1) : ℤ) + (Nat.bell n : ℤ)

/-- A025480: `c(2n) = n`, `c(2n+1) = c(n)`. -/
def a025480 (n : ℕ) : ℕ :=
  if h : n % 2 = 0 then n / 2 else a025480 (n / 2)
termination_by n
decreasing_by omega

/-- Kurkov's `b`: `b(0) = b(1) = 1`; for `n > 0`, `b(2n+1) = b(n) + b(A025480(n-1))` and
`b(2n) = b(n - 2^f(n)) + b(2n - 2^f(n)) + b(A025480(n-1))`, `f(n) = A007814(n)`. -/
def b (k : ℕ) : ℕ :=
  if _h : k ≤ 1 then 1
  else if _h2 : k % 2 = 1 then
    b (k / 2) + b (a025480 (k / 2 - 1))
  else
    b (k / 2 - 2 ^ padicValNat 2 (k / 2)) + b (k - 2 ^ padicValNat 2 (k / 2)) +
      b (a025480 (k / 2 - 1))
termination_by k
decreasing_by
  all_goals
    have hle : ∀ m : ℕ, a025480 m ≤ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rw [a025480]
        split
        · omega
        · have := ih (m / 2) (by omega)
          omega
    have hpow : 1 ≤ 2 ^ padicValNat 2 (k / 2) := Nat.one_le_two_pow
    have := hle (k / 2 - 1)
    omega

/-- A141154 through the recurrence of its l.g.f.:
`c(m) = m! - Sum_{k=1..m-1} (k-1)! c(m-k)` for `m ≥ 1`. -/
def a141154 (m : ℕ) : ℤ :=
  if _h : m = 0 then 0
  else (m.factorial : ℤ) - ∑ j ∈ Finset.range (m - 1), (j.factorial : ℤ) * a141154 (m - 1 - j)
termination_by m
decreasing_by omega

theorem main :
    (∀ n : ℕ, (∑ k ∈ Finset.range (2 ^ n), (b k : ℤ)) = a n) ∧
      (∀ n : ℕ, (b ((4 ^ n - 1) / 3) : ℤ) = a141154 (n + 1)) := by
  sorry

end OMA.S_oeis_a011965
