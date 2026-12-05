import Mathlib

/-!
# A072493: a(1) = 1, a(n) = ceiling((a(1) + ... + a(n-1))/3), and base 4/3

Source: https://oeis.org/A072493
Credit: @kristianstoyl

Name of the entry (offset 1): "a(1) = 1 and a(n) = ceiling((Sum_{k=1..n-1}
a(k))/3) for n >= 2."

Conjectures (Petros Hadjicostas, Jul 21 2020, comment section of A072493):

"Conjecture 1: a(n) equals the number of multiples of 3 whose representation
in base 4/3 (see A024631) has n-1 digits. For example, a(8) = 4 because there
are four multiples of 3 with n-1 = 7 digits in their representation in base
4/3: 33 = 3210201, 36 = 3210230, 39 = 3210233, and 42 = 3213122.

Conjecture 2: a(n) equals 1/4 times the number of nonnegative integers with
the property that their 4/3-expansion has n digits (assuming that the
4/3-expansion of 0 has 1 digit). For example, a(7)*4 = 12 because the
following 12 numbers have 4/3 expansions with n = 7 digits: 32 = 3210200,
33 = 3210201, 34 = 3210202, ..., 42 = 3213122, 43 = 3213123."

The statement is the conjunction of the two, each for every n >= 1. (The
entry also contains a question of Ralf Stephan about A005427 and a conjecture
on the constant in an asymptotic formula; they are separate remarks and are
not part of this statement.)

Conventions.

* `a` follows the name literally, with the ceiling of s/3 written as
  (s + 2) / 3 in natural-number division. `a 0 = 0` is a dummy value, so the
  sum over k < n is the sum over 1 <= k <= n-1.
* `digits43 m` is the list of base-4/3 digits of m, least significant first,
  from the recursion in A024631 (Maple/PARI programs there):
  A024631(0) = 0 and A024631(m) = 10*A024631(3*floor(m/4)) + (m mod 4).
  So the last digit of m is m mod 4 and the remaining digits are those of
  3*floor(m/4); the recursion stops at 0, which gets the empty digit list.
* Conjecture 1 does not say how many digits 0 has. With the empty digit list
  for 0 (the recursion above) it holds from n = 1 on: a(1) = 1 counts 0 itself
  and a(2) = 1 counts 3. For n >= 3 the number 0 plays no role. Conjecture 2
  states its own convention (0 has 1 digit), which is used there.
* The sets are infinite-domain sets of naturals, counted with `Set.ncard`;
  both are finite.

Data checks: `a 1, ..., a 18` evaluated from this definition equal the first
18 terms listed in A072493, and all 48 listed terms agree with the equivalent
running-sum recursion s -> s + ceiling(s/3). `Nat.ofDigits 10 (digits43 m)`
equals the 38 terms listed in A024631 (m = 0..37). Both examples in the
conjecture were reproduced: the multiples of 3 with 7 digits are 33, 36, 39,
42 and the numbers with 7 digits are 32..43. Both counts were also compared
with a(n) for n = 1..14.
-/

namespace OMA.S_oeis_a072493

/-- A072493 (offset 1; `a 0 = 0` is a dummy value). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => ((∑ k : Fin (n + 2), a k.val) + 2) / 3

/-- Base-4/3 digits of `n` (A024631), least significant digit first; `0` has no digits. -/
def digits43 (n : ℕ) : List ℕ :=
  if n = 0 then [] else (n % 4) :: digits43 (3 * (n / 4))
termination_by n
decreasing_by omega

theorem main :
    (∀ n : ℕ, 1 ≤ n → {m : ℕ | 3 ∣ m ∧ (digits43 m).length = n - 1}.ncard = a n) ∧
    (∀ n : ℕ, 1 ≤ n →
      {m : ℕ | (if m = 0 then 1 else (digits43 m).length) = n}.ncard = 4 * a n) := by
  sorry

end OMA.S_oeis_a072493
