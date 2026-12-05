import Mathlib

/-!
# A128280: least unused number with a(n) + a(n-1) prime, a(0) = 0

Source: https://oeis.org/A128280
Credit: @PieLord757

Name: a(n) is the least number not occurring earlier such that a(n)+a(n-1) is prime, a(0) = 0.
Offset 0.

Conjecture (in the comments): "Without altering the definition nor the existing values, one can
as well start with a(0) = 0 and get (conjecturally) a permutation of the nonnegative integers."

Conventions:
* "number" means nonnegative integer (a(0) = 0 and the claim concerns the nonnegative integers).
* `pre n` is the list a(0), ..., a(n); the next term is the least m not in it with
  a(n) + m prime (`sInf`; such m exist since there are infinitely many primes).
* "a permutation of the nonnegative integers" is `Function.Bijective a`.
-/

namespace OMA.S_oeis_a128280

/-- The terms a(0), ..., a(n). -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let p := pre n
    p ++ [sInf {m : ℕ | m ∉ p ∧ (p.getLastD 0 + m).Prime}]

/-- A128280(n). -/
noncomputable def a (n : ℕ) : ℕ := (pre n).getLastD 0

/-- The conjecture: a is a permutation of the nonnegative integers. -/
theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a128280
