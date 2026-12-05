import Mathlib

/-!
# A300389: Paths of length 13n from the origin to the line y = 2x/11 staying below or touching it

Source: https://oeis.org/A300389

a(n), offset 0: the number of paths of length 13*n from the origin to the line y = 2*x/11
with unit East and North steps that stay below the line or touch it.
Data: 1, 6, 593, 87143, 15149546, 2891511017, ...
Known (Peter Bala, Jan 03 2019, Bizley): a(0) = 1 and for n >= 1,
a(n) = (1/n) * Sum_{k = 0..n-1} (1/13)*binomial(13*n-13*k, 2*n-2*k)*a(k).

Conjecture (Peter Bala, Sep 14 2021), verbatim: The sequence defined by b(n) := [x^n] A(x)^n
begins [1, 6, 1222, 282993, 69239846, 17468997381, 4494716943847, 1172353182893367, ...] and
conjecturally satisfies the congruence b(p) == b(1) (mod p^3) for prime p >= 5 except for
p = 11 and p = 13 (checked up to p = 101).
Here A(x) is the o.g.f. of a, and b(1) = 6.

Formalized: a is defined over ℚ by the Bizley recurrence above (this reproduces the data).
Since [x^n] A(x)^n only depends on a(0), ..., a(n), b(n) is the coefficient of X^n in
(Sum_{k = 0..n} a(k) X^k)^n as a polynomial over ℚ (this gives b(0..4) = 1, 6, 1222, 282993,
69239846). The congruence is stated as: b(p) is the image of an integer z with p^3 dividing
z - 6 in ℤ. Range: p prime, p >= 5, p ≠ 11, p ≠ 13. Checked numerically in exact arithmetic
for all primes 5 <= p <= 31 (p = 11 and p = 13 fail, as the entry says).
-/

namespace OMA.S_oeis_a300389

/-- A300389 via the Bizley recurrence, over ℚ. -/
def a : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (1 / ((n + 1 : ℕ) : ℚ)) *
      ∑ k : Fin (n + 1),
        (1 / 13 : ℚ) * ((Nat.choose (13 * (n + 1) - 13 * k) (2 * (n + 1) - 2 * k) : ℕ) : ℚ) *
          a k
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.le_of_lt_succ k.isLt)

/-- The o.g.f. of a truncated after degree n. -/
noncomputable def A (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (a k) * Polynomial.X ^ k

/-- b(n) = [x^n] A(x)^n. -/
noncomputable def b (n : ℕ) : ℚ := ((A n) ^ n).coeff n

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → p ≠ 11 → p ≠ 13 →
    ∃ z : ℤ, (z : ℚ) = b p ∧ (p : ℤ) ^ 3 ∣ z - 6 := by
  sorry

end OMA.S_oeis_a300389
