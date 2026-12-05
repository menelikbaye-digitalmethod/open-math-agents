import Mathlib

/-!
# OEIS A318314: Denominators of the sequence whose Dirichlet convolution with itself yields A068068, number of odd unitary divisors of n.

Source: https://oeis.org/A318314
Credit: @YevhenDiachenko0

As in the entry, a(n) is the denominator of f(n), where f(1) = 1 and
f(n) = (1/2) * (A068068(n) - Sum_{d|n, d>1, d<n} f(d) * f(n/d)) for n > 1.
The formula section has a block of conjectured formulas by Antti Karttunen (Sep 03-07 2018):
(F1) a(n) = A006519(n) * A317934(n), thus (F2) multiplicative with a(2^e) = 2^A005187(e) and
a(p^e) = 2^A011371(e) for odd primes p. Equally, (F3) multiplicative with
a(p^e) = 2^(((2-A000035(p))*e)-A000120(e)) for all primes p. `main` is the conjunction F1, F2, F3.
Conventions: the cited sequences are defined as in their entries (A006519 highest power of 2
dividing n; A011371(n) = n minus the binary weight of n; A005187(n) = A005187(floor(n/2)) + n;
A317934 multiplicative with value 2^A011371(e) at p^e; A000035(p) = p mod 2; A000120 = binary
weight, written as the digit sum in base 2). Multiplicative means a(1) = 1 and a(m*n) = a(m)*a(n)
for coprime positive m, n. All subtractions in exponents are natural-number subtractions that never
truncate. The junk value f(0) = 1 is never used (offset 1).
-/

namespace OMA.S_oeis_a318314

/-- A068068: the number of odd unitary divisors of `n` (`d` is a unitary divisor of `n` if `d ∣ n`
and `gcd(d, n/d) = 1`). -/
def A068068 (n : ℕ) : ℕ := (n.divisors.filter fun d => Odd d ∧ Nat.Coprime d (n / d)).card

/-- The Dirichlet square root of A068068: `f(1) = 1` and, for `n > 1`,
`f(n) = (1/2) * (A068068(n) - Sum_{d | n, 1 < d < n} f(d) * f(n/d))` (junk value `f 0 = 1`). -/
def f (n : ℕ) : ℚ :=
  if h : n ≤ 1 then 1
  else ((A068068 n : ℚ) -
    ∑ d ∈ (n.divisors.filter fun d => 1 < d ∧ d < n).attach, f d.1 * f (n / d.1)) / 2
termination_by n
decreasing_by
  · exact (Finset.mem_filter.mp d.2).2.2
  · have hd := (Finset.mem_filter.mp d.2).2
    exact Nat.div_lt_self (by omega) hd.1

/-- A318314 (offset 1): the denominator of `f n`. -/
def a (n : ℕ) : ℕ := (f n).den

/-- A006519: highest power of 2 dividing `n`. -/
def A006519 (n : ℕ) : ℕ := 2 ^ padicValNat 2 n

/-- A011371: `n` minus the number of 1's in the binary expansion of `n`. -/
def A011371 (n : ℕ) : ℕ := n - (Nat.digits 2 n).sum

/-- A005187: `a(n) = a(floor(n/2)) + n`, `a(0) = 0`. -/
def A005187 : ℕ → ℕ
  | 0 => 0
  | n + 1 => A005187 ((n + 1) / 2) + (n + 1)
decreasing_by omega

/-- A317934: multiplicative with `a(p^e) = 2^A011371(e)`. -/
def A317934 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, 2 ^ A011371 (n.factorization p)

/-- Multiplicativity of a sequence indexed by the positive integers. -/
def IsMult (u : ℕ → ℕ) : Prop :=
  u 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → u (m * n) = u m * u n

theorem main :
    (∀ n : ℕ, 0 < n → a n = A006519 n * A317934 n) ∧
    (IsMult a ∧ (∀ e : ℕ, a (2 ^ e) = 2 ^ A005187 e) ∧
      ∀ p e : ℕ, p.Prime → p ≠ 2 → a (p ^ e) = 2 ^ A011371 e) ∧
    (IsMult a ∧
      ∀ p e : ℕ, p.Prime → a (p ^ e) = 2 ^ ((2 - p % 2) * e - (Nat.digits 2 e).sum)) := by
  sorry

end OMA.S_oeis_a318314
