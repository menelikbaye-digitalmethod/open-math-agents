import Mathlib

/-!
# A015134: Consider Fibonacci-type sequences b(0)=X, b(1)=Y, b(k)=b(k-1)+b(k-2) mod n; all are periodic; sequence gives number of distinct periods.

Source: https://oeis.org/A015134
Credit: @jsnider3

Formalizes the conjectures recorded in A015134: those of Stephen Bartell (Aug 20 2023 and
Aug 16 2024) and of Elliot Nutt (Dec 24 2025), quoted here.

Bartell, Aug 20 2023:
a(3 * 2^n) = 3*(3 * 2^n - 14), n >= 3. a(3^n) = (3^n + 1)/2, n >= 0.
a(2 * 3^n) = 2*(3^n - 1), n >= 1. a(5 * 3^n) = (3^(n+2) - 3)/2, n >= 0.
a(10 * 3^n) = 6(3^(n+1) - 5), n >= 1. a(5^n) = (5^n + 1)/2, n >= 0. a(2 * 5^n) = 5^n + 1, n >= 0.
a(3 * 5^n) = (5^(n+1) - 1)/2, n >= 0. a(4 * 5^n) = 3 * 5^n + 1, n >= 0.
a(6 * 5^n) = 5^(n+1) - 1, n >= 0. a(7^n) = (7^n + 1)/2, n >= 0. a(2 * 7^n) = 7^n + 1, n >= 0.

Bartell, Aug 16 2024:
a(11^n) = (6*11^n - 1)/5 + n, a(13^n) = (13^n + 1)/2, a(17^n) = (17^n + 1)/2,
a(19^n) = (10*19^n - 1)/9 + n, a(23^n) = (23^n + 1)/2, a(29^n) = (15*29^n - 8)/7 + 2n, all n >= 0.
For prime p not in A053032, a(p^n) = 1 + ((p+1)(p^n-1))/(A001175(p)) [except for p = 5].
For prime p in A053032, a(p^n) = 1 + ((p+1)(p^n-1)+n(p-1))/(A001175(p)).

Nutt, Dec 24 2025: a(n) >= (n+1)/2.

Conventions:
* Although the name says number of distinct periods, the data count the distinct periodic sequences
  up to shift, i.e. the cycles of the map (X, Y) -> (Y, X + Y) on pairs of residues mod n: for
  example a(13) = 7, although modulo 13 only the periods 1 and 28 occur (the zero sequence, and six
  cycles of length 28 on the other 168 pairs). This is also how the entry's formula
  a(2^n) = 2^n arises. Residues mod n are represented by 0, ..., n - 1, and `orbit n v` is the
  cycle through v (a cycle of a permutation of n^2 points has at most n^2 points). With this
  definition `a` reproduces the 27 listed terms.
* A001175(p) is the Pisano period: the least k > 0 with F(k) == 0 and F(k+1) == 1 (mod p)
  (`pisano`). A053032 consists of the odd primes p for which exactly one of F(0), ..., F(k - 1) is
  divisible by p, where k is the Pisano period of p (`InA053032`); this reproduces the listed terms
  11, 19, 29, 31, 59, ...
* All equalities are between rational numbers, so the divisions in the formulas are exact
  divisions (all of them are integers in the data). The offset of A015134 is 1, so Nutt's bound is
  stated for n >= 1.
* Every formula, and Nutt's bound for n <= 700, was checked against a direct count of cycles for all
  instances with modulus at most 2200 (separate program); no counterexample was found.
-/

namespace OMA.S_oeis_a015134

/-- One step (X, Y) -> (Y, X + Y mod n). -/
def step (n : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := (v.2, (v.1 + v.2) % n)

/-- The cycle of `step n` through `v`. -/
def orbit (n : ℕ) (v : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n * n)).image (fun k => (step n)^[k] v)

/-- A015134: the number of cycles of `step n` on pairs of residues mod n. -/
def a (n : ℕ) : ℕ := ((Finset.range n ×ˢ Finset.range n).image (orbit n)).card

/-- A001175: the Pisano period of m. -/
noncomputable def pisano (m : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Nat.fib k % m = 0 ∧ Nat.fib (k + 1) % m = 1 % m}

/-- Membership in A053032: odd primes with one zero in the Fibonacci numbers mod p. -/
def InA053032 (p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ((Finset.range (pisano p)).filter (fun k => p ∣ Nat.fib k)).card = 1

/-- Bartell's conjectures of Aug 20 2023. -/
def Bartell2023 : Prop :=
  (∀ n : ℕ, 3 ≤ n → (a (3 * 2 ^ n) : ℚ) = 3 * (3 * 2 ^ n - 14)) ∧
  (∀ n : ℕ, (a (3 ^ n) : ℚ) = (3 ^ n + 1) / 2) ∧
  (∀ n : ℕ, 1 ≤ n → (a (2 * 3 ^ n) : ℚ) = 2 * (3 ^ n - 1)) ∧
  (∀ n : ℕ, (a (5 * 3 ^ n) : ℚ) = (3 ^ (n + 2) - 3) / 2) ∧
  (∀ n : ℕ, 1 ≤ n → (a (10 * 3 ^ n) : ℚ) = 6 * (3 ^ (n + 1) - 5)) ∧
  (∀ n : ℕ, (a (5 ^ n) : ℚ) = (5 ^ n + 1) / 2) ∧
  (∀ n : ℕ, (a (2 * 5 ^ n) : ℚ) = 5 ^ n + 1) ∧
  (∀ n : ℕ, (a (3 * 5 ^ n) : ℚ) = (5 ^ (n + 1) - 1) / 2) ∧
  (∀ n : ℕ, (a (4 * 5 ^ n) : ℚ) = 3 * 5 ^ n + 1) ∧
  (∀ n : ℕ, (a (6 * 5 ^ n) : ℚ) = 5 ^ (n + 1) - 1) ∧
  (∀ n : ℕ, (a (7 ^ n) : ℚ) = (7 ^ n + 1) / 2) ∧
  (∀ n : ℕ, (a (2 * 7 ^ n) : ℚ) = 7 ^ n + 1)

/-- Bartell's conjectures of Aug 16 2024. -/
def Bartell2024 : Prop :=
  (∀ n : ℕ, (a (11 ^ n) : ℚ) = (6 * 11 ^ n - 1) / 5 + n) ∧
  (∀ n : ℕ, (a (13 ^ n) : ℚ) = (13 ^ n + 1) / 2) ∧
  (∀ n : ℕ, (a (17 ^ n) : ℚ) = (17 ^ n + 1) / 2) ∧
  (∀ n : ℕ, (a (19 ^ n) : ℚ) = (10 * 19 ^ n - 1) / 9 + n) ∧
  (∀ n : ℕ, (a (23 ^ n) : ℚ) = (23 ^ n + 1) / 2) ∧
  (∀ n : ℕ, (a (29 ^ n) : ℚ) = (15 * 29 ^ n - 8) / 7 + 2 * n) ∧
  (∀ p n : ℕ, p.Prime → ¬ InA053032 p → p ≠ 5 →
    (a (p ^ n) : ℚ) = 1 + ((p + 1) * ((p : ℚ) ^ n - 1)) / pisano p) ∧
  (∀ p n : ℕ, InA053032 p →
    (a (p ^ n) : ℚ) = 1 + ((p + 1) * ((p : ℚ) ^ n - 1) + n * (p - 1)) / pisano p)

/-- Nutt's conjecture of Dec 24 2025. -/
def Nutt : Prop := ∀ n : ℕ, 1 ≤ n → ((n : ℚ) + 1) / 2 ≤ a n

/-- The conjectures recorded in A015134. -/
theorem main : Bartell2023 ∧ Bartell2024 ∧ Nutt := by
  sorry

end OMA.S_oeis_a015134
