import Mathlib

/-!
# OEIS A051283: two characterizations of `k > P(k)^2`, `P(k)` the largest prime power factor

Source: https://oeis.org/A051283
A051283 lists the numbers `k` such that, writing `k = ∏ p_i^e_i` (`p_i` primes) and
`P = max p_i^e_i`, one has `k/P > P`: 30, 60, 70, 84, 90, 105, 120, ... (offset 1).
Conjectures in the entry: the terms are the numbers `k` such that `A346418(k) > 1`
(Amiram Eldar, Jul 16 2021), and the numbers `k` for which `A354933(k) > A034699(k)`, i.e. where
`A354995(k) > 0` (Antti Karttunen, Jun 19 2022). Here `A034699(n)` is the largest prime power
factor of `n` (`A034699(1) = 1`); `A346418(n)` is the exponent of the largest power of `n` that
divides `lcm(1, 2, ..., n)` (A003418), with `A346418(1) = 1`; `A354933(1) = 1` and for `n > 1`,
`A354933(n) = n /` the largest divisor of `n` that is coprime to a larger divisor of `n`; and
`A354995(n) = A354933(n) - A034699(n)`.

Conventions. Membership in A051283 is `0 < k` and `k / P(k) > P(k)` with `P = A034699`; `P(k)`
divides `k`, so the natural-number division is exact, and `k = 1` is not a term
(`P(1) = 1`, `1/1 > 1` fails), as in the entry's programs. Each "numbers such that" conjecture is
read as: for every `k ≥ 1`, `k` is a term iff the condition holds. `A346418(n)` for `n > 1` is the
supremum of the exponents `e` with `n^e ∣ lcm(1..n)` (a finite set). The A354995 form is the same
inequality, since A354995 is the difference of the two sides, so it is not stated separately.
The entry's third conjecture, `a(n) = A080170(n) + 1` (Ralf Stephan, Feb 20 2004), is proved
(see `FormalConjectures/OEIS/80170.lean`). The last conjunct states it in membership form: `k`
belongs to A080170 (`gcd(C(2k,k), C(3k,k), ..., C((k+1)k,k)) = 1`) iff `k + 1` belongs to A051283.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a051283

/-- A034699: the largest prime power dividing `n`, and `A034699(1) = 1`. -/
def a034699 (n : ℕ) : ℕ :=
  if n = 1 then 1 else ((Nat.divisors n).filter IsPrimePow).sup id

/-- `k` is a term of A051283: `k ≥ 1` and `k / P > P` for `P = A034699(k)`. -/
def InA051283 (k : ℕ) : Prop :=
  0 < k ∧ a034699 k < k / a034699 k

/-- A346418: the exponent of the largest power of `n` dividing `lcm(1, ..., n)`; `a(1) = 1`. -/
noncomputable def a346418 (n : ℕ) : ℕ :=
  if n = 1 then 1 else sSup {e : ℕ | n ^ e ∣ (Finset.Icc 1 n).lcm id}

/-- A354933: `a(1) = 1`; for `n > 1`, `n` divided by the largest divisor of `n` that is coprime
to a larger divisor of `n`. -/
def a354933 (n : ℕ) : ℕ :=
  if n = 1 then 1 else
    n / ((Nat.divisors n).filter
      (fun d => ∃ e ∈ Nat.divisors n, d < e ∧ Nat.Coprime d e)).sup id

theorem main :
    ∀ k : ℕ, 0 < k →
      (InA051283 k ↔ 1 < a346418 k) ∧
      (InA051283 k ↔ a034699 k < a354933 k) ∧
      (InA051283 (k + 1) ↔
        (Finset.range k).gcd (fun i => Nat.choose ((i + 2) * k) k) = 1) := by
  sorry

end OMA.S_oeis_a051283
