import Mathlib

/-!
# A092305: Length of period of sequence of Genocchi number of first kind read modulo (2n+1).

Source: https://oeis.org/A092305
Credit: @xor2k

Benoit Cloitre (Feb 12 2004), in the formula section of A092305:
  Conjecture : a(n)= (2n+1)*prod(p | 2n+1, (p-1)/2)=(2n+1)/(-2)^omega(2n+1)*sum(d | 2n+1, d*mu(d))

REVIEW FLAG: this conjecture is FALSE (see the disproof). The entry's own DATA was evidently
produced by the conjectured formula, not by computing periods: the true period disagrees with
DATA (all 51 DATA terms equal the formula) at exactly 9 of the 51 DATA indices:
n = 10 (modulus 21: true period 21, DATA 63), 19 (39: 78 vs 234), 27 (55: 110 vs 550),
28 (57: 171 vs 513), 31 (63: 63 vs 189), 32 (65: 390 vs 780), 42 (85: 680 vs 1360),
45 (91: 546 vs 1638), 46 (93: 465 vs 1395), i.e. whenever the prime-power periods of 2n+1 are
not pairwise coprime. At these indices our definition (the true period) does NOT reproduce DATA;
at the other 42 indices it does.
The proof file proves unconditionally that 3 is a period modulo 3 and 21 is a period modulo 7,
hence that a(10) ≤ 21 (it divides 21), so a(10) ≠ 63 = DATA(10) is certified by the kernel.
Under the weaker reading that the formula gives some period (not necessarily the least), the
conjecture is not refuted by this file.

Conventions:
* Genocchi numbers of the first kind are A001469 (offset 1), signed, defined by the entry's
  formula A001469(k) = 2*(1-4^k)*B_(2k) with Mathlib's Bernoulli numbers (only even indices are
  used, so the sign convention for B_1 is irrelevant); the values are integers (-1, 1, -3, 17,
  -155, ...), here taken in ℚ. Congruence modulo m of these rational values is
  `AddCommGroup.ModEq` with modulus (m : ℚ), i.e. the difference is an integer multiple of m.
  The index k = 0 (value 0, not a term of A001469) never matters since periods are eventual.
* Period: t is a period modulo m if the residues are eventually periodic with period t
  (there is k₀ with G(k+t) ≡ G(k) for all k ≥ k₀). The sequences are NOT always purely periodic:
  modulo 9 the residues are 8, 1, 6, 8, 7, 3, 5, 4, 0, 2, 1, 6, ... (preperiod 1, period 9), and
  DATA a(4) = 9 is the eventual period, so the eventual reading is the one of the entry.
  a(n) is the least positive period (sInf; the set is nonempty for every m by the known
  periodicity of Genocchi numbers modulo m, otherwise sInf would give 0; the disproof does not
  use this). In the Python check, periods were searched up to formula+20 on 3*formula+60 terms.
* Readings checked numerically: only the signed, even-index (A001469) reading reproduces
  a(1) = 3 and a(3) = 21; the unsigned values have periods 6 mod 3 and 42 mod 7, and the
  all-index Genocchi numbers G_k (G_1 = 1, G_odd = 0, G_2k = A001469(k)) eventual periods 6 and 42.
  Modulo 21 the period is 21 (signed), 42 (other readings), never 63.
* omega is `ArithmeticFunction.cardDistinctFactors`, mu is `ArithmeticFunction.moebius`;
  the product (p-1)/2 over the odd primes p of 2n+1 is exact. Both equalities of the row are
  stated, the second one in ℚ; offset 0, all n ≥ 0.

Numerical check (Python, A001469 via 2(1-4^k)B_2k, matching the 19 DATA terms of A001469;
residues via a Seidel triangle checked against the Bernoulli formula): true eventual periods
for n = 0..19 are 1, 3, 10, 21, 9, 55, 78, 30, 136, 171, 21, 253, 50, 27, 406, 465, 165, 210,
666, 78; compared with DATA (51 terms, n = 0..50): identical except at the 9 indices above.
Preperiods are 0 except 1 for the moduli 9, 25, 27, 45, 49, 63, 75, 99 and 2 for 81.
-/

namespace OMA.S_oeis_a092305

/-- Genocchi numbers of the first kind A001469(k) = 2*(1-4^k)*B_(2k) (integers, in ℚ). -/
noncomputable def genocchi (k : ℕ) : ℚ := 2 * (1 - 4 ^ k) * bernoulli (2 * k)

/-- t is an (eventual) period of the Genocchi numbers read modulo m. -/
def IsPeriod (m t : ℕ) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, genocchi (k + t) ≡ genocchi k [PMOD (m : ℚ)]

/-- A092305 (offset 0): the length of the period of the Genocchi numbers modulo 2n+1. -/
noncomputable def a (n : ℕ) : ℕ := sInf {t : ℕ | 0 < t ∧ IsPeriod (2 * n + 1) t}

/-- The conjectured value (2n+1) * prod(p | 2n+1, (p-1)/2). -/
def formula (n : ℕ) : ℕ := (2 * n + 1) * ∏ p ∈ (2 * n + 1).primeFactors, (p - 1) / 2

/-- Cloitre's conjecture (both equalities). -/
theorem main : ∀ n : ℕ, a n = formula n ∧
    (formula n : ℚ) = (2 * n + 1) / (-2) ^ ArithmeticFunction.cardDistinctFactors (2 * n + 1) *
      ∑ d ∈ (2 * n + 1).divisors, (d : ℚ) * ArithmeticFunction.moebius d := by
  sorry

end OMA.S_oeis_a092305
