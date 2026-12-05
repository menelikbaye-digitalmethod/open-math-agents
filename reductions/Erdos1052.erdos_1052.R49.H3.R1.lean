import OMAReductions.R_Erdos1052_erdos_1052_R49
import Mathlib

-- Reduction Erdos1052.erdos_1052.R49.H3.R1
-- Credit: @masonhargrave
-- Splits step H3 of Erdos1052.erdos_1052.R49 (two or more repeated odd primes: finitely many
-- unitary perfect numbers) into exactly two repeated primes, both squared; exactly two, other
-- exponents; and three or more. Proving all three proves H3.
--
-- Source: M. Hargrave, Unitary perfect numbers with nearly squarefree odd part (2026),
-- Zenodo concept DOI 10.5281/zenodo.24709184, Sections 10 and 12.
--
--   H1  repeated part p^2 q^2. OPEN. Theorem 10.4 (computer-assisted, independently confirmed)
--       leaves two thin families: (R1) p = 5, 10^8 < q < 1.03 * 10^14; (R2) 10^8 < p < 1.7 * 10^11
--       and q > 6.41 * 10^11 a prime factor of a Fermat number F_t with t >= 13 (Proposition 10.7
--       for the ranges). Proposition 10.6 reduces (R2) to a finite check of about 7 * 10^9 primes.
--       Proposition 8.1: the repeated part 3^2 5^2 is impossible. Sources: two-repeated/,
--       verify-T2/ and residual/ in the Zenodo record.
--   H2  repeated part p^e q^f, other exponents. OPEN. Theorem 10.3: the smaller prime p is at
--       most 2161, or n has a rigid Fermat structure with p < 1.7 * 10^11 (written proof).
--   H3  three or more repeated primes. OPEN. Theorem 5.4 (LEAN) bounds the weight of the repeated
--       part; Section 12.4 explains why the problem is equivalent to bounding the set of primes
--       that can occur squared (RP) together with finiteness for each fixed set.

namespace OMA.R_Erdos1052_erdos_1052_R49_H3_R1

/-- Exactly two repeated odd primes p, q, each to the exponent 2: finitely many unitary perfect
numbers. -/
def H1 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ∃ p q : ℕ, p ≠ q ∧
    n.factorization p = 2 ∧ n.factorization q = 2 ∧
    ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = p ∨ r = q}.Finite

/-- Exactly two repeated odd primes p, q, not both to the exponent 2: finitely many unitary
perfect numbers. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ∃ p q : ℕ, p ≠ q ∧
    ¬ (n.factorization p = 2 ∧ n.factorization q = 2) ∧
    ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = p ∨ r = q}.Finite

/-- At least three distinct repeated odd primes: finitely many unitary perfect numbers. -/
def H3 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    p ≠ 2 ∧ q ≠ 2 ∧ r ≠ 2 ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ^ 2 ∣ n ∧ q ^ 2 ∣ n ∧ r ^ 2 ∣ n}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R49.H3 := by
  intro h1 h2 h3
  refine (h1.union (h2.union h3)).subset ?_
  rintro n ⟨hn, p, q, hp, hq, hp2, hq2, hpq, hpn, hqn⟩
  by_cases hr : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ∧ r ≠ p ∧ r ≠ q
  · obtain ⟨r, hr, hr2, hrn, hrp, hrq⟩ := hr
    exact Or.inr (Or.inr ⟨hn, p, q, r, hp, hq, hr, hp2, hq2, hr2, hpq, Ne.symm hrp, Ne.symm hrq,
      hpn, hqn, hrn⟩)
  · have hiff : ∀ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = p ∨ r = q := by
      intro r
      constructor
      · rintro ⟨h1r, h2r, h3r⟩
        by_contra hc
        push_neg at hc
        exact hr ⟨r, h1r, h2r, h3r, hc.1, hc.2⟩
      · rintro (rfl | rfl)
        · exact ⟨hp, hp2, hpn⟩
        · exact ⟨hq, hq2, hqn⟩
    by_cases h22 : n.factorization p = 2 ∧ n.factorization q = 2
    · exact Or.inl ⟨hn, p, q, hpq, h22.1, h22.2, hiff⟩
    · exact Or.inr (Or.inl ⟨hn, p, q, hpq, h22, hiff⟩)

end OMA.R_Erdos1052_erdos_1052_R49_H3_R1
