import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R2.H1
-- Credit: @PetrouilFan

/-!
# The nonseed charge law under the five-small-core hypotheses

The target is H1 of the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R2: for z in the five small
cores 7, 11, 17, 19, 31, with z the only repeated odd prime of n and a = v2(n)
even satisfying the listed residue restrictions, the number of nonseed primes
q (odd primes dividing n that do not divide 2^a+1) is bounded.

H1 is the target with one further premise, the complete two-adic charge law for
each nonseed prime q: its charge padicValNat 2 (q^e+1) is 1 when e is even and
equals padicValNat 2 (q+1) when e is odd.  Dropping that premise recovers the
target verbatim, so H1 is a genuine open weakening; it asks for no answer,
names no bound value and does not restate the target.

H2 supplies exactly that premise.  The imported parent proves the two parity
valuations in its UnitaryParity namespace from the lifting-the-exponent
identity emultiplicity_pow_sub_pow_of_prime; both are actual theorems of Mathlib
and need no additional hypotheses on n or z.
Both H1 and H2 are load-bearing in main.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R1

/-- Open core: the target bound with the proved nonseed charge law added. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 11, 17, 19, 31} : Finset ℕ),
    let a := padicValNat 2 n; let e := n.factorization z;
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (e) → e % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    a % 6 ≠ 3 → (z ≠ 11 → a % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → a % 14 ≠ 7) → (z % 3 = 1 → a % 6 ≠ 5) →
    a % 20 ≠ 10 → (z ≠ 29 → a % 28 ≠ 14) →
    (z ≠ 17 → a % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → a % 16 ≠ 8) →
    (z ≠ 743 → a % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even a →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q ≠ z →
      (Even (n.factorization q) →
        padicValNat 2 (q ^ n.factorization q + 1) = 1) ∧
      (Odd (n.factorization q) →
        padicValNat 2 (q ^ n.factorization q + 1) = padicValNat 2 (q + 1))) →
    ((n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2^a+1)).card ≤ K

/-- Upstream-proved bridge: the two-adic charge law for nonseed primes. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 11, 17, 19, 31} : Finset ℕ),
    let a := padicValNat 2 n; let e := n.factorization z;
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (e) → e % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    a % 6 ≠ 3 → (z ≠ 11 → a % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → a % 14 ≠ 7) → (z % 3 = 1 → a % 6 ≠ 5) →
    a % 20 ≠ 10 → (z ≠ 29 → a % 28 ≠ 14) →
    (z ≠ 17 → a % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → a % 16 ≠ 8) →
    (z ≠ 743 → a % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even a →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q ≠ z →
      (Even (n.factorization q) →
        padicValNat 2 (q ^ n.factorization q + 1) = 1) ∧
      (Odd (n.factorization q) →
        padicValNat 2 (q ^ n.factorization q + 1) = padicValNat 2 (q + 1)))

/-- Apply the imported parent's proved parity valuations. -/
lemma charge_parity : H2 := by
  intro n hn z hz a e hS hOddExp hSeven h6 h10 h14 h6five h20 h28 h8 h16 h4096 hPow heven
  intro q hq hq2 hqn hqz
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  constructor
  · intro hqeven
    exact UnitaryParity.even_power_valuation hqodd hqeven
  · intro hqodd_exp
    exact UnitaryParity.odd_power_valuation hqodd hqodd_exp

/-- Compose the weakening with the proved bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2.H1 := by
  rintro ⟨K, hK⟩ hBridge
  refine ⟨K, ?_⟩
  intro n hn z hz a e hS hOddExp hSeven h6 h10 h14 h6five h20 h28 h8 h16 h4096 hPow heven
  exact hK n hn z hz hS hOddExp hSeven h6 h10 h14 h6five h20 h28 h8 h16 h4096 hPow heven
    (hBridge n hn z hz hS hOddExp hSeven h6 h10 h14 h6five h20 h28 h8 h16 h4096 hPow heven)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R1
