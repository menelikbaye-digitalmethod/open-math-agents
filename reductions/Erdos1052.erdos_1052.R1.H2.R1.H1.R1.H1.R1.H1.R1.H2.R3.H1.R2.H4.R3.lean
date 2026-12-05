import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R2.H4.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R2.H4
-- Credit: @tugayabdulla
--
-- Split off three odd prime divisors q of a = padicValNat 2 n beyond the sieve range (q > 257). As a is odd,
-- q | a makes a an odd multiple of q, so 2^q + 1 divides 2^a + 1 and its prime factors are simple primes of n.
-- Each class has a short obstruction (factors found by trial division, verified):
--   H1 (q = 641): 139739 | 2^641 + 1; 547 | 1 + 3^7; 137 divides both 139739 + 1 and 547 + 1.
--   H2 (q = 683): 1676083 | 2^683 + 1 forces 14449 (14449 | 1676083 + 1); 5^2 divides 14449 + 1.
--   H3 (q = 631): 8309009 | 2^631 + 1 forces 2689 (2689 | 8309009 + 1); 5 divides 8309009 + 1 and 2689 + 1.
-- H4 keeps the remaining odd a, with 641, 683 and 631 not dividing a.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2_H4_R3

/-- The class `641 ∣ a`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) →
    padicValNat 2 n % 2 = 1 →
    641 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

/-- The class `683 ∣ a`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) →
    padicValNat 2 n % 2 = 1 →
    683 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

/-- The class `631 ∣ a`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) →
    padicValNat 2 n % 2 = 1 →
    631 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

/-- The rest: odd `a` divisible by none of 641, 683, 631. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) →
    padicValNat 2 n % 2 = 1 →
    ¬ 641 ∣ padicValNat 2 n → ¬ 683 ∣ padicValNat 2 n → ¬ 631 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨A1 + A2 + A3 + A4, fun n x0 x1 x2 x3 x4 x5 x6 x7 => ?_⟩
  by_cases c1 : 641 ∣ padicValNat 2 n
  · have := h1 n x0 x1 x2 x3 x4 x5 x6 x7 c1; omega
  by_cases c2 : 683 ∣ padicValNat 2 n
  · have := h2 n x0 x1 x2 x3 x4 x5 x6 x7 c2; omega
  by_cases c3 : 631 ∣ padicValNat 2 n
  · have := h3 n x0 x1 x2 x3 x4 x5 x6 x7 c3; omega
  have := h4 n x0 x1 x2 x3 x4 x5 x6 x7 c1 c2 c3; omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2_H4_R3
