import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1

/-!
# The 47, 53 and 61 branches after the primes 37 and 31

The two exclusion statements use the successor equation and the remaining
3-adic valuation budget. In the 47 branch, the odd divisors of the binary
index each require the full odd coefficient. This confines the exponent to
a prime index or a prime square with a compulsory Mersenne prime. The last
statement asks for a bound only for these configurations.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1

open Finset

def H1 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5 → False

def H2 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 61 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(61+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*61)*(∏ r ∈ R, r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R, (r+1).factorization 3) + (61+1 : ℕ).factorization 3 = 5 → False

def H3 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R, r) →
    ∃ p : ℕ, p.Prime ∧ 53 ≤ p ∧
      (a = 8*p ∨
      (a = 8*p^2 ∧ 1024 ≤ p ∧ p%3 = 2 ∧ (8*p+1).Prime ∧
        2^(8*p+1)-1 ∈ R ∧ (2^(8*p+1)-1).Prime)) ∧
      (∀ r : ℕ, r.Prime → r ∣ 2^a+1 → r = 257 ∨ 32*p ∣ r-1)

def H4 : Prop :=
  ∃ A : ℕ, ∀ (a p : ℕ) (R : Finset ℕ), p.Prime → 53 ≤ p →
    (a = 8*p ∨
      (a = 8*p^2 ∧ 1024 ≤ p ∧ p%3 = 2 ∧ (8*p+1).Prime ∧
        2^(8*p+1)-1 ∈ R ∧ (2^(8*p+1)-1).Prime)) →
    (∀ r : ℕ, r.Prime → r ∣ 2^a+1 → r = 257 ∨ 32*p ∣ r-1) →
    a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R, r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R, (r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5 → a ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1.H4 := by
  rintro no53 no61 shape ⟨A, bound⟩
  refine ⟨A, ?_⟩
  intro a q R hq h8 ha sieve pr bal unused budget
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · obtain ⟨p, hp, floor, exponent, divisors⟩ := shape a R h8 ha sieve pr bal
    exact bound a p R hp floor exponent divisors h8 ha sieve pr bal unused budget
  · exact (no53 a R ha pr bal unused budget).elim
  · exact (no61 a R ha pr bal unused budget).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1
