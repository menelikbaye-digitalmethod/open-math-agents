import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R2.H1
-- Credit: @0xQueenQ

/-!
# Eliminate the first two binary seed obstructions

A prime greater than 331 that is two modulo three cannot divide the binary
component in this branch. For a prime index p dividing the odd half-exponent,
a bad divisor of 4^p+1 eliminates the entire family. If p² divides that
half-exponent, a bad divisor of 4^(p²)+1 also eliminates that family. The
remaining hypotheses can therefore treat valuation one and higher valuation
independently, without covering either eliminated seed case.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2 (z_bounds)

/-- The valuation-one branch after eliminating the first available binary seed. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 1 →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ p + 1) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ),
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ∣ padicValNat 2 n / 2 → ¬ p ^ 2 ∣ padicValNat 2 n / 2 →
    padicValNat 2 n ≤ A

/-- The higher-valuation branch, with the possible seed at the squared index also eliminated. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 1 →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ p + 1) →
  (∀ q : ℕ, q.Prime → 331 < q → q % 3 = 2 → ¬ q ∣ 4 ^ (p ^ 2) + 1) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ),
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ^ 2 ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

private theorem no_large_seed {n z q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ))
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hfour : padicValNat 2 n % 4 = 2) (hq : q.Prime) (hlarge : 331 < q)
    (hmod : q % 3 = 2) (hseed : q ∣ 2 ^ padicValNat 2 n + 1) : False := by
  obtain ⟨hz7, hz331⟩ := z_bounds hz
  have hzPrime := ((hS z).mpr rfl).1
  obtain ⟨hzn, simple⟩ := simple_of_unique_repeated hn.2.ne' hS
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hzPrime, hzn, hn.2.ne'⟩) ((hS z).mpr rfl).2.1 simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  obtain ⟨_, _, _, uniqueThree⟩ := setup5 hP hzPrime hz7 balance hfour
  have hcore : ∀ r : ℕ, r.Prime → r ∣ z ^ n.factorization z → r ∈ ({z} : Finset ℕ) := by
    intro r hr hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hzPrime).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, parent, _⟩ := facts hP hcore balance
  have hnot : q ∉ ({z} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have present := parent q hq (by omega) hnot hseed
  have eqFive := uniqueThree q present (by omega : 3 ∣ q + 1)
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro exponentOne exponentHigher p hp hp127 hp8
  by_cases first : ∃ q : ℕ, q.Prime ∧ 331 < q ∧ q % 3 = 2 ∧ q ∣ 4 ^ p + 1
  · obtain ⟨q, hq, hlarge, hmod, hd⟩ := first
    refine ⟨0, ?_⟩
    intro n hn z hz hS he h20 h28 hm hdhalf
    exact (no_large_seed hn hz hS hm hq hlarge hmod (hd.trans (odd_half_divisor hm hdhalf))).elim
  have excludeFirst q hq hlarge hmod hd := first ⟨q, hq, hlarge, hmod, hd⟩
  obtain ⟨A, hA⟩ := exponentOne p hp hp127 hp8 excludeFirst
  by_cases second : ∃ q : ℕ, q.Prime ∧ 331 < q ∧ q % 3 = 2 ∧ q ∣ 4 ^ (p ^ 2) + 1
  · obtain ⟨q, hq, hlarge, hmod, hd⟩ := second
    refine ⟨A, ?_⟩
    intro n hn z hz hS he h20 h28 hm hdhalf
    by_cases squared : p ^ 2 ∣ padicValNat 2 n / 2
    · exact (no_large_seed hn hz hS hm hq hlarge hmod (hd.trans (odd_half_divisor hm squared))).elim
    · exact hA n hn z hz hS he h20 h28 hm hdhalf squared
  have excludeSecond q hq hlarge hmod hd := second ⟨q, hq, hlarge, hmod, hd⟩
  obtain ⟨B, hB⟩ := exponentHigher p hp hp127 hp8 excludeFirst excludeSecond
  refine ⟨max A B, ?_⟩
  intro n hn z hz hS he h20 h28 hm hdhalf
  by_cases squared : p ^ 2 ∣ padicValNat 2 n / 2
  · exact (hB n hn z hz hS he h20 h28 hm squared).trans (le_max_right A B)
  · exact (hA n hn z hz hS he h20 h28 hm hdhalf squared).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1
