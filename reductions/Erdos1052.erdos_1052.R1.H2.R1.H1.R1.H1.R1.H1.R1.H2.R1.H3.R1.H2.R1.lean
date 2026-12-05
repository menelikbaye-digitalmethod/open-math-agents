import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

-- Credit: @ryansolves. The exponent-five residual balance and its geometric bound
-- appear in @VestigeClub's #45124. Here we strip the exponent-seven core.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

/-- The residual balance with neither 31 nor 61. This is the arithmetic
statement to which the checked exponent-five method can be applied. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 31) → 61 ∉ Q →
    (2^a+1)*256*(∏ p ∈ Q,(p+1)) = 2^(a+1)*243*(∏ p ∈ Q,p) →
    a % 2^25 = 2^24 → a ≤ A

/-- The residual balance with the exceptional Mersenne prime present.
The three primes removed with the seventh power of 3 are unavailable. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) → 31 ∈ Q →
    23 ∉ Q → 137 ∉ Q → 547 ∉ Q →
    (2^a+1)*256*(∏ p ∈ Q,(p+1)) = 2^(a+1)*243*(∏ p ∈ Q,p) →
    a % 2^25 = 2^24 → a ≤ A

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, fun n hn hS he hlevel => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun big =>
      h3 ((hS p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr big⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num,Nat.dvd_of_factorization_pos (by rw [he]; decide),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have no3 : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E no3
  generalize padicValNat 2 n = a at E hlevel ⊢
  obtain ⟨closed,_,_,_,_,_,seed,_⟩ := facts hP
    (prime_dvd_prime_pow (z:=3) (e:=7) (by norm_num)) E
  have h547 : 547 ∈ P := seed 547 (by norm_num) (by decide) (by decide) (by decide)
  have h137 : 137 ∈ P := closed 137 (by norm_num) (by decide) (by decide) 547 h547 (by decide)
  have h23 : 23 ∈ P := closed 23 (by norm_num) (by decide) (by decide) 137 h137 (by decide)
  let K : Finset ℕ := {547,137,23}
  let Q := P \ K
  have sub : K ⊆ P := by
    intro p hp
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have ordinary : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have h := (Finset.mem_sdiff.mp hp).1
    exact ⟨(hP p h).1,(hP p h).2,fun e => no3 (e ▸ h)⟩
  have out (p : ℕ) (hp : p ∈ K) : p ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 hp
  have ps := Finset.prod_sdiff (f:=fun p : ℕ => p+1) sub
  have pp := Finset.prod_sdiff (f:=fun p : ℕ => p) sub
  change (∏ p ∈ Q,(p+1))*(∏ p ∈ K,(p+1)) = _ at ps
  change (∏ p ∈ Q,p)*(∏ p ∈ K,p) = _ at pp
  rw [←ps,←pp] at E
  have shifts : (∏ p ∈ K,(p+1)) = 548*138*24 := by decide
  have primes : (∏ p ∈ K,p) = 547*137*23 := by decide
  rw [shifts,primes] at E
  have balance : (2^a+1)*256*(∏ p ∈ Q,(p+1)) = 2^(a+1)*243*(∏ p ∈ Q,p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9*547*137*23 by decide)
    calc
      _ = (2^a+1)*(1+3^7)*((∏ p ∈ Q,(p+1))*(548*138*24)) := by ring
      _ = _ := E
      _ = _ := by ring
  by_cases h31 : 31 ∈ Q
  · exact (hB a Q ordinary h31 (out _ (by decide)) (out _ (by decide)) (out _ (by decide))
       balance hlevel).trans (le_max_right A B)
  · have no61 : 61 ∉ Q := by
      intro h61
      have h31P := closed 31 (by norm_num) (by decide) (by decide) 61
        (Finset.mem_sdiff.mp h61).1 (by decide)
      exact h31 (Finset.mem_sdiff.mpr ⟨h31P,by decide⟩)
    exact (hA a Q (fun p hp => ⟨(ordinary p hp).1,(ordinary p hp).2.1,
      (ordinary p hp).2.2,fun e => h31 (e ▸ hp)⟩) no61 balance hlevel).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
