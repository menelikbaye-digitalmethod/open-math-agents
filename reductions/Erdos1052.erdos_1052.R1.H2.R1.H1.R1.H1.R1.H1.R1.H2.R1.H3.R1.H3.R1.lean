import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3
-- Credit: @ryansolves

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

/-- No odd multiplier greater than one survives at any high binary level. -/
def H1 : Prop :=
  ∀ n t u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 3=7 →
    33≤t → Odd u → padicValNat 2 n=2^t*u → u=1

/-- For pure exponents only, bound the level of the stripped residual balance. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 33≤t →
    (∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3) → 23∉Q → 137∉Q → 547∉Q →
    (2^(2^t)+1)*256*(∏ p∈Q,(p+1))=2^(2^t+1)*243*(∏ p∈Q,p) → t≤T

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  classical
  intro pure bounded
  obtain ⟨T,cap⟩ := bounded
  refine ⟨2^T,fun n hn hS he div => ?_⟩
  by_cases nz : padicValNat 2 n=0
  · simp [nz]
  obtain ⟨t,u,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have co : Nat.Coprime 2 u := Nat.coprime_two_left.mpr odd
  have dp := (co.pow_left 33).dvd_of_dvd_mul_right (form ▸ div : 2^33∣2^t*u)
  have ht : 33≤t := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp dp
  have exactExp : padicValNat 2 n=2^t := by simpa [pure n t u hn hS he ht odd form] using form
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
  rw [exactExp] at E ⊢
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
  have balance : (2^(2^t)+1)*256*(∏ p ∈ Q,(p+1)) = 2^(2^t+1)*243*(∏ p ∈ Q,p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 9*547*137*23 by decide)
    calc
      _ = (2^(2^t)+1)*(1+3^7)*((∏ p ∈ Q,(p+1))*(548*138*24)) := by ring
      _ = _ := E
      _ = _ := by ring
  exact Nat.pow_le_pow_right (by decide) (cap t Q ht ordinary (out _ (by decide))
    (out _ (by decide)) (out _ (by decide)) balance)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

