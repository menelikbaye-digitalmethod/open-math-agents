import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1

/-!
Strip the forced 313, 157, 79 chain and count the exact two remaining factors
of five. The chain cancellation follows the sibling reduction ending
H1.R1.H2.R2, section 1. That reduction bounds the budget from above.
Here both alternatives carry an equality, using the unlifted binary component.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1.FiveBinary

def H1 : Prop := ∀ (a : ℕ) (Q : Finset ℕ), a % 4 = 2 → 128 ≤ a → ¬ 5 ∣ a →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∉ ({79,157,313} : Finset ℕ)) →
    (2^a+1)*128*(∏ q ∈ Q, (q+1)) = 2^(a+1)*125*(∏ q ∈ Q, q) →
    (∑ q ∈ Q, (q+1).factorization 5) = 2 → (∃ q ∈ Q, 25 ∣ q+1) → 19 ∈ Q

def H2 : Prop := ∀ (a : ℕ) (Q : Finset ℕ), a % 4 = 2 → 128 ≤ a → ¬ 5 ∣ a →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∉ ({79,157,313} : Finset ℕ)) →
    (2^a+1)*128*(∏ q ∈ Q, (q+1)) = 2^(a+1)*125*(∏ q ∈ Q, q) →
    (∑ q ∈ Q, (q+1).factorization 5) = 2 → (Q.filter (fun q => 5 ∣ q+1)).card = 2 → 19 ∈ Q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro one two n hn hS he ha hlarge hnf
  have hn0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have bound : ¬2 ≤ n.factorization r := fun h =>
      hr5 ((hS r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  let a := padicValNat 2 n
  have h5pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h5pf (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2^a+1)*(1+5^4)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^4*(∏ p ∈ P,p) at E
  have K : ∀ c : ℕ, c.Prime → c ∣ 5^4 → c ∈ ({5}:Finset ℕ) :=
    prime_dvd_prime_pow (by decide)
  obtain ⟨nextPrime,_,_,_,_,_,seed,_⟩ := facts hP K E
  have s313 : 313 ∈ P := seed 313 (by norm_num) (by decide) (by decide) (by decide)
  have s157 : 157 ∈ P := nextPrime 157 (by norm_num) (by decide) (by decide) 313 s313 (by decide)
  have s79 : 79 ∈ P := nextPrime 79 (by norm_num) (by decide) (by decide) 157 s157 (by decide)
  let F : Finset ℕ := {79,157,313}
  let Q := P \ F
  have sub : F ⊆ P := by
    intro x hx
    simp only [F,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have qual : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∉ F := by
    intro q hq
    obtain ⟨h,f⟩ := mem_sdiff.mp hq
    exact ⟨(hP q h).1,(hP q h).2, by simpa using (mem_filter.mp h).2,f⟩
  have bal : (2^a+1)*128*(∏ q ∈ Q, (q+1)) = 2^(a+1)*125*(∏ q ∈ Q,q) := by
    rw [←prod_sdiff (f:=fun p : ℕ => p+1) sub,←prod_sdiff (f:=fun p : ℕ => p) sub] at E
    rw [show (∏ p ∈ F, (p+1)) = 3968960 by decide,show (∏ p ∈ F,p) = 3882139 by decide] at E
    change (2^a+1)*(1+5^4)*((∏ p ∈ Q,(p+1))*3968960) = 2^(a+1)*5^4*((∏ p ∈ Q,p)*3882139) at E
    linarith only [E]
  have pr : Nat.Prime 5 := by decide
  obtain ⟨dv,ndv⟩ := seed_once ha hnf
  have nz : 2^a+1 ≠ 0 := by positivity
  have vl : (2^a+1).factorization 5 = 1 := by
    have lo := pr.factorization_pos_of_dvd nz dv
    have hi : ¬2 ≤ (2^a+1).factorization 5 := fun H => ndv ((pr.pow_dvd_iff_le_factorization nz).mpr H)
    omega
  have nprod : (∏ q ∈ Q,q) ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (qual q hq).1.ne_zero
  have nplus : (∏ q ∈ Q,(q+1)) ≠ 0 := prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q
  have vz : ∀ q ∈ Q, q.factorization 5 = 0 := fun q hq =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => (qual q hq).2.2.1
      ((Nat.prime_dvd_prime_iff_eq pr (qual q hq).1).mp h).symm)
  have vt : (2^(a+1)).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬5 ∣ 2) (pr.dvd_of_dvd_pow h))
  have budget := congrArg (fun z : ℕ => z.factorization 5) bal
  simp only [Nat.factorization_mul (mul_ne_zero nz (by decide : (128:ℕ) ≠ 0)) nplus,
    Nat.factorization_mul nz (by decide : (128:ℕ) ≠ 0),
    Nat.factorization_mul (mul_ne_zero (by positivity : 2^(a+1) ≠ (0:ℕ)) (by decide : (125:ℕ) ≠ 0)) nprod,
    Nat.factorization_mul (by positivity : 2^(a+1) ≠ (0:ℕ)) (by decide : (125:ℕ) ≠ 0),
    Finsupp.add_apply, Nat.factorization_prod_apply (g:=fun q : ℕ => q+1) (fun q _ => Nat.succ_ne_zero q),
    Nat.factorization_prod_apply (g:=fun q : ℕ => q) (fun q hq => (qual q hq).1.ne_zero),
    Finset.sum_eq_zero vz,vl,vt,show (128:ℕ).factorization 5 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide),
    show (125:ℕ).factorization 5 = 3 by change (5^3 : ℕ).factorization 5 = 3; exact Nat.factorization_pow_self pr] at budget
  have count : (∑ q ∈ Q,(q+1).factorization 5) = 2 := by omega
  have h19 : 19 ∈ Q := by
    by_cases h : ∃ q ∈ Q,25 ∣ q+1
    · exact one a Q ha hlarge hnf qual bal count h
    · apply two a Q ha hlarge hnf qual bal count
      have weights (q : ℕ) (hq : q ∈ Q) :
          (q+1).factorization 5 = if 5 ∣ q+1 then 1 else 0 := by
        split_ifs with d
        · have pos := pr.factorization_pos_of_dvd (Nat.succ_ne_zero q) d
          have upper : ¬2 ≤ (q+1).factorization 5 := fun hi =>
            h ⟨q,hq,(pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr hi⟩
          exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge upper)) pos
        · exact Nat.factorization_eq_zero_of_not_dvd d
      rw [Finset.sum_congr rfl weights] at count
      simpa using count
  exact Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp h19).1).1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1
