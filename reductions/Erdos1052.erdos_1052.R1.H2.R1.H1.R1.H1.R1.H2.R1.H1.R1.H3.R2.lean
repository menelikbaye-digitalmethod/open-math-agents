import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! Nine simple odd primes can be canceled in the exponent-eleven branch with
two-adic exponent 8 modulo 16. The balance for the six initial primes comes
from studer's PR 35627. The additional primes 257, 43 and 11 reduce the
remaining three-adic budget to six. A finite prime-path sieve leaves three
support patterns for the uniform bound. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem forced_subset {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (h8 : a%16=8) : ({7,17,67,83,331,661,257,43,11} : Finset ℕ) ⊆ P ∧ (∀ p∈P, ¬257 ∣ p+1) := by
  have hd := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=8) h8
  norm_num [Nat.add_comm 1] at hd
  obtain ⟨child,seed2,_,consumed,_,_,seed3,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have p67 := seed3 67 (by norm_num) (by decide) (by decide) (by decide)
  have p661 := seed3 661 (by norm_num) (by decide) (by decide) (by decide)
  have p331 := child 331 (by norm_num) (by decide) (by decide) _ p661 (by decide)
  have p83 := child 83 (by norm_num) (by decide) (by decide) _ p331 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p83 (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p67 (by decide)
  have p257 := seed2 257 (by norm_num) (by decide) (by decide) hd
  have p43 := child 43 (by norm_num) (by decide) (by decide) _ p257 (by decide)
  have p11 := child 11 (by norm_num) (by decide) (by decide) _ p43 (by decide)
  refine ⟨?_,consumed 257 (by norm_num) (by decide) (by decide) hd⟩
  simp [insert_subset_iff, *]

private theorem saturated_three_budget {a : ℕ} {R : Finset ℕ} (hR : ∀ p ∈ R,p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^18*∏ p ∈ R,(p+1) = 2^(a+1)*(3^6*257)*∏ p ∈ R,p) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 6 := by
  have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*(3^6*257)*∏ p ∈ R,p := E ▸ dvd_mul_left _ _
  have hnq (p : ℕ) (hp : p ∈ R) := (hR p hp).1.ne_zero
  have hnp : (∏ p ∈ R,p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd (p : ℕ) (_ : p ∈ R) : p+1 ≠ 0 := by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ R) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hR q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hz : ∑ q ∈ R, q.factorization 3 = 0 := sum_eq_zero hq0
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, show ((3^6*257 : ℕ).factorization 3) = 6 by decide +kernel, htwo, hz] at v
  simpa using v

private theorem saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (h8 : padicValNat 2 n % 16 = 8) :
    ∃ R : Finset ℕ, R ⊆ n.primeFactors ∧
      (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) ∧
      (∀ p∈R, ¬257 ∣ p+1) ∧
      ((2^(padicValNat 2 n)+1)*2^18*∏ p ∈ R,(p+1) = 2^(padicValNat 2 n+1)*(3^6*257)*∏ p ∈ R,p) ∧
      (∑ p ∈ R,(p+1).factorization 3) ≤ 6 := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨sub,consumed⟩ := forced_subset hP bal h8
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ ({7,17,67,83,331,661,257,43,11} : Finset ℕ)
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ) := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^18*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*(3^6*257)*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),(p+1)) = 24626369560117248 := by decide +kernel
    have den : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),p) = 17600441976049009 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^11)*((∏ p ∈ R,(p+1))*24626369560117248) =
      2^(padicValNat 2 n+1)*3^11*((∏ p ∈ R,p)*17600441976049009) at bal
    nlinarith only [bal]
  exact ⟨R,fun _ hp => mem_of_mem_erase (mem_filter.mp (sdiff_subset hp)).1,hR,(fun p hp => consumed p (sdiff_subset hp)),E,
    saturated_three_budget (fun q hq => ⟨(hR q hq).1,
      fun eq => (hR q hq).2.2 (mem_insert.mpr (Or.inl eq))⟩) E⟩


/-- An exact weighted prime-path sieve for the residual support after the nine compulsory primes are canceled. -/
def H1 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 8 ≤ a →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R ∧ (19 ∈ R ∨ 31 ∈ R) ∧ (23 ∈ R ∨ 31 ∈ R) ∧ (19 ∈ R ∨ 23 ∈ R)

/-- Bound the exponent in the normalized balance when its residual support contains 5, 19 and 23. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 19 ∈ R → 23 ∈ R → a ≤ A

/-- Bound the exponent in the normalized balance when its residual support contains 5, 19 and 31. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 19 ∈ R → 31 ∈ R → a ≤ A

/-- Bound the exponent in the normalized balance when its residual support contains 5, 23 and 31. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 23 ∈ R → 31 ∈ R → a ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  rintro force ⟨A,first⟩ ⟨B,second⟩ ⟨C,third⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn unique he modEight lower sieve
  obtain ⟨R,_,prime,consumed,balance,budget⟩ := saturated hn unique he modEight
  obtain ⟨five,h19or31,h23or31,h19or23⟩ :=
    force (padicValNat 2 n) R (by omega) prime consumed balance budget
  by_cases h19 : 19 ∈ R
  · by_cases h23 : 23 ∈ R
    · exact (first _ R modEight lower sieve prime consumed balance budget five h19 h23).trans (le_max_left _ _)
    · have h31 := h23or31.resolve_left h23
      exact (second _ R modEight lower sieve prime consumed balance budget five h19 h31).trans
        ((le_max_left B C).trans (le_max_right A (max B C)))
  · have h23 := h19or23.resolve_left h19
    have h31 := h19or31.resolve_left h19
    exact (third _ R modEight lower sieve prime consumed balance budget five h23 h31).trans
      ((le_max_right B C).trans (le_max_right A (max B C)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2
