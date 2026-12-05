import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

-- uses note #193932

/-! Cancel the six simple primes forced by @studer's reduction #35627. The
remaining successors have a total three-adic valuation of at most eight.
A finite prime-path sieve, motivated by @VestigeClub's abundance approach
in team note 193932, separates the two possible supports for a uniform bound.
Credit: @npnelson. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

private theorem forced_subset {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p) : ({7,17,67,83,331,661} : Finset ℕ) ⊆ P := by
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have p67 := seed 67 (by norm_num) (by decide) (by decide) (by decide)
  have p661 := seed 661 (by norm_num) (by decide) (by decide) (by decide)
  have p331 := child 331 (by norm_num) (by decide) (by decide) _ p661 (by decide)
  have p83 := child 83 (by norm_num) (by decide) (by decide) _ p331 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p83 (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p67 (by decide)
  simp [insert_subset_iff, *]

private theorem saturated_three_budget {a : ℕ} {R : Finset ℕ} (hR : ∀ p ∈ R,p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^13*∏ p ∈ R,(p+1) = 2^(a+1)*3^8*∏ p ∈ R,p) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 8 := by
  have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*3^8*∏ p ∈ R,p := E ▸ dvd_mul_left _ _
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
    Nat.factorization_prod_apply hnq, Nat.factorization_pow_self Nat.prime_three, htwo, hz] at v
  simpa using v

private theorem saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) :
    ∃ R : Finset ℕ, R ⊆ n.primeFactors ∧
      (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,7,17,67,83,331,661} : Finset ℕ)) ∧
      ((2^(padicValNat 2 n)+1)*2^13*∏ p ∈ R,(p+1) = 2^(padicValNat 2 n+1)*3^8*∏ p ∈ R,p) ∧
      (∑ p ∈ R,(p+1).factorization 3) ≤ 8 := by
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
  let forced : Finset ℕ := {7,17,67,83,331,661}
  have sub : forced ⊆ _ := forced_subset hP bal
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ forced
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 forced := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^13*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*3^8*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ forced,(p+1)) = 180778493952 := by decide +kernel
    have den : (∏ p ∈ forced,p) = 144786913369 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^11)*((∏ p ∈ R,(p+1))*180778493952) =
      2^(padicValNat 2 n+1)*3^11*((∏ p ∈ R,p)*144786913369) at bal
    nlinarith only [bal]
  exact ⟨R,fun _ hp => mem_of_mem_erase (mem_filter.mp (sdiff_subset hp)).1,hR,E,
    saturated_three_budget (fun q hq => ⟨(hR q hq).1,
      fun eq => (hR q hq).2.2 (mem_insert.mpr (Or.inl eq))⟩) E⟩


/-- Finite path sieve after canceling 7, 17, 67, 83, 331 and 661. -/
def H1 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 12 ≤ a →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,7,17,67,83,331,661} : Finset ℕ)) →
    (2^a+1)*2^13*(∏ p ∈ R,(p+1)) = 2^(a+1)*3^8*(∏ p ∈ R,p) →
    (∑ p ∈ R,(p+1).factorization 3) ≤ 8 →
    5 ∈ R ∧ 11 ∈ R ∧ (19 ∈ R ∨ 23 ∈ R) ∧ (19 ∈ R ∨ 31 ∈ R) ∧ (23 ∈ R ∨ 31 ∈ R)

/-- Uniform odd-exponent bound for numbers divisible by 19. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 → 5 ∣ n → 11 ∣ n → 19 ∣ n → (23 ∣ n ∨ 31 ∣ n) →
    padicValNat 2 n ≤ A

/-- Uniform odd-exponent bound for numbers coprime to 19. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 → 5 ∣ n → 11 ∣ n → ¬19 ∣ n → 23 ∣ n → 31 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by
  rintro sieve ⟨A, bound19⟩ ⟨B, boundOther⟩
  refine ⟨max A B, ?_⟩
  intro n hn unique he _ _ _ _ lower _ odd _ _
  obtain ⟨R,sub,prime,balance,budget⟩ := saturated hn unique he
  have mem (q : ℕ) (hq : q ∈ R) : q ∣ n := Nat.dvd_of_mem_primeFactors (sub hq)
  have enough : 12 ≤ padicValNat 2 n := (by decide : 12 ≤ 1000^6).trans lower.le
  obtain ⟨five,eleven,a,b,c⟩ := sieve (padicValNat 2 n) R enough prime balance budget
  by_cases h : 19 ∣ n
  · exact (bound19 n hn unique he odd (mem 5 five) (mem 11 eleven) h (c.imp (mem 23) (mem 31))).trans
      (le_max_left A B)
  · have n19 : 19 ∉ R := fun hr => h (mem 19 hr)
    exact (boundOther n hn unique he odd (mem 5 five) (mem 11 eleven) h
      (mem 23 (a.resolve_left n19)) (mem 31 (b.resolve_left n19))).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3
