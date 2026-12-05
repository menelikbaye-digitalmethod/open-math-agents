import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3
-- Credit: @kaleidoKurt

/-!
Split the exponent-eleven, eight-modulo-sixteen case using the presence of 37.
The first hypothesis isolates three finite numerical certificates for forced
prime factors. When that hypothesis holds, 19 supplies the factor 5 in 19+1.
Canceling both primes leaves exactly five factors of 3, a single source for
19, and no remaining successor divisible by 5 or 257.

The nine-prime cancellation adapts PR #41536 and the six-prime balance
in PR #35627. The root normalization and prime-source rules are from the
merged ancestors. The November 28 desk note at 19:25 UTC suggested
divisibility by 19, and note #202472 established the remaining budget after
5 is fixed. H1 uses the general finite certificate checker from PR #42675.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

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


private theorem eleven_tail {a : ℕ} {R : Finset ℕ} (h19 : 19 ∈ R) (h8 : a%16=8)
    (hR : ∀ p∈R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
    (bal : (2^a+1)*2^18*(∏ p ∈ R,(p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R,p))
    :
    let T := R \ {5,19}
    (5 ∈ R ∧ 19 ∈ R) ∧
    (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) ∧
    (∀ p∈T, ¬5 ∣ p+1) ∧ (∃! p, p∈T ∧ 19 ∣ p+1) ∧
    (∑ p ∈ T,(p+1).factorization 3) = 5 := by
  let T := R \ {5,19}
  have hp (q : ℕ) (h : q∈R) := And.intro (hR q h).1 (hR q h).2.1
  have denom (c : ℕ) (hc : c.Prime) (hd : c ∣ 3^6*257) : c ∈ ({3,257}:Finset ℕ) := by
    rcases hc.dvd_mul.mp hd with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp h]
  obtain ⟨child,_,unique,_,_,_,_,_⟩ := facts hp denom bal
  have h5 := child 5 (by decide) (by decide) (by decide) 19 h19 (by decide)
  have sub : ({5,19}:Finset ℕ) ⊆ R := by simp [insert_subset_iff,h5,h19]
  have newbal : (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) := by
    have b := bal
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at b
    have num : (∏ p ∈ ({5,19}:Finset ℕ),(p+1))=120 := by decide
    have den : (∏ p ∈ ({5,19}:Finset ℕ),p)=95 := by decide
    rw [num,den] at b
    change (2^a+1)*2^18*((∏ p ∈ T,(p+1))*120) = 2^(a+1)*(3^6*257)*((∏ p ∈ T,p)*95) at b
    nlinarith only [b]
  have evenA : Even a := Nat.even_iff.mpr (by omega)
  have noSeed {p : ℕ} (pp : p.Prime) (hne : p ≠ 2) (hm : p%4 ≠ 1) : ¬p ∣ 2^a+1 := by
    intro h
    exact hm (mod_four_of_dvd_one_add_pow_even (p:=2) pp hne evenA (by simpa [add_comm] using h))
  refine ⟨⟨h5,h19⟩,newbal,?_,?_,?_⟩
  · intro p hpt hdiv
    have ep := unique 5 (by decide) (by decide) (by decide) p (sdiff_subset hpt) 19 h19 hdiv (by decide)
    exact (mem_sdiff.mp hpt).2 (by simp [ep])
  · have hdiv : 19 ∣ (2^a+1)*2^21*(∏ p ∈ T,(p+1)) := by
      rw [newbal]
      exact ((dvd_mul_left 19 (3^5*257)).mul_left _).mul_right _
    have pr19 : Nat.Prime 19 := by decide
    rcases pr19.dvd_mul.mp hdiv with h|h
    · rcases pr19.dvd_mul.mp h with s|tw
      · exact False.elim (noSeed pr19 (by decide) (by decide) s)
      · exact False.elim ((by decide : ¬19 ∣ 2) (pr19.dvd_of_dvd_pow tw))
    · obtain ⟨p,hm,dp⟩ := (Prime.dvd_finsetProd_iff pr19.prime _).mp h
      exact ⟨p,⟨hm,dp⟩,fun y hy => unique 19 pr19 (by decide) (by decide)
        y (sdiff_subset hy.1) p (sdiff_subset hm) hy.2 dp⟩
  · have seed3 := noSeed Nat.prime_three (by decide) (by decide)
    have zn (p : ℕ) (_ : p∈T) : p+1 ≠ 0 := by omega
    have zp (p : ℕ) (h : p∈T) : p ≠ 0 := (hp p (sdiff_subset h)).1.ne_zero
    have fzero (p : ℕ) (h : p∈T) : p.factorization 3 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro d
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (sdiff_subset h)).1).mp d
      exact (hR p (sdiff_subset h)).2.2 (mem_insert.mpr (Or.inl eq.symm))
    have ztwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
    have fv := congrArg (fun x : ℕ => x.factorization 3) newbal
    rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr zn),
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_prod_apply zn,Nat.factorization_eq_zero_of_not_dvd seed3,
      show (2^21 : ℕ).factorization 3 = 0 by exact Nat.factorization_eq_zero_of_not_dvd (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)),
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr zp),
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_prod_apply zp,ztwo, show (3^5*257*19:ℕ).factorization 3 = 5 by decide +kernel,
      sum_eq_zero fzero] at fv
    simpa [T] using fv

/-- Force 19 and, whenever 37 is absent, force both 23 and 31 in the normalized balance. -/
def H1 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    ((2^a+1)*2^18*(∏ p ∈ R,(p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R,p)) →
    (∑ p ∈ R,(p+1).factorization 3 ≤ 6) →
    19 ∈ R ∧ (37 ∉ R → 23 ∈ R ∧ 31 ∈ R)

/-- Bound the remaining exponent when 37 is present. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (T : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) →
    (∀ p ∈ T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) →
    (∃! p, p ∈ T ∧ 19 ∣ p+1) →
    (∑ p ∈ T,(p+1).factorization 3 = 5) →
    37 ∈ T → a ≤ A

/-- Bound the remaining exponent when 37 is absent and both 23 and 31 are present. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (T : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) →
    (∀ p ∈ T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) →
    (∃! p, p ∈ T ∧ 19 ∣ p+1) →
    (∑ p ∈ T,(p+1).factorization 3 = 5) →
    37 ∉ T → 23 ∈ T → 31 ∈ T → a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  rintro structural ⟨A,present⟩ ⟨B,absent⟩
  refine ⟨max A B, ?_⟩
  intro n hn unique he h8 lower sieve
  obtain ⟨R,_,prime,used,bal,budget⟩ := saturated hn unique he h8
  obtain ⟨h19,no37⟩ := structural _ R lower prime used bal budget
  let T := R \ {5,19}
  obtain ⟨_,newbal,no5,supplier,exactBudget⟩ := eleven_tail h19 h8 prime bal
  have valid (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ) := by
    obtain ⟨hr,nn⟩ := mem_sdiff.mp hp
    obtain ⟨pr,two,fixed⟩ := prime p hr
    refine ⟨pr,two,?_⟩
    simp only [mem_insert,mem_singleton,not_or] at fixed nn ⊢
    tauto
  have unused (p : ℕ) (hp : p ∈ T) := And.intro (no5 p hp) (used p (sdiff_subset hp))
  by_cases is37 : 37 ∈ T
  · exact (present _ T h8 lower sieve valid newbal unused supplier exactBudget is37).trans (le_max_left _ _)
  · have r37 : 37 ∉ R := fun h => is37 (mem_sdiff.mpr ⟨h,by decide⟩)
    obtain ⟨r23,r31⟩ := no37 r37
    have t23 : 23 ∈ T := mem_sdiff.mpr ⟨r23,by decide⟩
    have t31 : 31 ∈ T := mem_sdiff.mpr ⟨r31,by decide⟩
    exact (absent _ T h8 lower sieve valid newbal unused supplier exactBudget is37 t23 t31).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3
