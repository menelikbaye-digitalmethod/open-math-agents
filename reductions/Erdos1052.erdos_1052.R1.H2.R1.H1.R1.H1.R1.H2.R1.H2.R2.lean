import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-! The simple prime chains in the exponent-13 reduction #9734 leave the
ratio 2^15/3^9 after cancellation. If 11 and 23 are both absent, the
remaining leaves admit six improved Graham predecessor weights. The product
of these bounds is too small to satisfy the unitary-perfect balance. -/
namespace OMA.E1052.Thirteen

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

private theorem forced_subset {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*∏ p ∈ P,(p+1) = 2^(a+1)*3^13*∏ p ∈ P,p) : ({5,7,13,17,19,103,617,398581} : Finset ℕ) ⊆ P := by
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have p398581 := seed 398581 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p19 := child 19 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p617 := child 617 (by norm_num) (by decide) (by decide) _ p398581 (by decide)
  have p103 := child 103 (by norm_num) (by decide) (by decide) _ p617 (by decide)
  have p13 := child 13 (by norm_num) (by decide) (by decide) _ p103 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p13 (by decide)
  have p5 := child 5 (by norm_num) (by decide) (by decide) _ p19 (by decide)
  simp [insert_subset_iff, *]

theorem saturated_three_budget {a : ℕ} {R : Finset ℕ} (hR : ∀ p ∈ R,p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^15*∏ p ∈ R,(p+1) = 2^(a+1)*3^9*∏ p ∈ R,p) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 9 := by
  have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*3^9*∏ p ∈ R,p := E ▸ dvd_mul_left _ _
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

theorem saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) :
    ∃ R : Finset ℕ, R ⊆ n.primeFactors ∧
      (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
      ((2^(padicValNat 2 n)+1)*2^15*∏ p ∈ R,(p+1) = 2^(padicValNat 2 n+1)*3^9*∏ p ∈ R,p) ∧
      (∑ p ∈ R,(p+1).factorization 3) ≤ 9 := by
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
  let forced : Finset ℕ := {5,7,13,17,19,103,617,398581}
  have sub : forced ⊆ _ := forced_subset hP bal
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ forced
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 forced := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^15*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*3^9*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ forced,(p+1)) = 6197424864583680 := by decide +kernel
    have den : (∏ p ∈ forced,p) = 3722655948517415 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^13)*((∏ p ∈ R,(p+1))*6197424864583680) =
      2^(padicValNat 2 n+1)*3^13*((∏ p ∈ R,p)*3722655948517415) at bal
    nlinarith only [bal]
  exact ⟨R,fun _ hp => mem_of_mem_erase (mem_filter.mp (sdiff_subset hp)).1,hR,E,
    saturated_three_budget (fun q hq => ⟨(hR q hq).1,
      fun eq => (hR q hq).2.2 (mem_insert.mpr (Or.inl eq))⟩) E⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti one_add_le_B step_ge)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen mersenne_bound zleaf_form)

theorem residual_obstruction {a : ℕ} {R : Finset ℕ} (ha : 8 ≤ a)
    (primes : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (balance : (2^a+1)*2^15*(∏ p ∈ R, (p+1)) = 2^(a+1)*3^9*(∏ p ∈ R, p))
    (budget : (∑ p ∈ R, (p+1).factorization 3) ≤ 9) : 11 ∈ R ∨ 23 ∈ R := by
  classical
  let ratio (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)
  let weight (p : ℕ) : ℚ :=
    if p = 47 then 36/35 else
    if p = 53 then 36/35 else
    if p = 71 then 48/47 else
    if p = 107 then 81/80 else
    if p = 191 then 176/175 else
    if p = 383 then 256/255 else ratio p
  let slope : ℚ := 801/799
  let bonus (p : ℕ) : ℚ :=
    if p = 47 then 1027/1000 else
    if p = 53 then 1021/1000 else
    if p = 71 then 1017/1000 else
    if p = 107 then 1005/1000 else
    if p = 191 then 1004/1000 else
    if p = 383 then 1002/1000 else 1

  have wb {p : ℕ} (hp : p.Prime) :
      1 + 1/(p:ℚ) ≤ weight p ∧ weight p ≤ ratio p := by
    dsimp only [weight]
    split_ifs with h h h h h h <;> first | (subst p; norm_num [ratio]) | exact ⟨one_add_le_B hp.two_le, le_rfl⟩
  have bonus_one (p : ℕ) : 1 ≤ bonus p := by
    unfold bonus
    split_ifs <;> norm_num

  have small_leaf_certificate :
      ∀ k : Fin 10, ∀ j : Fin 7, 0 < k.val → 0 < j.val →
      let q := 2^k.val * 3^j.val - 1
      q < 800 → q.Prime → q ∉ ({5,11,17,23} : Finset ℕ) →
      weight q ≤ bonus q * slope^j.val := by
    dsimp [weight, ratio, bonus, slope]
    decide +kernel

  have leaf_ratio {q k j : ℕ} (hq : q.Prime) (avoid : q ∉ ({5,11,17,23} : Finset ℕ))
      (hk : 1 ≤ k) (hj : 1 ≤ j) (eq : q+1 = 2^k * 3^j) :
      weight q ≤ bonus q * slope^((q+1).factorization 3) := by
    have jle : j ≤ (q+1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (eq ▸ dvd_mul_left _ _)
    have sm : weight q ≤ bonus q * slope^j := by
      by_cases low : q < 800
      · have hk' : k < 10 := by
          by_contra! h
          have a := Nat.pow_le_pow_right (by decide : 0 < 2) h
          have b : 2^k ≤ 2^k * 3^j := Nat.le_mul_of_pos_right _ (by positivity)
          omega
        have hj' : j < 7 := by
          by_contra! h
          have a := Nat.pow_le_pow_right (by decide : 0 < 3) h
          have b : 3^j ≤ 2^k * 3^j := Nat.le_mul_of_pos_left _ (by positivity)
          omega
        have h := small_leaf_certificate ⟨k,hk'⟩ ⟨j,hj'⟩ hk hj
        simpa only [← eq, Nat.add_sub_cancel] using h
          (by simpa only [← eq, Nat.add_sub_cancel] using low)
          (by simpa only [← eq, Nat.add_sub_cancel] using hq)
          (by simpa only [← eq, Nat.add_sub_cancel] using avoid)
      · have b := B_anti (by decide : 2 ≤ 800) (by omega : 800 ≤ q)
        calc weight q ≤ ratio q := (wb hq).2
             _ ≤ slope := b.trans_eq (by norm_num [slope])
             _ ≤ slope^j := by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1 ≤ slope) hj
             _ ≤ bonus q * slope^j := le_mul_of_one_le_left (by positivity) (bonus_one q)
    exact sm.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : 1 ≤ slope) jle) (by linarith [bonus_one q]))

  have bonus_product (S : Finset ℕ) :
      (∏ q ∈ S, bonus q) ≤ (1027/1000)*(1021/1000)*(1017/1000)*(1005/1000)*(1004/1000)*(1002/1000) := by
    let T : Finset ℕ := {47,53,71,107,191,383}
    have keep : (∏ q ∈ S ∩ T, bonus q) = ∏ q ∈ S, bonus q := by
      refine Finset.prod_subset Finset.inter_subset_left ?_
      intro q hS hnot
      have outside : q ∉ T := fun h => hnot (Finset.mem_inter.mpr ⟨hS,h⟩)
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at outside
      simp [bonus, outside.1, outside.2.1, outside.2.2.1, outside.2.2.2.1, outside.2.2.2.2.1, outside.2.2.2.2.2]
    rw [← keep]
    apply (Finset.prod_le_prod_of_subset_of_one_le (f := bonus) Finset.inter_subset_right
      (fun q _ => (by linarith [bonus_one q] : 0 ≤ bonus q)) (fun q _ _ => bonus_one q)).trans
    norm_num [T, Finset.prod_insert, bonus]

  by_contra! absent
  have hprime (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 := ⟨(primes p hp).1,(primes p hp).2.1⟩
  have avoid (p : ℕ) (hp : p ∈ R) : p ∉ ({5,11,17,23} : Finset ℕ) := by
    have exc := (primes p hp).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at exc ⊢
    exact ⟨exc.2.1, fun e => absent.1 (e ▸ hp), exc.2.2.2.2.1, fun e => absent.2 (e ▸ hp)⟩
  have hpos (p : ℕ) (hp : p ∈ R) : 0 < ratio p := by
    have h : (1:ℚ) < p := by exact_mod_cast (hprime p hp).1.one_lt
    exact div_pos (by linarith) (by linarith)
  obtain ⟨L, sub, leaf, mass⟩ := master_gen (N := {3}) (K := 3^9) (K' := 2^15) hprime
    (fun q hq hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      (hq.dvd_of_dvd_pow hd))) (by decide) balance weight
    (fun p hp => wb (hprime p hp).1) (by
      intro p hp c _ hdvd _ hne
      have prime := (hprime p hp).1
      have upper := (wb prime).2
      by_cases h47 : c = 47
      · subst c
        have far : 281 ≤ p := by
          by_contra! small
          obtain ⟨j,hj⟩ := hdvd
          have near : j < 6 := by omega
          have bad := (by decide +kernel : ∀ i : Fin 6, ¬(47*i.val-1).Prime) ⟨j,near⟩
          exact bad (by simpa only [← hj, Nat.add_sub_cancel] using prime)
        exact step_ge (t := 281) (by decide) far upper (by norm_num [weight])
      by_cases h53 : c = 53
      · subst c
        have far : 211 ≤ p := by
          by_contra! small
          obtain ⟨j,hj⟩ := hdvd
          have near : j < 4 := by omega
          have bad := (by decide +kernel : ∀ i : Fin 4, ¬(53*i.val-1).Prime) ⟨j,near⟩
          exact bad (by simpa only [← hj, Nat.add_sub_cancel] using prime)
        exact step_ge (t := 211) (by decide) far upper (by norm_num [weight])
      by_cases h71 : c = 71
      · subst c
        have far : 283 ≤ p := by
          by_contra! small
          obtain ⟨j,hj⟩ := hdvd
          have near : j < 4 := by omega
          have bad := (by decide +kernel : ∀ i : Fin 4, ¬(71*i.val-1).Prime) ⟨j,near⟩
          exact bad (by simpa only [← hj, Nat.add_sub_cancel] using prime)
        exact step_ge (t := 283) (by decide) far upper (by norm_num [weight])
      by_cases h107 : c = 107
      · subst c
        have far : 641 ≤ p := by
          by_contra! small
          obtain ⟨j,hj⟩ := hdvd
          have near : j < 6 := by omega
          have bad := (by decide +kernel : ∀ i : Fin 6, ¬(107*i.val-1).Prime) ⟨j,near⟩
          exact bad (by simpa only [← hj, Nat.add_sub_cancel] using prime)
        exact step_ge (t := 641) (by decide) far upper (by norm_num [weight])
      by_cases h191 : c = 191
      · subst c
        have far : 4201 ≤ p := by
          by_contra! small
          obtain ⟨j,hj⟩ := hdvd
          have near : j < 22 := by omega
          have bad := (by intro i; fin_cases i <;> norm_num : ∀ i : Fin 22, ¬(191*i.val-1).Prime) ⟨j,near⟩
          exact bad (by simpa only [← hj, Nat.add_sub_cancel] using prime)
        exact step_ge (t := 4201) (by decide) far upper (by norm_num [weight])
      by_cases h383 : c = 383
      · subst c
        have far : 1531 ≤ p := by
          by_contra! small
          obtain ⟨j,hj⟩ := hdvd
          have near : j < 4 := by omega
          have bad := (by decide +kernel : ∀ i : Fin 4, ¬(383*i.val-1).Prime) ⟨j,near⟩
          exact bad (by simpa only [← hj, Nat.add_sub_cancel] using prime)
        exact step_ge (t := 1531) (by decide) far upper (by norm_num [weight])
      exact (hne (by simp [weight, ratio, h47, h53, h71, h107, h191, h383])).elim)
  let M := L.filter (fun q => ∃ j : ℕ, q+1 = 2^j)
  let U := L.filter (fun q => ¬∃ j : ℕ, q+1 = 2^j)
  let mw (q : ℕ) : ℚ := if q ∈ ({3,7} : Finset ℕ) then 1 else ratio q
  have mval {q : ℕ} (hq : q ∈ M) : mw q = ratio q := by
    have exc := (primes q (sub (Finset.mem_filter.mp hq).1)).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at exc
    simp [mw, exc.1, exc.2.2.1]
  have mers : (∏ q ∈ M, ratio q) ≤ (32/30)*(128/126)*(2048/2047) := by
    rw [← Finset.prod_congr rfl (fun q hq => mval hq)]
    have b := mersenne_bound mw M
      (fun q hq => (hprime q (sub (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => by rw [mval hq]; exact ⟨hpos q (sub (Finset.mem_filter.mp hq).1), le_rfl⟩)
      (by norm_num [mw, ratio])
    norm_num [mw,ratio] at b ⊢
    exact b
  have wpos (q : ℕ) (hq : q ∈ R) : 0 < weight q := lt_of_lt_of_le (by positivity) (wb (hprime q hq).1).1
  have mers_w : (∏ q ∈ M, weight q) ≤ (32/30)*(128/126)*(2048/2047) :=
    (Finset.prod_le_prod (fun q hq => (wpos q (sub (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (wb (hprime q (sub (Finset.mem_filter.mp hq).1)).1).2)).trans mers
  have smooth :
      (∏ q ∈ U, weight q) ≤ (1027/1000)*(1021/1000)*(1017/1000)*(1005/1000)*(1004/1000)*(1002/1000)*slope^9 := by
    have us : U ⊆ R := (Finset.filter_subset ..).trans sub
    calc
      (∏ q ∈ U, weight q) ≤ ∏ q ∈ U, (bonus q * slope^((q+1).factorization 3)) := by
        apply Finset.prod_le_prod (fun q hq => (wpos q (us hq)).le)
        intro q hq
        obtain ⟨hqL, hm⟩ := Finset.mem_filter.mp hq
        obtain ⟨k,j,hk,hj,eq⟩ := zleaf_form Nat.prime_three (by decide)
          (hprime q (us hq)).1 (hprime q (us hq)).2 (leaf q hqL) hm
        exact leaf_ratio (hprime q (us hq)).1 (avoid q (us hq)) hk hj eq
      _ = (∏ q ∈ U, bonus q) * slope^(∑ q ∈ U, (q+1).factorization 3) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul (bonus_product _) (pow_le_pow_right₀ (by norm_num : 1 ≤ slope)
        ((Finset.sum_le_sum_of_subset us).trans budget)) (by positivity) (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ j : ℕ, q+1 = 2^j) weight] at mass
  have total := mul_le_mul mers_w smooth
    (Finset.prod_nonneg (fun q hq => (wpos q (sub (Finset.mem_filter.mp hq).1)).le)) (by norm_num)
  have pow : (2:ℚ)^8 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have upper := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^8) pow
  have sz := mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_left upper 1)
    (by norm_num : (0:ℚ) ≤ ((2^15:ℕ):ℚ)/(3^9:ℕ))) total
    (mul_nonneg (Finset.prod_nonneg fun q hq => (wpos q (sub (Finset.mem_filter.mp hq).1)).le)
      (Finset.prod_nonneg fun q hq => (wpos q (sub (Finset.mem_filter.mp hq).1)).le))
    (by norm_num)
  rw [add_comm (1 / (2:ℚ)^a) 1] at sz
  have impossible := mass.trans sz
  norm_num [slope] at impossible


theorem eleven_or_twenty_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) : 11 ∣ n ∨ 23 ∣ n := by
  obtain ⟨R, sub, primes, balance, budget⟩ := saturated hn unique he
  let a := padicValNat 2 n
  have hd : 2^15 ∣ 2^(a+1)*3^9*∏ q ∈ R, q := by
    rw [← balance]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hnq (q : ℕ) (hq : q ∈ R) := (primes q hq).1.ne_zero
  have hnp : (∏ q ∈ R, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by norm_num : 2^15 ≠ 0) (by positivity)).mpr hd 2
  have hz : ∑ q ∈ R, q.factorization 2 = 0 := Finset.sum_eq_zero fun q hq =>
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (primes q hq).2.1
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (primes q hq).1).mp hd).symm)
  have h3 : (3^9).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_pow_self Nat.prime_two, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, Nat.factorization_pow_self Nat.prime_two, hz, h3] at v
  exact (residual_obstruction (show 8 ≤ a by omega) primes balance budget).imp
    (fun h => Nat.dvd_of_mem_primeFactors (sub h)) (fun h => Nat.dvd_of_mem_primeFactors (sub h))

end OMA.E1052.Thirteen

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2

/-- Bound the exponent of 2 when 11 divides the unitary perfect number. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159, 173, 181, 200,
        213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296, 301, 305, 309, 311, 327,
        329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    11 ∣ n → padicValNat 2 n ≤ A

/-- Bound the exponent of 2 when 23 divides the unitary perfect number and 11 does not. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159, 173, 181, 200,
        213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296, 301, 305, 309, 311, 327,
        329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    23 ∣ n → ¬ 11 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A, h₁₁⟩ ⟨B, h₂₃⟩
  refine ⟨max A B, fun n hn unique he first second third => ?_⟩
  by_cases h : 11 ∣ n
  · exact (h₁₁ n hn unique he first second third h).trans (le_max_left _ _)
  · have h' := (OMA.E1052.Thirteen.eleven_or_twenty_three hn unique he).resolve_left h
    exact (h₂₃ n hn unique he first second third h' h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2
