import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2

/-! If 3 is the only repeated odd prime and has exponent five, every unitary
perfect number is divisible by 7.
We adapt @ChristFollower873461's must_five argument from the parent
reduction and use the Graham prime-path estimate formalized by
@Dugongue and @adammcarter. With 7 absent the
Mersenne contribution drops, even after allowing 5 as a leaf.
The cases where the exponent of 2 is at most five are excluded by the
forced primes 61 and 31 and @adammcarter's dyadic budget. -/

namespace Erdos1052FiveNoSeven

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen prime_dvd_prime_pow one_add_le_B B_anti mersenne_bound facts kernel_balance_one
   two_pow_of_no_odd_prime one_le_fact3 two_le_fact3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

set_option maxHeartbeats 2400000 in
private theorem no_seven_impossible {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (h7 : 7 ∉ P) (hm : 6 ≤ m)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) :
    False := by
  classical
  let C : Finset ℕ := {5,11,17,23,47}
  let B := fun p : ℕ => if p = 3 ∨ p = 7 then (1 : ℚ) else if p ∈ C then
    (1+1/(p:ℚ)) * ((4*p:ℚ)/(4*p-2)) else ((p:ℚ)+1)/(p-1)
  have hb {p : ℕ} (hp : p ∈ P) : 1 + 1/(p:ℚ) ≤ B p ∧ B p ≤ ((p:ℚ)+1)/(p-1) := by
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
    have hp7 : p ≠ 7 := fun e => h7 (e ▸ hp)
    simp only [B, if_neg (not_or.mpr ⟨hp3, hp7⟩)]
    split_ifs with hc
    · simp only [C,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact ⟨one_add_le_B (hP _ hp).1.two_le,le_rfl⟩
  have h4 {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
      (hne : B c ≠ ((c:ℚ)+1)/(c-1)) : (1+1/(c:ℚ))*B p ≤ B c := by
    have hc3 : c ≠ 3 := fun e => h3 (e ▸ hc)
    have hc7 : c ≠ 7 := fun e => h7 (e ▸ hc)
    have hcC : c ∈ C := by by_contra hh; exact hne (by simp [B,hc3,hc7,hh])
    have hl : 4*c-1 ≤ p := by
      have hcc := (hP _ hc).1
      have hpp := (hP _ hp).1
      have hp2 := (hP _ hp).2
      have hdbl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hcc (hP _ hc).2 hpp hp2 hd
      simp only [C,Finset.mem_insert,Finset.mem_singleton] at hcC
      have hodd := hpp.eq_two_or_odd.resolve_left hp2
      obtain ⟨k,hk⟩ := hd
      rcases hcC with rfl|rfl|rfl|rfl|rfl
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 9 := by omega
        exact (by decide : ¬Nat.Prime 9) (hp' ▸ hpp)
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 21 := by omega
        exact (by decide : ¬Nat.Prime 21) (hp' ▸ hpp)
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 33 := by omega
        exact (by decide : ¬Nat.Prime 33) (hp' ▸ hpp)
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 45 := by omega
        exact (by decide : ¬Nat.Prime 45) (hp' ▸ hpp)
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 93 := by omega
        exact (by decide : ¬Nat.Prime 93) (hp' ▸ hpp)
    have ht : 2 ≤ 4*c-1 := by have := (hP _ hc).1.two_le; omega
    have hpB := (hb hp).2.trans (B_anti ht hl)
    apply (mul_le_mul_of_nonneg_left hpB (by positivity)).trans
    simp only [B, if_neg (not_or.mpr ⟨hc3, hc7⟩), if_pos hcC]
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hcC
    rcases hcC with rfl|rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨L,hL,hleaf,htop⟩ := master_gen hP (prime_dvd_prime_pow Nat.prime_three)
    (by decide) E B (fun p hp => hb hp) (fun p hp c hc hd _ hne => h4 hp hc hd hne)
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hT : T ⊆ P := (Finset.filter_subset _ _).trans hL
  have hw : ∑ q ∈ T, (q+1).factorization 3 ≤ 5 := by
    have hr := budget_kernel3 hP h3 E hT
    have hne : ∏ q ∈ T, (q+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (mul_ne_zero (by positivity) hne),
      Nat.factorization_mul (by positivity) hne, Finsupp.add_apply,
      Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply] at hr
    by_contra! hlarge
    apply hr
    change 5 + 1 ≤ (2 ^ m + 1).factorization 3 + ∑ i ∈ T, (i+1).factorization 3
    omega
  let D := fun q : ℕ => if q = 5 then (((4/3)/(41/40)) : ℚ)
    else if q = 11 then ((8/7)/(41/40)) else if q = 17 then ((12/11)/(41/40)^2) else
    if q = 23 then ((16/15)/(41/40)) else if q = 47 then ((32/31)/(41/40)) else 1
  have D1 (q : ℕ) : 1 ≤ D q := by simp only [D]; split_ifs <;> norm_num
  let W : Finset ℕ := {5,11,17,23,47}
  have hD : ∏ q ∈ T, D q ≤ ((4/3)/(41/40))*((8/7)/(41/40))*((12/11)/(41/40)^2)*((16/15)/(41/40))*((32/31)/(41/40)) := by
    have heq : ∏ q ∈ T, D q = ∏ q ∈ T.filter (fun q => q ∈ W), D q := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro q hq hmiss
      have hx : q ∉ W := fun h => hmiss (Finset.mem_filter.mpr ⟨hq,h⟩)
      simp only [W,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      simp [D,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2]
    rw [heq]
    have hsub : T.filter (fun q => q ∈ W) ⊆ W := fun q h => (Finset.mem_filter.mp h).2
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := D) hsub
      (fun q _ => (zero_le_one.trans (D1 q))) (fun q _ _ => D1 q)
    apply hle.trans
    norm_num [W,D,Finset.prod_insert]
  have hwt : ∏ q ∈ T, B q ≤ (41/40 : ℚ)^5*(((4/3)/(41/40))*((8/7)/(41/40))*((12/11)/(41/40)^2)*((16/15)/(41/40))*((32/31)/(41/40))) := by
    calc
      _ ≤ ∏ q ∈ T, ((41/40 : ℚ)^((q+1).factorization 3)*D q) := by
        apply Finset.prod_le_prod
        · intro q hq
          exact (show (0:ℚ) ≤ 1+1/(q:ℚ) by positivity).trans (hb (hT hq)).1
        · intro q hq
          have hd := (Finset.mem_filter.mp hq).2
          have hqP := hT hq
          have h1 := one_le_fact3 (by omega : q+1 ≠ 0) hd
          have hw1 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 41/40) h1
          by_cases large : 81 ≤ q
          · apply ((hb hqP).2.trans (B_anti (by decide) large)).trans
            exact le_trans (by norm_num : ((81:ℚ)+1)/(81-1) ≤ (41/40)^1*1)
              (mul_le_mul hw1 (D1 q) (by norm_num) (by positivity))
          · have hp := (hP q hqP).1
            have h2 := (hP q hqP).2
            have hprime (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (d : c ∣ q+1) : c = 3 :=
              Finset.mem_singleton.mp (hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 d)
            have hnf5 : ¬5 ∣ q+1 := fun hd => (by decide : 5 ≠ 3) (hprime 5 (by decide) (by decide) hd)
            have hnf7 : ¬7 ∣ q+1 := fun hd => (by decide : 7 ≠ 3) (hprime 7 (by decide) (by decide) hd)
            have hcase : q=5 ∨ q=11 ∨ q=17 ∨ q=23 ∨ q=47 ∨ q=53 ∨ q=71 := by
              have : q ≤ 80 := by omega
              interval_cases q <;> first | (norm_num at hp; done) | omega
            rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl
            all_goals first
              | (apply le_trans _ (mul_le_mul_of_nonneg_right hw1 (zero_le_one.trans (D1 _))); norm_num [B,C,D]; done)
              | (apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 41/40) (two_le_fact3 (by decide) (by decide))) (zero_le_one.trans (D1 _))); norm_num [B,C,D])
      _ = (41/40 : ℚ)^(∑ q ∈ T, (q+1).factorization 3) * ∏ q ∈ T, D q := by
        rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) hw) hD
        (Finset.prod_nonneg (fun q _ => zero_le_one.trans (D1 q))) (by positivity)
  have hmemb {q} (hq : q ∈ M) := hL (Finset.mem_filter.mp hq).1
  have hmer := mersenne_bound B M (fun q hq => (hP q (hmemb hq)).1)
    (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd => by
      have he := hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 hd
      have := Finset.mem_singleton.mp he
      subst c
      exact (Finset.mem_filter.mp hq).2 hd))
    (fun q hq => by
      exact ⟨(show (0:ℚ) < 1+1/(q:ℚ) by positivity).trans_le (hb (hmemb hq)).1,(hb (hmemb hq)).2⟩)
    (by norm_num [B,C])
  have hmer' : ∏ q ∈ M, B q ≤ (32/30 : ℚ)*(128/126)*(2048/2047) := by
    apply hmer.trans
    norm_num [B,C]
  have hs := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) B
  change (∏ q ∈ T, B q)*(∏ q ∈ M, B q) = _ at hs
  rw [← hs] at htop
  have h2m : (64 : ℚ) ≤ 2^m := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  have hbase : 1+1/(2:ℚ)^m ≤ 1+1/64 := by gcongr
  have hpos : ∀ q ∈ L, 0 ≤ B q := by
    intro q hq
    exact (show (0:ℚ) ≤ 1+1/(q:ℚ) by positivity).trans (hb (hL hq)).1
  have htm := mul_le_mul hwt hmer' (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1)) (by positivity)
  have ha := mul_le_mul (mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ ((1+3^5:ℕ):ℚ) / (3^5:ℕ)))
    htm (mul_nonneg (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))
      (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))) (by positivity)
  have habs := htop.trans ha
  norm_num at habs

private theorem kernel_balance_five {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))
    let m := padicValNat 2 n
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) =
        2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by
  have hn0 := h.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have not_repeated : ¬ 2 ≤ n.factorization r := fun exponent =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr exponent⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one h h3pf (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  exact ⟨hP, balance⟩

/-- If 3 is the only repeated odd prime and its exponent is 5, the absence of
7 implies that the exponent of 2 is at most 5. -/
theorem valuation_le_five {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (hseven : ¬7 ∣ n) : padicValNat 2 n ≤ 5 := by
  by_contra! large
  obtain ⟨hP, balance⟩ := kernel_balance_five h unique he
  exact no_seven_impossible hP (by simp) (by
    intro hmem
    exact hseven (Nat.dvd_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1))) (by omega) balance

/-- The original upper bound is a consequence of the bound at five. -/
theorem valuation_le_nine {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (hseven : ¬7 ∣ n) : padicValNat 2 n ≤ 9 :=
  (valuation_le_five h unique he hseven).trans (by decide)

/-- Seven divides every unitary perfect number whose only repeated odd prime
is 3 and whose exponent of 3 is five. -/
theorem seven_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) : 7 ∣ n := by
  by_contra hseven
  have upper := valuation_le_five h unique he hseven
  obtain ⟨hP, balance⟩ := kernel_balance_five h unique he
  have core := prime_dvd_prime_pow (e := 5) Nat.prime_three
  obtain ⟨successor, _, _, _, _, _, from_core, _⟩ := facts hP core balance
  have h61 := from_core 61 (by decide) (by decide) (by decide) (by decide)
  have h31 := successor 31 (by decide) (by decide) (by decide) 61 h61 (by decide)
  -- The factors 1+3^5, 61+1, and 31+1 contribute eight powers of 2.
  have two_factors : ({61, 31} : Finset ℕ) ⊆
      (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ)) ∧
      2 ^ 6 ∣ ∏ p ∈ ({61, 31} : Finset ℕ), (p + 1) :=
    ⟨Finset.insert_subset h61 (Finset.singleton_subset_iff.mpr h31), by decide⟩
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.two_budget hP balance
    (by decide) two_factors (by omega)

end Erdos1052FiveNoSeven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2.H1 :=
  ⟨0, fun _ h unique he _ _ hseven =>
    False.elim (hseven (Erdos1052FiveNoSeven.seven_dvd h unique he))⟩
