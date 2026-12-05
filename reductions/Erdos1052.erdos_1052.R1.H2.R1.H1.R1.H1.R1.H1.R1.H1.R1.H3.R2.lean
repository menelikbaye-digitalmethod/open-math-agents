import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3
-- Credit: @ChristFollower873461

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2


-- Independent support reduction for the high Fermat-level tail.
-- The 3-adic budget, refined at leaves 11,17,23,47, forces 5 itself.
-- Since neither the seed nor the fixed kernel supplies it, 5 must have a
-- simple-prime supplier. If this is not 19, it is strictly larger than 19.


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen prime_dvd_prime_pow one_add_le_B B_anti mersenne_bound
   two_pow_of_no_odd_prime one_le_fact3 two_le_fact3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

set_option maxHeartbeats 2400000 in
theorem must_five {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (hm : 10 ≤ m)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) :
    5 ∈ P := by
  classical
  by_contra! h
  let C : Finset ℕ := {11,17,23,47}
  let B := fun p : ℕ => if p = 3 then (1 : ℚ) else if p ∈ C then
    (1+1/(p:ℚ)) * ((4*p:ℚ)/(4*p-2)) else ((p:ℚ)+1)/(p-1)
  have hb {p : ℕ} (hp : p ∈ P) : 1 + 1/(p:ℚ) ≤ B p ∧ B p ≤ ((p:ℚ)+1)/(p-1) := by
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
    simp only [B,if_neg hp3]
    split_ifs with hc
    · simp only [C,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> norm_num
    · exact ⟨one_add_le_B (hP _ hp).1.two_le,le_rfl⟩
  have h4 {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
      (hne : B c ≠ ((c:ℚ)+1)/(c-1)) : (1+1/(c:ℚ))*B p ≤ B c := by
    have hc3 : c ≠ 3 := fun e => h3 (e ▸ hc)
    have hcC : c ∈ C := by by_contra hh; exact hne (by simp [B,hc3,hh])
    have hl : 4*c-1 ≤ p := by
      have hcc := (hP _ hc).1
      have hpp := (hP _ hp).1
      have hp2 := (hP _ hp).2
      have hdbl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hcc (hP _ hc).2 hpp hp2 hd
      simp only [C,Finset.mem_insert,Finset.mem_singleton] at hcC
      have hodd := hpp.eq_two_or_odd.resolve_left hp2
      obtain ⟨k,hk⟩ := hd
      rcases hcC with rfl|rfl|rfl|rfl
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
    simp only [B,if_neg hc3,if_pos hcC]
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hcC
    rcases hcC with rfl|rfl|rfl|rfl <;> norm_num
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
  let D := fun q : ℕ => if q = 11 then (((8/7)/(41/40)) : ℚ) else if q = 17 then ((12/11)/(41/40)^2) else
    if q = 23 then ((16/15)/(41/40)) else if q = 47 then ((32/31)/(41/40)) else 1
  have D1 (q : ℕ) : 1 ≤ D q := by simp only [D]; split_ifs <;> norm_num
  let W : Finset ℕ := {11,17,23,47}
  have hD : ∏ q ∈ T, D q ≤ (((8/7)/(41/40)))*(((12/11)/(41/40)^2))*(((16/15)/(41/40)))*(((32/31)/(41/40))) := by
    have heq : ∏ q ∈ T, D q = ∏ q ∈ T.filter (fun q => q ∈ W), D q := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro q hq hmiss
      have hx : q ∉ W := fun h => hmiss (Finset.mem_filter.mpr ⟨hq,h⟩)
      simp only [W,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      simp [D,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
    rw [heq]
    have hsub : T.filter (fun q => q ∈ W) ⊆ W := fun q h => (Finset.mem_filter.mp h).2
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := D) hsub
      (fun q _ => (zero_le_one.trans (D1 q))) (fun q _ _ => D1 q)
    apply hle.trans
    norm_num [W,D,Finset.prod_insert]
  have hwt : ∏ q ∈ T, B q ≤ (41/40 : ℚ)^5*((((8/7)/(41/40)))*(((12/11)/(41/40)^2))*(((16/15)/(41/40)))*(((32/31)/(41/40)))) := by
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
            have h5 : q ≠ 5 := fun e => h (e ▸ hqP)
            have hprime (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (d : c ∣ q+1) : c = 3 :=
              Finset.mem_singleton.mp (hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 d)
            have hnf5 : ¬5 ∣ q+1 := fun hd => (by decide : 5 ≠ 3) (hprime 5 (by decide) (by decide) hd)
            have hnf7 : ¬7 ∣ q+1 := fun hd => (by decide : 7 ≠ 3) (hprime 7 (by decide) (by decide) hd)
            have hcase : q=11 ∨ q=17 ∨ q=23 ∨ q=47 ∨ q=53 ∨ q=71 := by
              have : q ≤ 80 := by omega
              interval_cases q <;> first | (norm_num at hp; done) | omega
            rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl
            all_goals first
              | (apply le_trans _ (mul_le_mul_of_nonneg_right hw1 (zero_le_one.trans (D1 _))); norm_num [B,C,D]; done)
              | (apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 41/40) (two_le_fact3 (by decide) (by decide))) (zero_le_one.trans (D1 _))); norm_num [B,C,D]; done)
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
  have hmer' : ∏ q ∈ M, B q ≤ (8388608 / 5803245 : ℚ) := by
    apply hmer.trans
    norm_num [B,C]
  have hs := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) B
  change (∏ q ∈ T, B q)*(∏ q ∈ M, B q) = _ at hs
  rw [← hs] at htop
  have h2m : (1024 : ℚ) ≤ 2^m := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  have hbase : 1+1/(2:ℚ)^m ≤ 1+1/1024 := by gcongr
  have hpos : ∀ q ∈ L, 0 ≤ B q := by
    intro q hq
    exact (show (0:ℚ) ≤ 1+1/(q:ℚ) by positivity).trans (hb (hL hq)).1
  have htm := mul_le_mul hwt hmer' (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1)) (by positivity)
  have ha := mul_le_mul (mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ ((1+3^5:ℕ):ℚ) / (3^5:ℕ)))
    htm (mul_nonneg (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))
      (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))) (by positivity)
  have habs := htop.trans ha
  norm_num at habs

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 1048576 ∣ padicValNat 2 n → 5 ∣ n →
    ¬7 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 1048576 ∣ padicValNat 2 n → 5 ∣ n →
    7 ∣ n → 19 ∣ n → padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 1048576 ∣ padicValNat 2 n → 5 ∣ n →
    7 ∣ n → ¬19 ∣ n → (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ 19 < q ∧ 5 ∣ q+1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A,x⟩ ⟨B,y⟩ ⟨C,z⟩
  refine ⟨max 9 (max A (max B C)), ?_⟩
  intro n h iff3 he hd
  by_cases small : padicValNat 2 n ≤ 9
  · exact small.trans (le_max_left _ _)
  have hm : 10 ≤ padicValNat 2 n := by omega
  have hn0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬2 ≤ n.factorization r := fun hh =>
      hr3 ((iff3 r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hp,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have five := must_five hp (by simp) hm E
  have hn5 := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp five).1)
  by_cases h7 : 7 ∣ n
  · by_cases h19 : 19 ∣ n
    · exact (y n h iff3 he hd hn5 h7 h19).trans (((le_max_left B C).trans (le_max_right A _)).trans (le_max_right 9 _))
    · have hs5 : ¬5 ∣ 2^(padicValNat 2 n)+1 := by
        obtain ⟨k,hk⟩ := (show 4 ∣ padicValNat 2 n from dvd_trans (by decide : 4 ∣ 1048576) hd)
        have hmod : (2^(padicValNat 2 n))%5 = 1 := by rw [hk,pow_mul,Nat.pow_mod]; norm_num
        omega
      have hprod := Finset.dvd_prod_of_mem (fun p : ℕ => p) five
      have hleft := hprod.mul_left (2^(padicValNat 2 n+1)*3^5)
      rw [← E] at hleft
      have prime5 : Nat.Prime 5 := by decide
      rcases prime5.dvd_mul.mp hleft with hx|hx
      · rcases prime5.dvd_mul.mp hx with hfirst|hsecond
        · exact (hs5 hfirst).elim
        · norm_num at hsecond
      · obtain ⟨q,hq,hq5⟩ := (Prime.dvd_finsetProd_iff prime5.prime _).mp hx
        have hqp := (hp q hq).1
        have hqn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
        have hbig : 19 < q := by
          by_contra! hl
          interval_cases q <;> first | (norm_num at hqp;done) | omega | contradiction
        exact (z n h iff3 he hd hn5 h7 h19 ⟨q,hqp,hqn,hbig,hq5⟩).trans
          (((le_max_right B C).trans (le_max_right A _)).trans (le_max_right 9 _))
  · exact (x n h iff3 he hd hn5 h7).trans ((le_max_left A _).trans (le_max_right 9 _))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2
