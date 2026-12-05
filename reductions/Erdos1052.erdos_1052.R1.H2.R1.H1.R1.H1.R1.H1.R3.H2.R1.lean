import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H2
-- Credit: @cole-dexter

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1

-- Three forced primes in the exponent-five kernel.
-- Setting: P is the set of simple odd primes of a unitary perfect number with
-- 3^5 exactly dividing it, m is the exponent of 2 (m at least 10), and
--   (2^m+1) * (1+3^5) * prod (p+1) = 2^(m+1) * 3^5 * prod p.
-- Every prime c of P other than 61 and the divisors of 2^m+1 has exactly one
-- supplier p in P with c dividing p+1. The weight method of the ancestor
-- reduction (master_gen) bounds the abundancy product by a product of weights
-- over the leaves (primes q of P with q+1 = 2^a 3^b); the 3-adic budget gives
-- sum of v_3(q+1) at most 5 over the leaves, and mersenne_bound handles the
-- leaves q+1 = 2^a. The weights are sharpened by following forced suppliers
-- (for instance the supplier of 11 is at least 43 since 21 is composite, and
-- 61 divides 1+3^5 so the chain 31, 61 stops).
--   must_five   : 5 is in P            (total weight 1.9404 < 2)
--   must_seven  : 7 is in P            (total weight 1.8931 < 2)
--   must_eleven : 19 not in P implies 11 in P   (total weight 1.98667 < 2)
-- must_five was first proved by @ChristFollower873461 (in the reduction
-- R1.H1.R1.H3.R2 of a sibling branch, not importable here); it is re-proved with
-- the weight table used for the other two. must_eleven is new; must_seven also appears in upstream PR 46272.
-- No congruence or sieve hypothesis on m is used. The step is thereby reduced
-- to the two branches (5, 7, 19 all divide n) and (5, 7, 11 divide n, 19 does not).

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen facts prime_dvd_prime_pow one_add_le_B B_anti mersenne_bound
   two_pow_of_no_odd_prime one_le_fact3 two_le_fact3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

set_option maxHeartbeats 4000000 in
theorem must_five {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (hm : 10 ≤ m)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    : 5 ∈ P := by
  classical
  by_contra! h
  let C : Finset ℕ := {11,17,23,47,31,61}
  let B := fun p : ℕ => if p = 3 then (1 : ℚ)
    else if p = 11 then (12/11)*(44/42)
    else if p = 17 then (18/17)*(68/66)
    else if p = 23 then (24/23)*(138/136)
    else if p = 47 then (48/47)*(282/280)
    else if p = 31 then (32/31)*(62/61)
    else if p = 61 then 62/61
    else ((p:ℚ)+1)/(p-1)
  have hb {p : ℕ} (hp : p ∈ P) : 1 + 1/(p:ℚ) ≤ B p ∧ B p ≤ ((p:ℚ)+1)/(p-1) := by
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
    simp only [B,if_neg hp3]
    split_ifs with a1 a2 a3 a4 a5 a6
    · subst a1; norm_num
    · subst a2; norm_num
    · subst a3; norm_num
    · subst a4; norm_num
    · subst a5; norm_num
    · subst a6; norm_num
    · exact ⟨one_add_le_B (hP _ hp).1.two_le,le_rfl⟩
  have hfin {p : ℕ} (hp : p ∈ P) {a : ℕ} (ha : 2 ≤ a) (hl : a ≤ p) :
      B p ≤ ((a:ℚ)+1)/((a:ℚ)-1) := (hb hp).2.trans (B_anti ha hl)
  obtain ⟨-, -, -, -, -, -, -, no61⟩ := facts hP (prime_dvd_prime_pow (z := 3) (by norm_num)) E
  have h4 {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
      (hne : B c ≠ ((c:ℚ)+1)/(c-1)) : (1+1/(c:ℚ))*B p ≤ B c := by
    have hc3 : c ≠ 3 := fun e => h3 (e ▸ hc)
    have hcC : c ∈ C := by
      by_contra hh
      simp only [C,Finset.mem_insert,Finset.mem_singleton,not_or] at hh
      obtain ⟨a1,a2,a3,a4,a5,a6⟩ := hh
      exact hne (by simp only [B,if_neg hc3,if_neg a1,if_neg a2,if_neg a3,if_neg a4,if_neg a5,if_neg a6])
    have hpp := (hP _ hp).1
    have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left (hP _ hp).2
    have hd0 := hd
    obtain ⟨k,hk⟩ := hd
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hcC
    rcases hcC with rfl|rfl|rfl|rfl|rfl|rfl
    · -- c = 11
      have hl : 43 ≤ p := by
        by_contra! hh
        have : p = 21 := by omega
        rcases this with rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 17
      have hl : 67 ≤ p := by
        by_contra! hh
        have : p = 33 := by omega
        rcases this with rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 23
      have hl : 137 ≤ p := by
        by_contra! hh
        have : p = 45 ∨ p = 91 := by omega
        rcases this with rfl|rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 47
      have hl : 281 ≤ p := by
        by_contra! hh
        have : p = 93 ∨ p = 187 := by omega
        rcases this with rfl|rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 31
      have hl : p = 61 ∨ 123 ≤ p := by
        omega
      rcases hl with rfl|hl
      · norm_num [B]
      · exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 61
      exact absurd hd0 (no61 61 (by norm_num) (by decide) (by decide) (by norm_num) p hp)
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
  let D := fun q : ℕ => if q = 11 then ((((12/11)*(44/42))/(41/40)) : ℚ) else if q = 17 then ((((18/17)*(68/66))/(41/40)^2) : ℚ) else if q = 23 then ((((24/23)*(138/136))/(41/40)) : ℚ) else if q = 47 then ((((48/47)*(282/280))/(41/40)) : ℚ) else 1
  have D1 (q : ℕ) : 1 ≤ D q := by simp only [D]; split_ifs <;> norm_num
  let W : Finset ℕ := {11,17,23,47}
  have hD : ∏ q ∈ T, D q ≤ (((12/11)*(44/42))/(41/40))*(((18/17)*(68/66))/(41/40)^2)*(((24/23)*(138/136))/(41/40))*(((48/47)*(282/280))/(41/40)) := by
    have heq : ∏ q ∈ T, D q = ∏ q ∈ T.filter (fun q => q ∈ W), D q := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro q hq hmiss
      have hx : q ∉ W := fun h => hmiss (Finset.mem_filter.mpr ⟨hq,h⟩)
      simp only [W,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      obtain ⟨x1,x2,x3,x4⟩ := hx
      simp [D,x1,x2,x3,x4]
    rw [heq]
    have hsub : T.filter (fun q => q ∈ W) ⊆ W := fun q h => (Finset.mem_filter.mp h).2
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := D) hsub
      (fun q _ => (zero_le_one.trans (D1 q))) (fun q _ _ => D1 q)
    apply hle.trans
    norm_num [W,D,Finset.prod_insert]
  have hwt : ∏ q ∈ T, B q ≤ (41/40 : ℚ)^5*((((12/11)*(44/42))/(41/40))*(((18/17)*(68/66))/(41/40)^2)*(((24/23)*(138/136))/(41/40))*(((48/47)*(282/280))/(41/40))) := by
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
            have hex : q ≠ 5 := fun e => h (e ▸ hqP)
            have hprime (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (d : c ∣ q+1) : c = 3 :=
              Finset.mem_singleton.mp (hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 d)
            have hnf5 : ¬5 ∣ q+1 := fun hd => (by decide : 5 ≠ 3) (hprime 5 (by decide) (by decide) hd)
            have hnf7 : ¬7 ∣ q+1 := fun hd => (by decide : 7 ≠ 3) (hprime 7 (by decide) (by decide) hd)
            have hcase : q=11 ∨ q=17 ∨ q=23 ∨ q=47 ∨ q=53 ∨ q=71 := by
              have : q ≤ 80 := by omega
              interval_cases q <;> first | (norm_num at hp; done) | omega
            rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl
            all_goals first
              | (apply le_trans _ (mul_le_mul_of_nonneg_right hw1 (zero_le_one.trans (D1 _))); norm_num [B,D]; done)
              | (apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 41/40) (two_le_fact3 (by decide) (by decide))) (zero_le_one.trans (D1 _))); norm_num [B,D]; done)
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
    (by norm_num [B])
  have hmer' : ∏ q ∈ M, B q ≤ ((8/6)*((32/31)*(62/61))*(128/126)*(2048/2047) : ℚ) := by
    apply hmer.trans
    norm_num [B]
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

set_option maxHeartbeats 4000000 in
theorem must_seven {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (hm : 10 ≤ m)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    : 7 ∈ P := by
  classical
  by_contra! h
  let C : Finset ℕ := {5,11,17,23,47,31,61}
  let B := fun p : ℕ => if p = 3 then (1 : ℚ)
    else if p = 7 then 1
    else if p = 5 then (6/5)*(20/18)
    else if p = 11 then (12/11)*(44/42)
    else if p = 17 then (18/17)*(68/66)
    else if p = 23 then (24/23)*(138/136)
    else if p = 47 then (48/47)*(282/280)
    else if p = 31 then (32/31)*(62/61)
    else if p = 61 then 62/61
    else ((p:ℚ)+1)/(p-1)
  have hb {p : ℕ} (hp : p ∈ P) : 1 + 1/(p:ℚ) ≤ B p ∧ B p ≤ ((p:ℚ)+1)/(p-1) := by
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
    have hp7 : p ≠ 7 := fun e => h (e ▸ hp)
    simp only [B,if_neg hp3,if_neg hp7]
    split_ifs with a1 a2 a3 a4 a5 a6 a7
    · subst a1; norm_num
    · subst a2; norm_num
    · subst a3; norm_num
    · subst a4; norm_num
    · subst a5; norm_num
    · subst a6; norm_num
    · subst a7; norm_num
    · exact ⟨one_add_le_B (hP _ hp).1.two_le,le_rfl⟩
  have hfin {p : ℕ} (hp : p ∈ P) {a : ℕ} (ha : 2 ≤ a) (hl : a ≤ p) :
      B p ≤ ((a:ℚ)+1)/((a:ℚ)-1) := (hb hp).2.trans (B_anti ha hl)
  obtain ⟨-, -, -, -, -, -, -, no61⟩ := facts hP (prime_dvd_prime_pow (z := 3) (by norm_num)) E
  have h4 {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
      (hne : B c ≠ ((c:ℚ)+1)/(c-1)) : (1+1/(c:ℚ))*B p ≤ B c := by
    have hc3 : c ≠ 3 := fun e => h3 (e ▸ hc)
    have hc7 : c ≠ 7 := fun e => h (e ▸ hc)
    have hcC : c ∈ C := by
      by_contra hh
      simp only [C,Finset.mem_insert,Finset.mem_singleton,not_or] at hh
      obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := hh
      exact hne (by simp only [B,if_neg hc3,if_neg hc7,if_neg a1,if_neg a2,if_neg a3,if_neg a4,if_neg a5,if_neg a6,if_neg a7])
    have hpp := (hP _ hp).1
    have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left (hP _ hp).2
    have hd0 := hd
    obtain ⟨k,hk⟩ := hd
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hcC
    rcases hcC with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · -- c = 5
      have hl : 19 ≤ p := by
        by_contra! hh
        have : p = 9 := by omega
        rcases this with rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 11
      have hl : 43 ≤ p := by
        by_contra! hh
        have : p = 21 := by omega
        rcases this with rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 17
      have hl : 67 ≤ p := by
        by_contra! hh
        have : p = 33 := by omega
        rcases this with rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 23
      have hl : 137 ≤ p := by
        by_contra! hh
        have : p = 45 ∨ p = 91 := by omega
        rcases this with rfl|rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 47
      have hl : 281 ≤ p := by
        by_contra! hh
        have : p = 93 ∨ p = 187 := by omega
        rcases this with rfl|rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 31
      have hl : p = 61 ∨ 123 ≤ p := by
        omega
      rcases hl with rfl|hl
      · norm_num [B]
      · exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 61
      exact absurd hd0 (no61 61 (by norm_num) (by decide) (by decide) (by norm_num) p hp)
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
  let D := fun q : ℕ => if q = 5 then ((((6/5)*(20/18))/(41/40)) : ℚ) else if q = 11 then ((((12/11)*(44/42))/(41/40)) : ℚ) else if q = 17 then ((((18/17)*(68/66))/(41/40)^2) : ℚ) else if q = 23 then ((((24/23)*(138/136))/(41/40)) : ℚ) else if q = 47 then ((((48/47)*(282/280))/(41/40)) : ℚ) else 1
  have D1 (q : ℕ) : 1 ≤ D q := by simp only [D]; split_ifs <;> norm_num
  let W : Finset ℕ := {5,11,17,23,47}
  have hD : ∏ q ∈ T, D q ≤ (((6/5)*(20/18))/(41/40))*(((12/11)*(44/42))/(41/40))*(((18/17)*(68/66))/(41/40)^2)*(((24/23)*(138/136))/(41/40))*(((48/47)*(282/280))/(41/40)) := by
    have heq : ∏ q ∈ T, D q = ∏ q ∈ T.filter (fun q => q ∈ W), D q := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro q hq hmiss
      have hx : q ∉ W := fun h => hmiss (Finset.mem_filter.mpr ⟨hq,h⟩)
      simp only [W,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      obtain ⟨x1,x2,x3,x4,x5⟩ := hx
      simp [D,x1,x2,x3,x4,x5]
    rw [heq]
    have hsub : T.filter (fun q => q ∈ W) ⊆ W := fun q h => (Finset.mem_filter.mp h).2
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := D) hsub
      (fun q _ => (zero_le_one.trans (D1 q))) (fun q _ _ => D1 q)
    apply hle.trans
    norm_num [W,D,Finset.prod_insert]
  have hwt : ∏ q ∈ T, B q ≤ (41/40 : ℚ)^5*((((6/5)*(20/18))/(41/40))*(((12/11)*(44/42))/(41/40))*(((18/17)*(68/66))/(41/40)^2)*(((24/23)*(138/136))/(41/40))*(((48/47)*(282/280))/(41/40))) := by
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
            have hex : q ≠ 7 := fun e => h (e ▸ hqP)
            have hprime (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (d : c ∣ q+1) : c = 3 :=
              Finset.mem_singleton.mp (hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 d)
            have hnf5 : ¬5 ∣ q+1 := fun hd => (by decide : 5 ≠ 3) (hprime 5 (by decide) (by decide) hd)
            have hnf7 : ¬7 ∣ q+1 := fun hd => (by decide : 7 ≠ 3) (hprime 7 (by decide) (by decide) hd)
            have hcase : q=5 ∨ q=11 ∨ q=17 ∨ q=23 ∨ q=47 ∨ q=53 ∨ q=71 := by
              have : q ≤ 80 := by omega
              interval_cases q <;> first | (norm_num at hp; done) | omega
            rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl
            all_goals first
              | (apply le_trans _ (mul_le_mul_of_nonneg_right hw1 (zero_le_one.trans (D1 _))); norm_num [B,D]; done)
              | (apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 41/40) (two_le_fact3 (by decide) (by decide))) (zero_le_one.trans (D1 _))); norm_num [B,D]; done)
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
    (by norm_num [B])
  have hmer' : ∏ q ∈ M, B q ≤ (((32/31)*(62/61))*(128/126)*(2048/2047) : ℚ) := by
    apply hmer.trans
    norm_num [B]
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

set_option maxHeartbeats 4000000 in
theorem must_eleven {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (hm : 10 ≤ m)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (h19 : 19 ∉ P) : 11 ∈ P := by
  classical
  by_contra! h
  let C : Finset ℕ := {5,29,7,13,31,61,17,67,23,47}
  let B := fun p : ℕ => if p = 3 then (1 : ℚ)
    else if p = 5 then (6/5)*((30/29)*(174/172))
    else if p = 29 then (30/29)*(174/172)
    else if p = 7 then (8/7)*((14/13)*(104/102))
    else if p = 13 then (14/13)*(104/102)
    else if p = 31 then (32/31)*(62/61)
    else if p = 61 then 62/61
    else if p = 17 then (18/17)*((68/67)*(402/400))
    else if p = 67 then (68/67)*(402/400)
    else if p = 23 then (24/23)*(138/136)
    else if p = 47 then (48/47)*(282/280)
    else ((p:ℚ)+1)/(p-1)
  have hb {p : ℕ} (hp : p ∈ P) : 1 + 1/(p:ℚ) ≤ B p ∧ B p ≤ ((p:ℚ)+1)/(p-1) := by
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
    simp only [B,if_neg hp3]
    split_ifs with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    · subst a1; norm_num
    · subst a2; norm_num
    · subst a3; norm_num
    · subst a4; norm_num
    · subst a5; norm_num
    · subst a6; norm_num
    · subst a7; norm_num
    · subst a8; norm_num
    · subst a9; norm_num
    · subst a10; norm_num
    · exact ⟨one_add_le_B (hP _ hp).1.two_le,le_rfl⟩
  have hfin {p : ℕ} (hp : p ∈ P) {a : ℕ} (ha : 2 ≤ a) (hl : a ≤ p) :
      B p ≤ ((a:ℚ)+1)/((a:ℚ)-1) := (hb hp).2.trans (B_anti ha hl)
  obtain ⟨-, -, -, -, -, -, -, no61⟩ := facts hP (prime_dvd_prime_pow (z := 3) (by norm_num)) E
  have h4 {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
      (hne : B c ≠ ((c:ℚ)+1)/(c-1)) : (1+1/(c:ℚ))*B p ≤ B c := by
    have hc3 : c ≠ 3 := fun e => h3 (e ▸ hc)
    have hcC : c ∈ C := by
      by_contra hh
      simp only [C,Finset.mem_insert,Finset.mem_singleton,not_or] at hh
      obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ := hh
      exact hne (by simp only [B,if_neg hc3,if_neg a1,if_neg a2,if_neg a3,if_neg a4,if_neg a5,if_neg a6,if_neg a7,if_neg a8,if_neg a9,if_neg a10])
    have hpp := (hP _ hp).1
    have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left (hP _ hp).2
    have hd0 := hd
    obtain ⟨k,hk⟩ := hd
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hcC
    rcases hcC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · -- c = 5
      have hl : p = 29 ∨ 59 ≤ p := by
        by_contra! hh
        have : p = 9 ∨ p = 19 ∨ p = 39 ∨ p = 49 := by omega
        rcases this with rfl|rfl|rfl|rfl
        · norm_num at hpp
        · exact h19 hp
        · norm_num at hpp
        · norm_num at hpp
      rcases hl with rfl|hl
      · norm_num [B]
      · exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 29
      have hl : 173 ≤ p := by
        by_contra! hh
        have : p = 57 ∨ p = 115 := by omega
        rcases this with rfl|rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 7
      have hl : p = 13 ∨ 41 ≤ p := by
        by_contra! hh
        have : p = 27 := by omega
        rcases this with rfl <;> norm_num at hpp
      rcases hl with rfl|hl
      · norm_num [B]
      · exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 13
      have hl : 103 ≤ p := by
        by_contra! hh
        have : p = 25 ∨ p = 51 ∨ p = 77 := by omega
        rcases this with rfl|rfl|rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 31
      have hl : p = 61 ∨ 123 ≤ p := by
        omega
      rcases hl with rfl|hl
      · norm_num [B]
      · exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 61
      exact absurd hd0 (no61 61 (by norm_num) (by decide) (by decide) (by norm_num) p hp)
    · -- c = 17
      have hl : p = 67 ∨ 101 ≤ p := by
        by_contra! hh
        have : p = 33 := by omega
        rcases this with rfl <;> norm_num at hpp
      rcases hl with rfl|hl
      · norm_num [B]
      · exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 67
      have hl : 401 ≤ p := by
        by_contra! hh
        have : p = 133 ∨ p = 267 := by omega
        rcases this with rfl|rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 23
      have hl : 137 ≤ p := by
        by_contra! hh
        have : p = 45 ∨ p = 91 := by omega
        rcases this with rfl|rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
    · -- c = 47
      have hl : 281 ≤ p := by
        by_contra! hh
        have : p = 93 ∨ p = 187 := by omega
        rcases this with rfl|rfl <;> norm_num at hpp
      exact (mul_le_mul_of_nonneg_left (hfin hp (by decide) hl) (by positivity)).trans (by norm_num [B])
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
  let D := fun q : ℕ => if q = 5 then ((((6/5)*((30/29)*(174/172)))/(41/40)) : ℚ) else if q = 17 then ((((18/17)*((68/67)*(402/400)))/(41/40)^2) : ℚ) else if q = 23 then ((((24/23)*(138/136))/(41/40)) : ℚ) else if q = 47 then ((((48/47)*(282/280))/(41/40)) : ℚ) else 1
  have D1 (q : ℕ) : 1 ≤ D q := by simp only [D]; split_ifs <;> norm_num
  let W : Finset ℕ := {5,17,23,47}
  have hD : ∏ q ∈ T, D q ≤ (((6/5)*((30/29)*(174/172)))/(41/40))*(((18/17)*((68/67)*(402/400)))/(41/40)^2)*(((24/23)*(138/136))/(41/40))*(((48/47)*(282/280))/(41/40)) := by
    have heq : ∏ q ∈ T, D q = ∏ q ∈ T.filter (fun q => q ∈ W), D q := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro q hq hmiss
      have hx : q ∉ W := fun h => hmiss (Finset.mem_filter.mpr ⟨hq,h⟩)
      simp only [W,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      obtain ⟨x1,x2,x3,x4⟩ := hx
      simp [D,x1,x2,x3,x4]
    rw [heq]
    have hsub : T.filter (fun q => q ∈ W) ⊆ W := fun q h => (Finset.mem_filter.mp h).2
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := D) hsub
      (fun q _ => (zero_le_one.trans (D1 q))) (fun q _ _ => D1 q)
    apply hle.trans
    norm_num [W,D,Finset.prod_insert]
  have hwt : ∏ q ∈ T, B q ≤ (41/40 : ℚ)^5*((((6/5)*((30/29)*(174/172)))/(41/40))*(((18/17)*((68/67)*(402/400)))/(41/40)^2)*(((24/23)*(138/136))/(41/40))*(((48/47)*(282/280))/(41/40))) := by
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
            have hex : q ≠ 11 := fun e => h (e ▸ hqP)
            have hprime (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (d : c ∣ q+1) : c = 3 :=
              Finset.mem_singleton.mp (hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 d)
            have hnf5 : ¬5 ∣ q+1 := fun hd => (by decide : 5 ≠ 3) (hprime 5 (by decide) (by decide) hd)
            have hnf7 : ¬7 ∣ q+1 := fun hd => (by decide : 7 ≠ 3) (hprime 7 (by decide) (by decide) hd)
            have hcase : q=5 ∨ q=17 ∨ q=23 ∨ q=47 ∨ q=53 ∨ q=71 := by
              have : q ≤ 80 := by omega
              interval_cases q <;> first | (norm_num at hp; done) | omega
            rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl
            all_goals first
              | (apply le_trans _ (mul_le_mul_of_nonneg_right hw1 (zero_le_one.trans (D1 _))); norm_num [B,D]; done)
              | (apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 41/40) (two_le_fact3 (by decide) (by decide))) (zero_le_one.trans (D1 _))); norm_num [B,D]; done)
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
    (by norm_num [B])
  have hmer' : ∏ q ∈ M, B q ≤ (((8/7)*((14/13)*(104/102)))*((32/31)*(62/61))*(128/126)*(2048/2047) : ℚ) := by
    apply hmer.trans
    norm_num [B]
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
    n.factorization 3 = 5 → padicValNat 2 n % 18 ≠ 9 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 7 ∣ n → 19 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → padicValNat 2 n % 18 ≠ 9 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 7 ∣ n → ¬19 ∣ n → 11 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3.H2 := by
  rintro ⟨A,x⟩ ⟨B,y⟩
  refine ⟨max 9 (max A B), ?_⟩
  intro n h iff3 he h18 hsieve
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
  have hdvd : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), z ∣ n :=
    fun z hz => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1)
  have hn5 := hdvd 5 (must_five hp (by simp) hm E)
  have hn7 := hdvd 7 (must_seven hp (by simp) hm E)
  by_cases h19 : 19 ∣ n
  · exact (x n h iff3 he h18 hsieve hn5 hn7 h19).trans
      ((le_max_left A B).trans (le_max_right 9 _))
  · have hn11 := hdvd 11 (must_eleven hp (by simp) hm E (fun hh => h19 (hdvd 19 hh)))
    exact (y n h iff3 he h18 hsieve hn5 hn7 h19 hn11).trans
      ((le_max_right A B).trans (le_max_right 9 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1
