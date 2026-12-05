import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-! Force 7 into the odd support and split by whether 13 is present.
The abundance estimate adapts the leaf budget in PR #42084 by @ChristFollower873461. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen prime_dvd_prime_pow one_add_le_B B_anti mersenne_bound
   two_pow_of_no_odd_prime one_le_fact3 two_le_fact3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

set_option maxHeartbeats 2400000 in
private theorem must_seven {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (hm : 10 ≤ m)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) :
    7 ∈ P := by
  classical
  by_contra! h
  let C : Finset ℕ := {5,11,17,23,47}
  let B := fun p : ℕ => if p = 3 ∨ p = 7 then (1 : ℚ) else if p ∈ C then
    (1+1/(p:ℚ)) * ((4*p:ℚ)/(4*p-2)) else ((p:ℚ)+1)/(p-1)
  have hb {p : ℕ} (hp : p ∈ P) : 1 + 1/(p:ℚ) ≤ B p ∧ B p ≤ ((p:ℚ)+1)/(p-1) := by
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
    have hp7 : p ≠ 7 := fun e => h (e ▸ hp)
    simp only [B,if_neg (not_or.mpr ⟨hp3,hp7⟩)]
    split_ifs with hc
    · simp only [C,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact ⟨one_add_le_B (hP _ hp).1.two_le,le_rfl⟩
  have h4 {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
      (hne : B c ≠ ((c:ℚ)+1)/(c-1)) : (1+1/(c:ℚ))*B p ≤ B c := by
    have hc3 : c ≠ 3 := fun e => h3 (e ▸ hc)
    have hc7 : c ≠ 7 := fun e => h (e ▸ hc)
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
    simp only [B,if_neg (not_or.mpr ⟨hc3,hc7⟩),if_pos hcC]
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
  let D := fun q : ℕ => if q = 5 then (((4/3)/(41/40)) : ℚ) else if q = 11 then (((8/7)/(41/40)) : ℚ) else if q = 17 then ((12/11)/(41/40)^2) else
    if q = 23 then ((16/15)/(41/40)) else if q = 47 then ((32/31)/(41/40)) else 1
  have D1 (q : ℕ) : 1 ≤ D q := by simp only [D]; split_ifs <;> norm_num
  let W : Finset ℕ := {5,11,17,23,47}
  have hD : ∏ q ∈ T, D q ≤ (((4/3)/(41/40)))*(((8/7)/(41/40)))*(((12/11)/(41/40)^2))*(((16/15)/(41/40)))*(((32/31)/(41/40))) := by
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
  have hwt : ∏ q ∈ T, B q ≤ (41/40 : ℚ)^5*((((4/3)/(41/40)))*(((8/7)/(41/40)))*(((12/11)/(41/40)^2))*(((16/15)/(41/40)))*(((32/31)/(41/40)))) := by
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
            have h7 : q ≠ 7 := fun e => h (e ▸ hqP)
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
  have hmer' : ∏ q ∈ M, B q ≤ (2097152 / 1934415 : ℚ) := by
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


private theorem not_seed_order_three {b c m : ℕ} (hord : b^3 % c = 1)
    (h0 : (1 + 1) % c ≠ 0) (h1 : (b + 1) % c ≠ 0) (h2 : (b^2 + 1) % c ≠ 0) :
    ¬c ∣ b^m + 1 := by
  intro h
  have hr : b^m % c = b^(m % 3) % c := by
    conv_lhs => rw [← Nat.mod_add_div m 3, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod (b^3) (m/3) c, hord]
    simp
  have hd := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, hr, ← Nat.add_mod] at hd
  have hl : m % 3 < 3 := Nat.mod_lt m (by decide)
  interval_cases m % 3
  · exact h0 (by simpa using hd)
  · exact h1 (by simpa using hd)
  · exact h2 hd

private theorem thirteen_not_seed (m : ℕ) (hm : 4 ∣ m) : ¬13 ∣ 2^m+1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_mul]
  exact not_seed_order_three (by decide) (by decide) (by decide) (by decide)

private theorem supplier {P : Finset ℕ} {m c : ℕ}
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (hc : c.Prime) (hP : c ∈ P) (hseed : ¬c ∣ 2^m+1) (hkernel : ¬c ∣ 1+3^5) :
    ∃ q ∈ P, c ∣ q+1 := by
  have hd := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hP).mul_left (2^(m+1)*3^5)
  rw [← E] at hd
  obtain h | h := hc.dvd_mul.mp hd
  · exact ((hc.dvd_mul.mp h).elim hseed hkernel).elim
  · exact (Prime.dvd_finsetProd_iff hc.prime _).mp h

private theorem seven_supplier {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P) (hm : 10 ≤ m)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) :
    7 ∈ P ∧ ∃ q ∈ P, 7 ∣ q + 1 ∧ (q = 13 ∨ 41 ≤ q) := by
  have h7 := must_seven hP h3 hm E
  refine ⟨h7, ?_⟩
  obtain ⟨q, hq, hqd⟩ := supplier E (by decide : Nat.Prime 7) h7
    (not_seed_order_three (by decide) (by decide) (by decide) (by decide)) (by decide)
  refine ⟨q, hq, hqd, ?_⟩
  by_cases hlt : q < 41
  · left
    have hqp := (hP q hq).1
    interval_cases q <;> first | (norm_num at hqp; done) | omega
  · exact Or.inr (by omega)

private theorem suppliers_unitary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (iff3 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (hm : 10 ≤ padicValNat 2 n) (hm4 : 4 ∣ padicValNat 2 n) :
    7 ∣ n ∧
      (13 ∣ n → ∃ q, q.Prime ∧ q ∣ n ∧ 13 ∣ q + 1 ∧ 103 ≤ q) ∧
      (¬13 ∣ n → ∃ q, q.Prime ∧ q ∣ n ∧ 7 ∣ q + 1 ∧ 41 ≤ q) := by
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
  obtain ⟨h7, q, hq, hqd, hqc⟩ := seven_supplier hp (by simp) hm E
  refine ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h7).1), ?_, ?_⟩
  · intro hd13
    have prime13 : Nat.Prime 13 := by decide
    have h13 := Nat.mem_primeFactors.mpr ⟨prime13, hd13, hn0⟩
    have h13P : 13 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
      simp [h13]
    obtain ⟨r, hr, hrd⟩ := supplier E prime13 h13P
      (thirteen_not_seed _ hm4) (by decide)
    obtain ⟨hrp, hr2⟩ := hp r hr
    refine ⟨r, hrp, Nat.dvd_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1), hrd, ?_⟩
    by_contra! hsmall
    obtain ⟨k, hk⟩ := hrd
    have hrOdd := hrp.eq_two_or_odd.resolve_left hr2
    have hc : r = 25 ∨ r = 51 ∨ r = 77 := by omega
    rcases hc with rfl | rfl | rfl <;> norm_num at hrp
  · intro hd13
    have hqn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
    refine ⟨q, (hp q hq).1, hqn, hqd, hqc.resolve_left ?_⟩
    rintro rfl
    exact hd13 hqn


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → padicValNat 2 n % 2^21 = 2^20 →
    7 ∣ n → 13 ∣ n → (∃ q, q.Prime ∧ q ∣ n ∧ 13 ∣ q+1 ∧ 103 ≤ q) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → padicValNat 2 n % 2^21 = 2^20 →
    7 ∣ n → ¬13 ∣ n → (∃ q, q.Prime ∧ q ∣ n ∧ 7 ∣ q+1 ∧ 41 ≤ q) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n h hiff he hm => ?_⟩
  have hmod : padicValNat 2 n % 2097152 = 1048576 := hm
  have hlarge : 10 ≤ padicValNat 2 n := by
    have hle := Nat.mod_le (padicValNat 2 n) 2097152
    omega
  have hfour : 4 ∣ padicValNat 2 n := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2097152), hmod]
  obtain ⟨h7, h13, hother⟩ := suppliers_unitary h hiff he hlarge hfour
  by_cases hf : 13 ∣ n
  · exact (hA n h hiff he hm h7 hf (h13 hf)).trans (le_max_left _ _)
  · exact (hB n h hiff he hm h7 hf (hother hf)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
