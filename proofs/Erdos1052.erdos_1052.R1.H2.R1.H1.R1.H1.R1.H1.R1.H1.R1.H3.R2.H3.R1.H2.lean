import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H3_R1
import Mathlib.NumberTheory.Fermat
-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2.H3.
-- The helper declarations and ancestor_main below are copied from that proof;
-- the step is the special case with the extra hypotheses on 11 and 13.
-- Uses notes #200165 and #202220 for reserving a three at the large seed prime.
-- Uses #42084 by @ChristFollower873461 for the weighted budget approach.
-- The transition weights at 7,13,31,61,103,127 were developed for #40581.
namespace Forced19


def cap (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)
def weight (near : Bool) : ℕ → ℚ
  | 3 => 1
  | 5 => if near then 144/115 else 16/13
  | 7 => 96/77
  | 11 => 64/57
  | 13 => 12/11
  | 17 => 144/133
  | 23 => 96/91
  | 29 => 24/23
  | 31 => 256/243
  | 43 => 176/171
  | 47 => 192/187
  | 61 => 248/243
  | 67 => 136/133
  | 103 => 78/77
  | 127 => 96/95
  | 137 => 92/91
  | 173 => 116/115
  | 257 => 387/385
  | 281 => 188/187
  | p => cap p

lemma cap_antitone {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) : cap k ≤ cap j := by
  have h : (2 : ℚ) ≤ j := by exact_mod_cast hj
  have g : (j : ℚ) ≤ k := by exact_mod_cast hjk
  unfold cap
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma wt_upper (near : Bool) (p : ℕ) : weight near p ≤ cap p := by
  unfold weight
  split <;> first | exact le_rfl | (cases near <;> norm_num [cap])

lemma wt_lower (near : Bool) {p : ℕ} (hp : 5 ≤ p) : 1 + 1/(p : ℚ) ≤ weight near p := by
  unfold weight
  split <;> try (expose_names; first | omega | (cases near <;> norm_num <;> done))
  have h5 : (5 : ℚ) ≤ p := by exact_mod_cast hp
  unfold cap
  rw [le_div_iff₀ (by linarith)]
  have hp0 : (0 : ℚ) < p := by linarith
  field_simp
  nlinarith

lemma step (near : Bool) {c p : ℕ} (hc : 5 ≤ c) (hp : p.Prime) (hd : c ∣ p+1)
    (h19 : p ≠ 19) (hfar : near = false → p ≠ 29 ∧ p ≠ 59)
    (hdbl : 2*c ≤ p+1) : (1+1/(c : ℚ))*weight near p ≤ weight near c := by
  have hm (j : ℕ) (h : j ≤ p) (hj : 2 ≤ j) : weight near p ≤ cap j :=
    (wt_upper near _).trans (cap_antitone hj h)
  by_cases h5 : c = 5
  · subst c
    cases near with
    | false =>
      obtain ⟨hn29,hn59⟩ := hfar rfl
      have hj : 79 ≤ p := by
        by_contra! h
        obtain ⟨k,hk⟩ := hd
        have hkl : 2 ≤ k := by omega
        have hku : k ≤ 15 := by omega
        have hpval : p = 5*k-1 := by omega
        rw [hpval] at hp
        interval_cases k <;> first | omega | norm_num at hp
      have hb := mul_le_mul_of_nonneg_left (hm 79 hj (by decide)) (show 0 ≤ 1+1/(5:ℚ) by norm_num)
      exact hb.trans (by norm_num [weight,cap])
    | true =>
      by_cases hp29 : p = 29
      · subst p; norm_num [weight,cap]
      have hj : 59 ≤ p := by
        by_contra! h
        obtain ⟨k,hk⟩ := hd
        have hkl : 2 ≤ k := by omega
        have hku : k ≤ 11 := by omega
        have hpval : p = 5*k-1 := by omega
        rw [hpval] at hp
        interval_cases k <;> first | omega | norm_num at hp
      have hb := mul_le_mul_of_nonneg_left (hm 59 hj (by decide)) (show 0 ≤ 1+1/(5:ℚ) by norm_num)
      exact hb.trans (by norm_num [weight,cap])
  by_cases h7 : c = 7
  · subst c
    by_cases hp13 : p = 13
    · subst p; norm_num [weight,cap]
    have hj : 27 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 3 := by omega
      have hpval : p = 7*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 27 hj (by decide)) (show 0 ≤ 1+1/(7:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h11 : c = 11
  · subst c
    by_cases hp43 : p = 43
    · subst p; norm_num [weight,cap]
    have hj : 87 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 7 := by omega
      have hpval : p = 11*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 87 hj (by decide)) (show 0 ≤ 1+1/(11:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h13 : c = 13
  · subst c
    by_cases hp103 : p = 103
    · subst p; norm_num [weight,cap]
    have hj : 155 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 11 := by omega
      have hpval : p = 13*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 155 hj (by decide)) (show 0 ≤ 1+1/(13:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h17 : c = 17
  · subst c
    by_cases hp67 : p = 67
    · subst p; norm_num [weight,cap]
    have hj : 101 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 5 := by omega
      have hpval : p = 17*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 101 hj (by decide)) (show 0 ≤ 1+1/(17:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h23 : c = 23
  · subst c
    by_cases hp137 : p = 137
    · subst p; norm_num [weight,cap]
    have hj : 183 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 7 := by omega
      have hpval : p = 23*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 183 hj (by decide)) (show 0 ≤ 1+1/(23:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h29 : c = 29
  · subst c
    by_cases hp173 : p = 173
    · subst p; norm_num [weight,cap]
    have hj : 347 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 11 := by omega
      have hpval : p = 29*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 347 hj (by decide)) (show 0 ≤ 1+1/(29:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h31 : c = 31
  · subst c
    by_cases hp61 : p = 61
    · subst p; norm_num [weight,cap]
    have hj : 123 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 3 := by omega
      have hpval : p = 31*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 123 hj (by decide)) (show 0 ≤ 1+1/(31:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h43 : c = 43
  · subst c
    by_cases hp257 : p = 257
    · subst p; norm_num [weight,cap]
    have hj : 343 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 7 := by omega
      have hpval : p = 43*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 343 hj (by decide)) (show 0 ≤ 1+1/(43:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h47 : c = 47
  · subst c
    by_cases hp281 : p = 281
    · subst p; norm_num [weight,cap]
    have hj : 375 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 7 := by omega
      have hpval : p = 47*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 375 hj (by decide)) (show 0 ≤ 1+1/(47:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h61 : c = 61
  · subst c
    have hj : 487 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 7 := by omega
      have hpval : p = 61*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 487 hj (by decide)) (show 0 ≤ 1+1/(61:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h67 : c = 67
  · subst c
    have hj : 267 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 3 := by omega
      have hpval : p = 67*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 267 hj (by decide)) (show 0 ≤ 1+1/(67:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h103 : c = 103
  · subst c
    have hj : 617 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 5 := by omega
      have hpval : p = 103*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 617 hj (by decide)) (show 0 ≤ 1+1/(103:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h127 : c = 127
  · subst c
    have hj : 761 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 5 := by omega
      have hpval : p = 127*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 761 hj (by decide)) (show 0 ≤ 1+1/(127:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h137 : c = 137
  · subst c
    have hj : 547 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 3 := by omega
      have hpval : p = 137*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 547 hj (by decide)) (show 0 ≤ 1+1/(137:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h173 : c = 173
  · subst c
    have hj : 691 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 3 := by omega
      have hpval : p = 173*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 691 hj (by decide)) (show 0 ≤ 1+1/(173:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h257 : c = 257
  · subst c
    have hj : 1541 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 5 := by omega
      have hpval : p = 257*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 1541 hj (by decide)) (show 0 ≤ 1+1/(257:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  by_cases h281 : c = 281
  · subst c
    have hj : 1123 ≤ p := by
      by_contra! h
      obtain ⟨k,hk⟩ := hd
      have hkl : 2 ≤ k := by omega
      have hku : k ≤ 3 := by omega
      have hpval : p = 281*k-1 := by omega
      rw [hpval] at hp
      interval_cases k <;> first | omega | norm_num at hp
    have hb := mul_le_mul_of_nonneg_left (hm 1123 hj (by decide)) (show 0 ≤ 1+1/(281:ℚ) by norm_num)
    exact hb.trans (by norm_num [weight,cap])
  have h3 : c ≠ 3 := by omega
  have he : weight near c = cap c := by unfold weight; split <;> first | rfl | omega
  rw [he]
  apply (mul_le_mul_of_nonneg_left (wt_upper near p) (show (0:ℚ) ≤ 1+1/(c:ℚ) by exact add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg _)))).trans
  have hc' : (5 : ℚ) ≤ c := by exact_mod_cast hc
  have hd' : 2*(c : ℚ) ≤ p+1 := by exact_mod_cast hdbl
  have heq : 1+1/(c : ℚ) = (c+1)/c := by field_simp
  unfold cap
  rw [heq, div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith : (0:ℚ) < c) (by linarith : (0:ℚ) < p-1)) (by linarith)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ (c:ℚ)+1) (by linarith : 0 ≤ (p:ℚ)+1-2*c)]

end Forced19
namespace Forced19

private def rate : ℚ := 192/187
private def W : Finset ℕ := {5,11,17,23}
private def charge (q : ℕ) : ℕ := if q = 17 then 2 else 1
private def budget (near : Bool) : ℕ := if near then 3 else 4
private def top (near : Bool) : ℚ :=
  weight near 5 * weight near 11 * weight near 23 * rate ^ (budget near - 3)

-- All 16 subsets of the exceptional charged leaves.
private lemma finiteCert (near : Bool) : ∀ S ∈ W.powerset,
    (∑ q ∈ S, charge q) ≤ budget near →
    (∏ q ∈ S, weight near q) * rate ^ (budget near - ∑ q ∈ S, charge q) ≤ top near := by
  cases near <;> decide +kernel

private lemma smallProduct (near : Bool) {U : Finset ℕ}
    (hU : ∀ q ∈ U, q.Prime ∧ q ≠ 2 ∧ 3 ∣ q+1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=3)
    (hc : ∑ q ∈ U, (q+1).factorization 3 ≤ budget near) :
    ∏ q ∈ U, weight near q ≤ top near := by
  classical
  let S := U.filter fun q => q ∈ W
  let R := U.filter fun q => q ∉ W
  have hsr : (∑ q ∈ S, (q+1).factorization 3) + ∑ q ∈ R, (q+1).factorization 3 =
      ∑ q ∈ U, (q+1).factorization 3 := Finset.sum_filter_add_sum_filter_not _ _ _
  have hcost : ∑ q ∈ S, charge q ≤ ∑ q ∈ S, (q+1).factorization 3 := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨_,_,hd,_⟩ := hU q (Finset.mem_filter.mp hq).1
    by_cases h17 : q = 17
    · subst q
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_le_fact3 (by decide) (by decide)
    · simpa only [charge,if_neg h17] using
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_le_fact3 (Nat.succ_ne_zero q) hd
  have hbounded := finiteCert near S (Finset.mem_powerset.mpr (fun q hq => (Finset.mem_filter.mp hq).2)) (by omega)
  have hR : ∀ q ∈ R, weight near q ≤ rate^((q+1).factorization 3) := by
    intro q hq
    have hmem := Finset.mem_filter.mp hq
    obtain ⟨hprime,h2,hd,hleaf⟩ := hU q hmem.1
    have h1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_le_fact3 (Nat.succ_ne_zero q) hd
    have he1 := pow_le_pow_right₀ (by norm_num [rate] : 1 ≤ rate) h1
    by_cases large : 81 ≤ q
    · exact ((wt_upper near q).trans (cap_antitone (by decide : 2 ≤ 81) large)).trans
        ((by norm_num [rate,cap] : cap 81 ≤ rate^1).trans he1)
    have hn5 : ¬5 ∣ q+1 := fun h => (by decide : 5 ≠ 3) (hleaf 5 (by decide) (by decide) h)
    have hn7 : ¬7 ∣ q+1 := fun h => (by decide : 7 ≠ 3) (hleaf 7 (by decide) (by decide) h)
    have hnW := hmem.2
    simp [W] at hnW
    have hcases : q=47 ∨ q=53 ∨ q=71 := by
      have : q ≤ 80 := by omega
      interval_cases q <;> first | (norm_num at hprime; done) | omega
    rcases hcases with rfl|rfl|rfl
    · exact (by norm_num [weight,rate] : weight near 47 ≤ rate^1).trans he1
    all_goals
      apply le_trans _ (pow_le_pow_right₀ (by norm_num [rate] : 1 ≤ rate)
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_le_fact3 (by decide) (by decide)))
      norm_num [weight,rate,cap]
  have hbare : ∏ q ∈ R, weight near q ≤ rate ^ (∑ q ∈ R, (q+1).factorization 3) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod _ hR
    intro q hq
    have hp := hU q (Finset.mem_filter.mp hq).1
    exact (show 0 ≤ 1+1/(q:ℚ) by positivity).trans (wt_lower near (by
      have := hp.1.two_le
      have hq3 : q ≠ 3 := by rintro rfl; norm_num at hp
      have hq4 : q ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp.1)
      omega))
  have hsplit : (∏ q ∈ S, weight near q) * ∏ q ∈ R, weight near q =
      ∏ q ∈ U, weight near q := Finset.prod_filter_mul_prod_filter_not _ _ _
  rw [← hsplit]
  apply le_trans _ hbounded
  apply mul_le_mul_of_nonneg_left (hbare.trans (pow_le_pow_right₀ (by norm_num [rate]) (by omega)))
  apply Finset.prod_nonneg
  intro q hq
  have h := (Finset.mem_filter.mp hq).2
  simp only [W,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> cases near <;> norm_num [weight]

end Forced19
namespace Forced19

-- Uses the Fermat-factor argument of reduction #39881 and the large-root observation #200165.
private lemma seed {m : ℕ} (hm : 10 ≤ m) (ha : 1048576 ∣ m) :
    ∃ z : ℕ, z.Prime ∧ z ∣ 2^m+1 ∧ 1048576 ≤ z ∧ 3 ∣ z+1 := by
  obtain ⟨k,t,ht,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
  have hk : 20 ≤ k := by
    by_contra! hsmall
    obtain ⟨u,hu⟩ := ht
    rw [he,hu] at ha
    interval_cases k <;> norm_num at ha <;> omega
  have hF3 : Nat.fermatNumber k % 3 = 2 := by
    obtain ⟨i,hi⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
    have hpow : (2:ℕ) ^ 2 ^ k % 3 = 1 := by
      rw [hi,pow_succ',pow_mul,Nat.pow_mod]
      norm_num
    unfold Nat.fermatNumber
    omega
  obtain ⟨z,hzp,hzF,hz3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ hF3
  obtain ⟨b,hb⟩ := Nat.fermat_primeFactors_one_lt k z (by omega) hzp hzF
  have hpow : 1048576 ≤ (2:ℕ)^(k+2) := le_trans (by decide : 1048576 ≤ (2:ℕ)^20)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact hzp.ne_one hb
  have hbpos : 1 ≤ b := by omega
  have hsize := Nat.mul_le_mul_right (2^(k+2)) hbpos
  simp only [one_mul] at hsize
  have hmul := ht.nat_add_dvd_pow_add_pow ((2:ℕ)^2^k) 1
  rw [one_pow,← pow_mul,← he] at hmul
  exact ⟨z,hzp,hzF.trans hmul,by omega,by omega⟩

end Forced19
namespace Forced19

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen prime_dvd_prime_pow two_mul_le mersenne_bound two_pow_of_no_odd_prime one_le_fact3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

private theorem force19 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (hm : 10 ≤ m) (ha : 1048576 ∣ m)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) : 19 ∈ P := by
  classical
  by_contra hn
  let near : Bool := decide (29 ∈ P ∨ 59 ∈ P)
  have hp5 {p : ℕ} (hp : p ∈ P) : 5 ≤ p := by
    have H := (hP p hp).1.two_le
    have h2 := (hP p hp).2
    have hthree : p ≠ 3 := fun e => h3 (e ▸ hp)
    have hfour : p ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ (hP _ hp).1)
    omega
  have hpos {p : ℕ} (hp : p ∈ P) : 0 < weight near p :=
    (show 0 < 1+1/(p:ℚ) by positivity).trans_le (wt_lower near (hp5 hp))
  obtain ⟨L,hL,hleaf,htop⟩ := master_gen hP (prime_dvd_prime_pow Nat.prime_three)
    (by decide) E (weight near)
    (fun p hp => ⟨wt_lower near (hp5 hp),wt_upper near p⟩)
    (fun p hp c hc hd _ _ => step near (hp5 hc) (hP p hp).1 hd (fun e => hn (e ▸ hp))
      (fun h => by
        have h' : 29 ∉ P ∧ 59 ∉ P := by simpa [near] using h
        exact ⟨fun e => h'.1 (e ▸ hp),fun e => h'.2 (e ▸ hp)⟩)
      (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
  let T := L.filter fun q => 3 ∣ q+1
  let M := L.filter fun q => ¬3 ∣ q+1
  let U := T.filter fun q => q < 1048576
  let V := T.filter fun q => ¬q < 1048576
  let v := fun q : ℕ => (q+1).factorization 3
  have hTP : T ⊆ P := (Finset.filter_subset _ _).trans hL
  have hUP : U ⊆ P := (Finset.filter_subset _ _).trans hTP
  have hVP : V ⊆ P := (Finset.filter_subset _ _).trans hTP
  have sumBound {S : Finset ℕ} (hS : S ⊆ P) : ∑ q ∈ S, v q ≤ 5 := by
    have hr := budget_kernel3 hP h3 E hS
    have hne : ∏ q ∈ S, (q+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (mul_ne_zero (by positivity) hne),
      Nat.factorization_mul (by positivity) hne, Finsupp.add_apply,
      Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply] at hr
    by_contra! hlarge
    apply hr
    change 5 + 1 ≤ (2 ^ m + 1).factorization 3 + ∑ q ∈ S, v q
    omega
  have hu {q : ℕ} (hq : q ∈ U) := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1)
  obtain ⟨z,hz,hdz,hsize,hvz⟩ := seed hm ha
  have hzP := (facts hP (prime_dvd_prime_pow Nat.prime_three) E).2.1
    z hz (by omega) (by simp; omega) hdz
  have hzU : z ∉ U := fun hh => (not_lt.mpr hsize) (Finset.mem_filter.mp hh).2
  have hzv : 1 ≤ v z := one_le_fact3 (Nat.succ_ne_zero z) hvz
  have hzi : insert z U ⊆ P := Finset.insert_subset hzP hUP
  have hbudget : ∑ q ∈ U, v q ≤ budget near := by
    by_cases H : 29 ∈ P ∨ 59 ∈ P
    · obtain ⟨y,hyP,hy⟩ : ∃ y ∈ P, y=29 ∨ y=59 := by
        rcases H with h|h
        · exact ⟨29,h,Or.inl rfl⟩
        · exact ⟨59,h,Or.inr rfl⟩
      have hy5 : 5 ∣ y+1 := by rcases hy with rfl|rfl <;> decide
      have hyv : 1 ≤ v y := one_le_fact3 (Nat.succ_ne_zero y) (by rcases hy with rfl|rfl <;> decide)
      have hyU : y ∉ U := fun hh => (by decide : 5 ≠ 3)
        (Finset.mem_singleton.mp (hleaf y (hu hh).1 5 (by decide) (by decide) hy5))
      have hyz : y ≠ z := by rcases hy with rfl|rfl <;> omega
      have hh := sumBound (Finset.insert_subset hyP hzi)
      rw [Finset.sum_insert (by simp [hyz,hyU]),Finset.sum_insert hzU] at hh
      simp [budget,near,H]
      omega
    · have hh := sumBound hzi
      rw [Finset.sum_insert hzU] at hh
      simp [budget,near,H]
      omega
  have hsmall := smallProduct near (U:=U) (fun q hq => ⟨(hP q (hUP hq)).1,(hP q (hUP hq)).2,
    (hu hq).2,fun c hp h2 hd => Finset.mem_singleton.mp (hleaf q (hu hq).1 c hp h2 hd)⟩) hbudget
  have hcard : V.card ≤ 5 := by
    have hh : ∑ q ∈ V, 1 ≤ ∑ q ∈ V, v q := Finset.sum_le_sum (fun q hq =>
      one_le_fact3 (Nat.succ_ne_zero q) (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)
    simpa using hh.trans (sumBound hVP)
  have hlarge : ∏ q ∈ V, weight near q ≤ (cap 1048576)^5 := by
    calc
      _ ≤ ∏ _q ∈ V, cap 1048576 := Finset.prod_le_prod (fun _ hq => (hpos (hVP hq)).le)
        (fun q hq => (wt_upper near q).trans (cap_antitone (by decide) (by
          have := (Finset.mem_filter.mp hq).2; omega)))
      _ = (cap 1048576)^V.card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num [cap]) hcard
  have hMP : M ⊆ P := (Finset.filter_subset _ _).trans hL
  have hmer := mersenne_bound (weight near) M (fun q hq => (hP q (hMP hq)).1)
    (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd => by
      have h := Finset.mem_singleton.mp (hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 hd)
      exact (Finset.mem_filter.mp hq).2 (h ▸ hd)))
    (fun q hq => ⟨hpos (hMP hq),wt_upper near q⟩) (by norm_num [weight])
  have ht := Finset.prod_filter_mul_prod_filter_not T (fun q => q < 1048576) (weight near)
  have hl := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) (weight near)
  change (∏ q ∈ U, weight near q)*(∏ q ∈ V, weight near q) = _ at ht
  change (∏ q ∈ T, weight near q)*(∏ q ∈ M, weight near q) = _ at hl
  rw [← hl,← ht] at htop
  have h2m : (1024:ℚ) ≤ 2^m := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  have hbase : 1+1/(2:ℚ)^m ≤ 1+1/1024 := by gcongr
  have hnU := Finset.prod_nonneg (fun q (hq : q ∈ U) => (hpos (hUP hq)).le)
  have hnV := Finset.prod_nonneg (fun q (hq : q ∈ V) => (hpos (hVP hq)).le)
  have hnM := Finset.prod_nonneg (fun q (hq : q ∈ M) => (hpos (hMP hq)).le)
  have hbU := hnU.trans hsmall
  have hbV := hnV.trans hlarge
  have hh := (mul_le_mul hsmall hlarge hnV hbU)
  have hhh := mul_le_mul hh hmer hnM (mul_nonneg hbU hbV)
  have ha' := mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ ((1+3^5:ℕ):ℚ)/(3^5:ℕ))
  have fin := htop.trans (mul_le_mul ha' hhh (mul_nonneg (mul_nonneg hnU hnV) hnM) (by positivity))
  cases hN : near <;> norm_num [weight,budget,top,rate,cap,hN] at fin

end Forced19
theorem ancestor_main : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2.H3 := by
  refine ⟨9, ?_⟩
  intro n h iff3 he ha _ _ h19 _
  by_contra! hm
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
  have ans := Forced19.force19 hp (by simp) (by omega) ha E
  exact h19 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ans).1))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H3_R1.H2 := by
  obtain ⟨A, hA⟩ := ancestor_main
  exact ⟨A, fun n h1 h2 h3 h4 h5 h6 h7 h8 _ _ => hA n h1 h2 h3 h4 h5 h6 h7 h8⟩
