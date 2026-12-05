import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-! The simple-prime path inequalities are adapted from the merged 607-family reductions and Erdos1052C16. The contribution from the repeated prime 3967 is isolated by its odd-part fibers. -/

namespace Repeated3967

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7

/-- Remove the first two possible terms from the Euler product bound for smooth numbers. -/
private theorem smooth_recip_except_one_3967_aux (S U : Finset ℕ) (k : ℚ)
    (hs : 3967 ∈ S) (hk : 2 ≤ k) (hc : k ≤ (S.card : ℚ))
    (hp : ∀ z ∈ S, z.Prime)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hbudget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    (h1 : 1 ∉ U) (h3967 : 3967 ∉ U) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤
      (3967 / 3966 : ℚ) * (1 + (1 / (k + 3)) * ((2101 / 2097) * ((3965 - k) / 3968) - 1))
        - 1 - 1 / 3967 := by
  let c : ℚ := S.card
  let T := S.erase 3967
  let f (z : ℕ) : ℚ := (c + 3) / ((z : ℚ) - 2 - c)
  change k ≤ c at hc
  have hkpos : 0 < k + 3 := by linarith
  have hcoef : 0 ≤ 1 / (k + 3) := by positivity
  have hcoef' : 1 / (k + 3) ≤ 1 := by
    rw [div_le_one hkpos]
    linarith
  have hden (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - c := by
    have h : c + 3 ≤ (z : ℚ) := by
      dsimp [c]
      exact_mod_cast hsize z hz
    linarith
  have hf (z : ℕ) (hz : z ∈ S) : 0 ≤ f z :=
    div_nonneg (by linarith) (hden z hz).le
  have hterm (z : ℕ) (hz : z ∈ S) :
      1 + f z = ((z : ℚ) + 1) / ((z : ℚ) - 2 - c) := by
    dsimp [f]
    field_simp [(hden z hz).ne'] <;> ring
  have hprod : (∏ z ∈ S, (1 + f z)) ≤ 2101 / 2097 := by
    calc
      _ = ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - c)) :=
        Finset.prod_congr rfl hterm
      _ ≤ _ := hbudget
  have h3967bound : (3968 / (3965 - k) : ℚ) ≤ 1 + f 3967 := by
    rw [hterm _ hs]
    have h : 0 < 3965 - c := by
      have hd := hden 3967 hs
      norm_num at hd
      linarith
    norm_num
    exact div_le_div_of_nonneg_left (by norm_num) h (by linarith)
  have hTprod : ∏ z ∈ T, (1 + f z) ≤ (2101 / 2097 : ℚ) * ((3965 - k) / 3968) := by
    have hT0 : 0 ≤ ∏ z ∈ T, (1 + f z) := Finset.prod_nonneg fun z hz => by
      linarith [hf z (Finset.mem_of_mem_erase hz)]
    have h' : (3968 / (3965 - k) : ℚ) * ∏ z ∈ T, (1 + f z) ≤ 2101 / 2097 := calc
      _ ≤ (1 + f 3967) * ∏ z ∈ T, (1 + f z) :=
        mul_le_mul_of_nonneg_right h3967bound hT0
      _ = ∏ z ∈ S, (1 + f z) := Finset.mul_prod_erase S (fun z => 1 + f z) hs
      _ ≤ _ := hprod
    have hpos : 0 < 3965 - k := by
      have := hden 3967 hs
      norm_num at this
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at h'
    have hh : ∏ z ∈ T, (1 + f z) ≤ (2101 / 2097 : ℚ) * (3965 - k) / 3968 := by
      rw [le_div_iff₀ (by norm_num)]
      simpa [mul_comm] using h'
    exact hh.trans_eq (by ring)
  have hEulerT : ∏ z ∈ T, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      1 + (1 / (k + 3)) * ((2101 / 2097) * ((3965 - k) / 3968) - 1) := by
    calc
      _ ≤ ∏ z ∈ T, (1 + (1 / (k + 3)) * f z) := by
        refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
        · have hzS := Finset.mem_of_mem_erase hz
          exact div_nonneg (Nat.cast_nonneg z) (by linarith [hden z hzS])
        · have hzS := Finset.mem_of_mem_erase hz
          have hz1 : 0 < (z : ℚ) - 1 := by linarith [hden z hzS]
          have hfrac : (k + 3) / ((z : ℚ) - 1) ≤ f z := calc
            _ ≤ (k + 3) / ((z : ℚ) - 2 - c) :=
              div_le_div_of_nonneg_left hkpos.le (hden z hzS) (by linarith)
            _ ≤ f z := div_le_div_of_nonneg_right (by linarith) (hden z hzS).le
          have he : (z : ℚ) / ((z : ℚ) - 1) = 1 + 1 / ((z : ℚ) - 1) := by
            field_simp [hz1.ne'] <;> ring
          have hscaled := mul_le_mul_of_nonneg_left hfrac hcoef
          have hcancel : 1 / (k + 3) * ((k + 3) / ((z : ℚ) - 1)) =
              1 / ((z : ℚ) - 1) := by
            field_simp [hkpos.ne', hz1.ne']
          rw [hcancel] at hscaled
          rw [he]
          linarith only [hscaled]
      _ ≤ 1 + (1 / (k + 3)) * ((∏ z ∈ T, (1 + f z)) - 1) :=
        prod_one_add_mul_le T f _ hcoef hcoef'
          (fun z hz => hf z (Finset.mem_of_mem_erase hz))
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hTprod 1) hcoef
        linarith only [h]
  have hEuler : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      (3967 / 3966 : ℚ) * (1 + (1 / (k + 3)) * ((2101 / 2097) * ((3965 - k) / 3968) - 1)) := by
    rw [← Finset.mul_prod_erase S (fun z : ℕ => (z : ℚ) / ((z : ℚ) - 1)) hs]
    have h := mul_le_mul_of_nonneg_left hEulerT (by norm_num : (0 : ℚ) ≤ 3967 / 3966)
    norm_num at h ⊢
    exact h
  have hsmooth : ∀ u ∈ insert 1 (insert 3967 U),
      u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨by decide, fun r hr hd => (hr.ne_one (Nat.dvd_one.mp hd)).elim⟩
    · rcases Finset.mem_insert.mp hu with rfl | hu
      · refine ⟨by decide, fun r hr hd => ?_⟩
        rw [(Nat.prime_dvd_prime_iff_eq hr (hp _ hs)).mp hd]
        exact hs
      · exact hU _ hu
  have h := (smooth_recip S hp _ hsmooth).trans hEuler
  have h1' : 1 ∉ insert 3967 U := by simpa using h1
  rw [Finset.sum_insert h1', Finset.sum_insert h3967] at h
  rw [le_sub_iff_add_le, le_sub_iff_add_le]
  simpa only [Nat.cast_one, Nat.cast_ofNat, div_one, add_comm, add_left_comm, add_assoc] using h

/-- The admissibility budget bounds the remaining smooth reciprocals by 0.00013. -/
theorem smooth_recip_except_one_3967 (S U : Finset ℕ)
    (hs : 3967 ∈ S) (hc : 2 ≤ S.card)
    (hp : ∀ z ∈ S, z.Prime)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hbudget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    (h1 : 1 ∉ U) (h3967 : 3967 ∉ U) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤ 13 / 100000 :=
  (smooth_recip_except_one_3967_aux S U 2 hs le_rfl (by exact_mod_cast hc)
    hp hsize hbudget hU h1 h3967).trans (by norm_num)

private lemma smoothWeight_le {u : ℕ} (hu : 128 ≤ u) :
    (if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ (27 / 20 : ℚ) * (1 / (u : ℚ)) := by
  have hq : (128 : ℚ) ≤ u := by exact_mod_cast hu
  have hu0 : (0 : ℚ) < u := by linarith
  have h4 : (0 : ℚ) < 3 * (u : ℚ) - 4 := by linarith
  have h2 : (0 : ℚ) < 3 * (u : ℚ) - 2 := by linarith
  simp only [← mul_div_assoc, mul_one]
  split
  · rw [div_le_div_iff₀ h4 hu0]
    linarith
  · rw [div_le_div_iff₀ h2 hu0]
    linarith

private lemma two_repeater_lower {z : ℕ} (hz : z ≠ 3967) (hz5 : 5 ≤ z)
    (hb : ∏ q ∈ ({3967, z} : Finset ℕ),
      (((q : ℚ) + 1) / ((q : ℚ) - 2 - (2 : ℚ))) ≤ 2101 / 2097) :
    7700 ≤ z := by
  have hq : (5 : ℚ) ≤ z := by exact_mod_cast hz5
  have hne : 3967 ∉ ({z} : Finset ℕ) := by simp [Ne.symm hz]
  rw [Finset.prod_insert hne, Finset.prod_singleton] at hb
  have h' : (3968 / 3963 : ℚ) * (((z : ℚ) + 1) / ((z : ℚ) - 4)) ≤ 2101 / 2097 := by
    convert hb using 1 <;> ring
  have hratio : (((z : ℚ) + 1) / ((z : ℚ) - 4)) ≤ (2101 / 2097 : ℚ) * (3963 / 3968) := by
    linarith
  rw [div_le_iff₀ (by linarith)] at hratio
  exact_mod_cast (show (7700 : ℚ) ≤ z by linarith)

private lemma two_repeater_recip_except {z : ℕ} (U : Finset ℕ)
    (hz : z.Prime) (hlarge : 7700 ≤ z) (hne : z ≠ 3967)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({3967, z} : Finset ℕ))
    (h1 : 1 ∉ U) (h3967 : 3967 ∉ U) (hzU : z ∉ U) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤ 1 / 8000000 := by
  have hp3967 : Nat.Prime 3967 := by norm_num
  have hP : ∀ x ∈ ({3967, z} : Finset ℕ), x.Prime := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hz1 : z ≠ 1 := hz.ne_one
  have hsmooth : ∀ u ∈ insert 1 (insert 3967 (insert z U)),
      u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({3967, z} : Finset ℕ) := by
    intro u hu
    simp only [Finset.mem_insert] at hu
    rcases hu with rfl | rfl | rfl | hu
    · exact ⟨by decide, fun r hr hd => (hr.ne_one (Nat.dvd_one.mp hd)).elim⟩
    · exact ⟨by decide, fun r hr hd => by
        rw [(Nat.prime_dvd_prime_iff_eq hr hp3967).mp hd]
        simp⟩
    · exact ⟨hz.ne_zero, fun r hr hd => by
        rw [(Nat.prime_dvd_prime_iff_eq hr hz).mp hd]
        simp⟩
    · exact hU _ hu
  have h := smooth_recip _ hP _ hsmooth
  have hne' : 3967 ≠ z := Ne.symm hne
  have hz1' : 1 ≠ z := Ne.symm hz1
  have h1' : 1 ∉ insert 3967 (insert z U) := by simp [hz1', h1]
  have h3967' : 3967 ∉ insert z U := by simp [hne', h3967]
  have hpair : 3967 ∉ ({z} : Finset ℕ) := by simp [hne']
  rw [Finset.sum_insert h1', Finset.sum_insert h3967', Finset.sum_insert hzU,
    Finset.prod_insert hpair, Finset.prod_singleton] at h
  have hq : (7700 : ℚ) ≤ z := by exact_mod_cast hlarge
  have hz0 : (0 : ℚ) < z := by linarith
  have hzsub : (0 : ℚ) < (z : ℚ) - 1 := by linarith
  have he : (3967 / 3966 : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) - 1 - 1 / 3967 - 1 / (z : ℚ) =
      1 / (3966 * 3967) + 1 / (((z : ℚ) - 1) * (z : ℚ)) +
        1 / (3966 * ((z : ℚ) - 1)) := by
    field_simp [hz0.ne', hzsub.ne'] <;> ring
  have hprodsmall : (7699 * 7700 : ℚ) ≤ ((z : ℚ) - 1) * (z : ℚ) :=
    mul_le_mul (by linarith) hq (by norm_num) hzsub.le
  have hfirst := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1)
    (by norm_num : (0 : ℚ) < 7699 * 7700) hprodsmall
  have hsecond := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1)
    (by norm_num : (0 : ℚ) < 3966 * 7699)
    (show (3966 * 7699 : ℚ) ≤ 3966 * ((z : ℚ) - 1) by linarith)
  have hr : (3967 / 3966 : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) - 1 - 1 / 3967 - 1 / (z : ℚ) ≤
      1 / 8000000 := by
    rw [he]
    exact (add_le_add (add_le_add le_rfl hfirst) hsecond).trans (by norm_num)
  have hh : ∑ u ∈ U, 1 / (u : ℚ) ≤
      (3967 / 3966 : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) - 1 - 1 / 3967 - 1 / (z : ℚ) := by
    rw [le_sub_iff_add_le, le_sub_iff_add_le, le_sub_iff_add_le]
    norm_num at h ⊢
    linarith only [h]
  exact hh.trans hr

/-- Use the parity of powers of two in smooth odd parts to sharpen the leaf budget. -/
theorem smooth_weight_except_one_3967 (S U : Finset ℕ)
    (hs : 3967 ∈ S) (hc : 2 ≤ S.card)
    (hp : ∀ z ∈ S, z.Prime)
    (hlarge : ∀ z ∈ S, 128 ≤ z)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hbudget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hseed : ∃ z ∈ S, z % 3 = 2)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    (h1 : 1 ∉ U) (h3967 : 3967 ∉ U) :
    (∑ u ∈ U, if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
      ≤ 9 / 100000 := by
  change (∑ u ∈ U, (if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) ≤ _
  have huLarge (u : ℕ) (hu : u ∈ U) : 128 ≤ u := by
    have hu1 : u ≠ 1 := fun e => h1 (e ▸ hu)
    obtain ⟨hu0, hfac⟩ := hU u hu
    exact (hlarge _ (hfac _ (Nat.minFac_prime hu1) (Nat.minFac_dvd u))).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) (Nat.minFac_dvd u))
  have hsum (V : Finset ℕ) (hV : V ⊆ U) :
      ∑ u ∈ V, (if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ (27 / 20 : ℚ) * ∑ u ∈ V, 1 / (u : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u hu => smoothWeight_le (huLarge u (hV hu))
  by_cases hcard : 3 ≤ S.card
  · have h := smooth_recip_except_one_3967_aux S U 3 hs (by norm_num) (by exact_mod_cast hcard)
      hp hsize hbudget hU h1 h3967
    have hR : (∑ u ∈ U, 1 / (u : ℚ)) ≤ 33 / 500000 := h.trans (by norm_num)
    have hW := mul_le_mul_of_nonneg_left hR (by norm_num : (0 : ℚ) ≤ 27 / 20)
    exact ((hsum U (Finset.Subset.refl U)).trans hW).trans (by norm_num)
  · have hcard2 : S.card = 2 := by omega
    obtain ⟨z, hzS, hzmod⟩ := hseed
    have hne : z ≠ 3967 := by
      intro h
      rw [h] at hzmod
      norm_num at hzmod
    have hS : S = ({3967, z} : Finset ℕ) := by
      symm
      have hsub : ({3967, z} : Finset ℕ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcard2, Finset.card_insert_of_notMem (by simp [Ne.symm hne]), Finset.card_singleton]
    have hz5 : 5 ≤ z := by
      have := hsize z hzS
      omega
    have hb := hbudget
    rw [hcard2, hS] at hb
    have hzLarge := two_repeater_lower hne hz5 hb
    have hzP := hp z hzS
    let V := U.erase z
    have hV : V ⊆ U := Finset.erase_subset _ _
    have huSmooth : ∀ u ∈ V, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ ({3967, z} : Finset ℕ) := by
      intro u hu
      rw [← hS]
      exact hU u (hV hu)
    have hR := two_repeater_recip_except V hzP hzLarge hne huSmooth
      (fun h => h1 (hV h)) (fun h => h3967 (hV h)) (Finset.notMem_erase z U)
    have hTail : (∑ u ∈ V, (if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) ≤ (27 / 20 : ℚ) * (1 / 8000000) :=
      (hsum V hV).trans (mul_le_mul_of_nonneg_left hR (by norm_num))
    have hzq : (7700 : ℚ) ≤ z := by exact_mod_cast hzLarge
    have hW : (if z % 3 = 1 then (4 : ℚ) / (3 * (z : ℚ) - 4) else 2 / (3 * (z : ℚ) - 2)) ≤ (2 : ℚ) / (3 * 7700 - 2) := by
      have hzmod' : z % 3 ≠ 1 := by omega
      simp only [if_neg hzmod']
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    by_cases hzU : z ∈ U
    · rw [← Finset.add_sum_erase U (fun u : ℕ => (if u % 3 = 1 then (4 : ℚ) / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) hzU]
      exact (add_le_add hW hTail).trans (by norm_num)
    · have hEq : V = U := Finset.erase_eq_of_notMem hzU
      rw [hEq] at hTail
      exact hTail.trans (by norm_num)

end Repeated3967

namespace HeavyLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7

theorem quad_tail : ∀ (n : ℕ) (Q : Finset ℕ) (X : ℕ), Q.card = n → 4 ≤ X → (∀ q ∈ Q, X ≤ q + 1) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1) →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
  intro n
  induction n with
  | zero =>
    intro Q X hQ hX _ _
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q X hcard hX hge hq4
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have hXq : X ≤ q + 1 := hge q hqQ
    have ih' := ih (Q.erase q) (4 * (q + 1)) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hq4 q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hq4 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    have hXq' : (X : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hXq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) *
            (3 * ((4 * (q + 1) : ℕ) : ℚ) / (3 * ((4 * (q + 1) : ℕ) : ℚ) - 8)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ 3 * ((q : ℚ) + 1) / (3 * ((q : ℚ) + 1) - 8) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith


theorem fiber3 {u : ℕ} (hu : 3 ≤ u) (hu3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
  have hq4 : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    obtain ⟨h3', k', hk', he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    by_cases h1 : k' = k + 1
    · subst h1
      rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
      omega
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  by_cases h1 : u % 3 = 1
  · have hge : ∀ q ∈ Q, 2 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨_, k, hk, he⟩ := hQ q hq
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have : 2 ^ 1 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    have h := quad_tail Q.card Q (2 * u) rfl (by omega) hge hq4
    rw [if_pos h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 4) ≠ 0 := by linarith
    have hB : (3 * ((2 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 4 / (3 * (u : ℚ) - 4) = 3 * (u : ℚ) / (3 * (u : ℚ) - 4) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring
  · have hge : ∀ q ∈ Q, 4 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨h3, k, hk, he⟩ := hQ q hq
      by_cases hk1 : k = 1
      · subst hk1
        omega
      · have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
    have h := quad_tail Q.card Q (4 * u) rfl (by omega) hge hq4
    rw [if_neg h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 2) ≠ 0 := by linarith
    have hB : (3 * ((4 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 2 / (3 * (u : ℚ) - 2) = 3 * (u : ℚ) / (3 * (u : ℚ) - 2) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring



private theorem heavyFiber (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 7933 ∧ (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*3967) :
    ∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1 + (if 3967 = 3967 then (1/45000 : ℚ) else if 3967%3 = 1 then 4/(3*(3967:ℚ)-4) else 2/(3*(3967:ℚ)-2)) := by
  have H := fiber3 (u:=63472) (by decide) (by decide) Q (by
    intro q hq
    obtain ⟨hp,hne,hm,k,hk,he⟩ := hQ q hq
    refine ⟨hm, k-4, ?_⟩
    have hk5 : 5≤k := by
      by_contra! h
      have hq : q ≠ 31735 := fun eq => (show ¬Nat.Prime 31735 by norm_num) (eq ▸ hp)
      interval_cases k <;> norm_num at he <;> omega
    refine ⟨by omega,?_⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤k by omega)
    rw [he, pow_add, show 4+j-4=j by omega]
    ring)
  norm_num at H ⊢
  linarith

theorem nleaf3 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, ((if u = 3967 then (1/45000 : ℚ) else if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) ≤ D)
    (L : Finset ℕ) (hgood : ∀ q ∈ L, q.Prime ∧ q ≠ 7933)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ ((if u = 3967 then (1/45000 : ℚ) else if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    split_ifs
    · norm_num
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + ((if u = 3967 then (1/45000 : ℚ) else if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · by_cases he : u = 3967
    · subst u
      apply heavyFiber
      intro q hq
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, _, hk, hh⟩ := hu q hqL
      exact ⟨(hgood q hqL).1,(hgood q hqL).2,(hL q hqL).2.1,_,hk,by rwa [hqu] at hh⟩
    rw [if_neg he]
    exact fiber3 (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => ((if u = 3967 then (1/45000 : ℚ) else if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + ((if u = 3967 then (1/45000 : ℚ) else if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, ((if u = 3967 then (1/45000 : ℚ) else if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]



private theorem strong_budget {S : Finset ℕ}
    (hs : 3967 ∈ S) (hc : 2 ≤ S.card) (hp : ∀ z ∈ S, z.Prime)
    (hlarge : ∀ z ∈ S, 128 ≤ z) (hsize : ∀ z ∈ S, S.card+3 ≤ z)
    (hbudget : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hseed : ∃ z ∈ S, z % 3 = 2)
    (U : Finset ℕ) (hU : ∀ u ∈ U, u≠0 ∧ u≠1 ∧ ∀ r:ℕ, r.Prime → r∣u → r∈S) :
    ∑ u ∈ U, (if u = 3967 then (1/45000 : ℚ) else if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤ 1/8500 := by
  have he (u : ℕ) (hu : u ∈ U.erase 3967) := hU u (Finset.mem_of_mem_erase hu)
  have hr := Repeated3967.smooth_weight_except_one_3967 S (U.erase 3967) hs hc hp hlarge hsize hbudget hseed
    (fun u hu => ⟨(he u hu).1,(he u hu).2.2⟩)
    (fun hh => (he 1 hh).2.1 rfl) (Finset.notMem_erase _ _)
  have eq : ∑ u ∈ U.erase 3967, (if u = 3967 then (1/45000 : ℚ) else if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) = ∑ u ∈ U.erase 3967,
      (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) :=
    Finset.sum_congr rfl fun u hu => by rw [if_neg (Finset.ne_of_mem_erase hu)]
  rw [← eq] at hr
  by_cases hu : 3967∈U
  · rw [← Finset.add_sum_erase U _ hu]
    simp only [if_pos rfl, if_true]
    linarith only [hr]
  · rw [Finset.erase_eq_of_notMem hu] at hr
    linarith

private theorem caps_leaves {S P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hNb : ∀ z ∈ S, 2100 ≤ z)
    (hs : 3967∈S) (hc : 2≤S.card) (hp : ∀ z ∈ S, z.Prime)
    (hlarge : ∀ z ∈ S, 128 ≤ z) (hsize : ∀ z ∈ S, S.card+3 ≤ z)
    (hbudget : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hseed : ∃ z ∈ S, z % 3 = 2)
    (L : Finset ℕ)
    (hL : ∀ q ∈ L, q ∈ P ∧ (q+1)%3=2 ∧ (q+1)/2^(q+1).factorization 2 ≠ 1 ∧
      ∀ c, c.Prime → c≠2 → c∣q+1 → c∈S) :
    (∏ q ∈ L, (if q = 7933 then (7934/7933:ℚ)*(63464/63462) else ((q:ℚ)+1)/((q:ℚ)-1))) ≤
      (if 7933 ∈ L then 1/(1-1/3600) else 1/(1-1/8500)) := by
  let beta (q : ℕ) : ℚ := if q = 7933 then (7934/7933:ℚ)*(63464/63462) else ((q:ℚ)+1)/((q:ℚ)-1)
  change (∏ q ∈ L, beta q) ≤ _
  have hqL (q : ℕ) (hq : q∈L.erase 7933) := hL q (Finset.mem_of_mem_erase hq)
  have htwo (q : ℕ) (hq : q∈L.erase 7933) : 2∣q+1 := by
    have ho := (hP q (hqL q hq).1).1.odd_of_ne_two (hP q (hqL q hq).1).2
    obtain ⟨k,hk⟩ := ho
    omega
  have hrest := nleaf3 (fun z hz => ⟨hp z hz,hNb z hz⟩) (1/8500) (by norm_num)
    (strong_budget hs hc hp hlarge hsize hbudget hseed) (L.erase 7933)
    (fun q hq => ⟨(hP q (hqL q hq).1).1,Finset.ne_of_mem_erase hq⟩)
    (fun q hq => ⟨htwo q hq,(hqL q hq).2⟩)
  have eq : (∏ q ∈ L.erase 7933, beta q) = ∏ q ∈ L.erase 7933, ((q:ℚ)+1)/((q:ℚ)-1) :=
    Finset.prod_congr rfl fun q hq => if_neg (Finset.ne_of_mem_erase hq)
  rw [← eq] at hrest
  by_cases h : 7933∈L
  · rw [if_pos h, ← Finset.mul_prod_erase L beta h]
    have he : beta 7933 = (7934/7933:ℚ)*(63464/63462) := by norm_num [beta]
    rw [he]
    linarith
  · rw [if_neg h]
    simpa [Finset.erase_eq_of_notMem h] using hrest

end HeavyLeaves
/-! Path bounds for the simple primes in the repeated-3967 case. -/

namespace Caps

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7

theorem odd_prime_factor {m : ℕ} (hmo : Odd m) (hm1 : m ≠ 1) :
    ∃ r k : ℕ, r.Prime ∧ r ≠ 2 ∧ m = r * k ∧ 1 ≤ k := by
  have hm0 : 0 < m := hmo.pos
  refine ⟨m.minFac, m / m.minFac, Nat.minFac_prime hm1, fun h => ?_, ?_, ?_⟩
  · have := Nat.minFac_dvd m
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr this)
  · exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  · exact Nat.div_pos (Nat.minFac_le hm0) (Nat.minFac_pos m)


theorem split_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) :
    ∃ e m : ℕ, Odd m ∧ p + 1 = 2 * c * (2 ^ e * m) := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * c ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2 hd
  have hj0 : j ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨e, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  exact ⟨e, m, hmo, hj⟩


theorem T223y {p : ℕ} (hp : p.Prime) (hd : 223 ∣ p + 1) (hsq : ¬ 223 * 223 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 223 ∨ 479 ≤ r)
    (h1783 : p ≠ 1783) : 213633 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 9 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 9 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 223 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h1783 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 223 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega


theorem mersenne_bound11 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q < 8191))
    (fun q => q < 131071) β
  have hmid : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q ≤
      β 8191 := by
    have hsub : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071) ⊆ {8191} := by
      intro q hq
      obtain ⟨hqL2, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hge⟩ := hmemT q hqL2
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      rw [Finset.mem_singleton]
      omega
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (hmemT i (Finset.mem_filter.mp hi).1).1).1.le)
      (fun i hi _ => by rw [Finset.mem_singleton.mp hi]; exact h8)
    rwa [Finset.prod_singleton] at h
  have htail : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
      32768 / 32767 := by
    have hmemT2 : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
        q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨(hmemT q h1).1, by omega⟩
    have hle : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT2 q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT2 q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT2 q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT2 q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT2 q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnn1 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hnnA : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  rw [← hsplit, ← hsplit2]
  exact mul_le_mul hsmall (mul_le_mul hmid htail hnnB (by linarith))
    (mul_nonneg hnnA hnnB) hM


/-- Combine path weights with separate bounds for smooth and Mersenne roots. -/
theorem masterWeighted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (w : ℕ → ℚ) (hLeaf : (∀ L : Finset ℕ, (∀ q ∈ L, q ∈ P ∧ (q + 1) % 3 = 2 ∧
    (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
    ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, w q ≤ 1 / (1 - D)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hLeafCap : ∀ q ∈ P, β q ≤ w q)
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (M : ℚ)
    (hM : ∀ L : Finset ℕ, (∀ q ∈ L, q ∈ P ∧ ∃ k, q + 1 = 2 ^ k) →
      ∏ q ∈ L, β q ≤ M) :
    (2 : ℚ) ≤ 1048577 / 1048576 * M * ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => hLeafCap q (hLP q (Finset.mem_filter.mp hq).1))).trans ?_
    refine hLeaf _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨hLP q hqL, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤ M := by
    apply hM
    intro q hq
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨hLP q hqL, _, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg (by norm_num) (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤ (1 / (1 - D)) * M := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have hrearrange : (1048577 / 1048576 : ℚ) * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) * M) =
      (1048577 / 1048576 : ℚ) * M * ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rwa [hEq, hrearrange] at hC

theorem masterCap {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hLeaf : (∀ L : Finset ℕ, (∀ q ∈ L, q ∈ P ∧ (q + 1) % 3 = 2 ∧
    (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
    ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, (fun q : ℕ => if q = 7933 then (7934 / 7933 : ℚ) * (63464 / 63462)
  else ((q : ℚ) + 1) / ((q : ℚ) - 1)) q ≤ 1 / (1 - D)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hLeafCap : ∀ q ∈ P, β q ≤ (fun q : ℕ => if q = 7933 then (7934 / 7933 : ℚ) * (63464 / 63462)
  else ((q : ℚ) + 1) / ((q : ℚ) - 1)) q)
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    : (2 : ℚ) ≤ 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * (32768 / 32767)) * ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by
  have hprofile := masterWeighted hP hN hK hKr hNb D hD1 (fun q : ℕ => if q = 7933 then (7934 / 7933 : ℚ) * (63464 / 63462)
  else ((q : ℚ) + 1) / ((q : ℚ) - 1)) hLeaf E hm T3 β hB hLeafCap h4
    _ (fun L hL => mersenne_bound11 β L (fun q hq => (hP q (hL q hq).1).1)
      (fun q hq => (hL q hq).2)
      (fun q hq => ⟨lt_of_lt_of_le (by positivity) (hB q (hL q hq).1).1,
         (hB q (hL q hq).1).2⟩) h1 h8)
  convert hprofile using 1 <;> ring

theorem T31c {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hsq : ¬ 31 * 31 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 31 ∨ r = 223 ∨ r = 607 ∨ 2100 ≤ r)
    (h61 : p ≠ 61) (h991 : p ≠ 991) (h3967 : p ≠ 3967) : 37633 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 10 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 31 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h61 h991 h3967 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 31 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have htk : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
    rcases hgap r hr hr2 hrp with h | h | h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · subst h
      have hj' : p + 1 = 2 * 31 * 223 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 3 := by omega
      obtain rfl : p = 2 * 31 * 223 * t - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hrk hrp hk hm1 hj' h61 h991 h3967
      interval_cases t <;> revert hp <;> norm_num
    · subst h
      have hj' : p + 1 = 2 * 31 * 607 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      omega
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega


private theorem T31sharp {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hsq : ¬ 31 * 31 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 31 ∨ r = 223 ∨ r = 607 ∨ 2100 ≤ r)
    (h61 : p ≠ 61) (h991 : p ≠ 991) (h3967 : p ≠ 3967) (h37633 : p ≠ 37633) : 63487 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 10 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 31 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h61 h991 h3967 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 31 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have htk : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
    rcases hgap r hr hr2 hrp with h | h | h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · subst h
      have hj' : p + 1 = 2 * 31 * 223 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 5 := by omega
      obtain rfl : p = 2 * 31 * 223 * t - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hrk hrp hk hm1 hj' h61 h991 h3967
      interval_cases t <;> revert hp <;> norm_num
    · subst h
      have hj' : p + 1 = 2 * 31 * 607 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      obtain rfl : p = 37633 := by omega
      exact h37633 rfl
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega



private theorem shift_cutoff {p c X k t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1)
    (hsq : ¬ c * c ∣ p + 1)
    (hbig : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = c ∨ t ≤ r)
    (ht : X < 2 * c * t) (hk : X < 2 * c * 2 ^ k) (hpx : p < X) :
    ∃ e, e < k ∧ p + 1 = 2 * c * 2 ^ e := by
  obtain ⟨e, m, hm, he⟩ := split_odd hp hp2 hc hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · rw [hm1, mul_one] at he
    refine ⟨e, ?_, he⟩
    by_contra! hke
    have hpow : 2 ^ k ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hke
    have hle := Nat.mul_le_mul_left (2 * c) hpow
    omega
  · obtain ⟨r, j, hr, hr2, rfl, hj⟩ := odd_prime_factor hm hm1
    have hrd : r ∣ p + 1 := ⟨2 * c * 2 ^ e * j, by rw [he]; ring⟩
    rcases hbig r hr hr2 hrd with rfl | hr
    · exact (hsq ⟨2 * 2 ^ e * j, by rw [he]; ring⟩).elim
    · have hle : t ≤ 2 ^ e * (r * j) :=
        hr.trans ((Nat.le_mul_of_pos_right r hj).trans
          (Nat.le_mul_of_pos_left _ he0))
      have hle' := Nat.mul_le_mul_left (2 * c) hle
      omega

private theorem T607sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 607 ∣ p + 1) (hsq : ¬ 607 * 607 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 607 ≤ r)
    (hn1213 : p ≠ 1213) (hn19423 : p ≠ 19423) : 310783 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff (k := 8) (t := 608) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => by have h := hmin r hr hr2 hrd; omega) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 607 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e <;> revert hp hn1213 hn19423 <;> norm_num

private theorem T19423sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 19423 ∣ p + 1) (hsq : ¬ 19423 * 19423 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r)
     : 155383 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff (k := 2) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 19423 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e <;> revert hp  <;> norm_num

private theorem T7933sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 7933 ∣ p + 1) (hsq : ¬ 7933 * 7933 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r)
     : 63463 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff (k := 2) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 7933 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e <;> revert hp  <;> norm_num

private theorem T8191sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 8191 ∣ p + 1) (hsq : ¬ 8191 * 8191 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r)
    (hn16381 : p ≠ 16381) : 262111 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff (k := 4) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 8191 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e <;> revert hp hn16381 <;> norm_num

private theorem T16381sharp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 16381 ∣ p + 1) (hsq : ¬ 16381 * 16381 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r)
     : 33548287 ≤ p := by
  by_contra! hlt
  obtain ⟨e, he, hval⟩ := shift_cutoff (k := 10) (t := 2100) hp hp2 (by decide) hd hsq
    (fun r hr hr2 hrd => Or.inr (hmin r hr hr2 hrd)) (by decide) (by decide) hlt
  obtain rfl : p = 2 * 16381 * 2 ^ e - 1 := by omega
  clear hval hd hsq hmin hp2 hlt
  interval_cases e <;> revert hp  <;> norm_num
set_option maxHeartbeats 1200000 in
theorem exclude_missing {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hPN : ∀ c ∈ P, c ∉ N)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (D : ℚ) (hLeaf : (∀ L : Finset ℕ, (∀ q ∈ L, q ∈ P ∧ (q + 1) % 3 = 2 ∧
    (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
    ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, (fun q : ℕ => if q = 7933 then (7934 / 7933 : ℚ) * (63464 / 63462)
  else ((q : ℚ) + 1) / ((q : ℚ) - 1)) q ≤ 1 / (1 - D)))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) (hcase : (7933 ∉ P ∧ D ≤ 1 / 8500) ∨ (8191 ∉ P ∧ D ≤ 1 / 3600)) :
    False := by
  classical
  have hD1 : D < 1 := by rcases hcase with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  obtain ⟨S1, _, S2, _, _, S4b, _, _⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))

  -- A simple 37633 uses both the 31 and 607 valuations; its chosen child is 31.
  let a607 : ℚ := if 37633 ∈ P then 1 else (19424 / 19423) * (155384 / 155382)
  let a31 : ℚ := if 37633 ∈ P then 37634 / 37632 else 63488 / 63486
  let a8191 : ℚ := if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else 1
  let β (p : ℕ) : ℚ :=
    if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * a607))) else
    if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * a607)) else
    if p = 19 then 20 / 19 * (608 / 607 * a607) else
    if p = 607 then 608 / 607 * a607 else
    if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
    if p = 223 then 224 / 223 * (213634 / 213632) else
    if p = 31 then 32 / 31 * a31 else
    if p = 19423 then 19424 / 19423 * (155384 / 155382) else
    if p = 8191 then a8191 else
    if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
    if p = 7933 then (7934 / 7933) * (63464 / 63462) else
    if p = 127 then 1 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * a607))) := by norm_num [β]
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * a607)) := by norm_num [β]
  have b19 : β 19 = 20 / 19 * (608 / 607 * a607) := by norm_num [β]
  have b607 : β 607 = 608 / 607 * a607 := by norm_num [β]
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by norm_num [β]
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by norm_num [β]
  have b31 : β 31 = 32 / 31 * a31 := by norm_num [β]
  have b19423 : β 19423 = 19424 / 19423 * (155384 / 155382) := by norm_num [β]
  have b8191 : β 8191 = a8191 := by norm_num [β]
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by norm_num [β]
  have b7933 : β 7933 = 7934 / 7933 * (63464 / 63462) := by norm_num [β]
  have b127 : β 127 = 1 := by norm_num [β]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst p; rw [b3]; by_cases h : 37633 ∈ P <;> norm_num [a607, h]
    by_cases e5 : p = 5
    · subst p; rw [b5]; by_cases h : 37633 ∈ P <;> norm_num [a607, h]
    by_cases e19 : p = 19
    · subst p; rw [b19]; by_cases h : 37633 ∈ P <;> norm_num [a607, h]
    by_cases e607 : p = 607
    · subst p; rw [b607]; by_cases h : 37633 ∈ P <;> norm_num [a607, h]
    by_cases e7 : p = 7
    · subst p; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst p; rw [b223]; norm_num
    by_cases e31 : p = 31
    · subst p; rw [b31]; by_cases h : 37633 ∈ P <;> norm_num [a31, h]
    by_cases e19423 : p = 19423
    · subst p; rw [b19423]; norm_num
    by_cases e8191 : p = 8191
    · subst p; rw [b8191]; norm_num [a8191, hp]
    by_cases e16381 : p = 16381
    · subst p; rw [b16381]; norm_num
    by_cases e7933 : p = 7933
    · subst p; rw [b7933]; norm_num
    by_cases e127 : p = 127
    · subst p; exact absurd hp h127
    simp only [β, e3, e5, e19, e607, e7, e223, e31, e19423, e8191, e16381, e7933,
      e127, if_false]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have hLeafCap : ∀ q ∈ P, β q ≤ (fun q : ℕ => if q = 7933 then (7934 / 7933 : ℚ) * (63464 / 63462)
  else ((q : ℚ) + 1) / ((q : ℚ) - 1)) q := by
    intro q hq
    by_cases h : q = 7933
    · subst q
      rw [b7933]; exact le_rfl
    · simpa only [if_neg h] using (hB q hq).2
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  have sq (p c : ℕ) (hp : p ∈ P) (hc : c ∈ P) (hcN : c ∉ N) :
      ¬ c * c ∣ p + 1 :=
    S4b c (hP c hc).1 (hP c hc).2 hcN p hp
  have nodup (q : ℕ) (hq : q ∈ P) (hq3 : q ≠ 3) (hq5 : q ≠ 5)
      (hq7 : q ≠ 7) (hq19 : q ≠ 19) (hq31 : q ≠ 31)
      (hq223 : q ≠ 223) (hq607 : q ≠ 607) : 2223 ≤ q :=
    gap q hq hq3 hq5 hq7 hq19 hq31 hq223 hq607
  have hprofile := masterCap hP hN hK hKr hNb D hD1 hLeaf E hm T3 β hB hLeafCap ?_ ?_ ?_
  · have hfin : (1048577 / 1048576 : ℚ) * (β 3 * β 7 * β 31 * β 127) *
        (β 8191 * (32768 / 32767)) * ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2 := by
      rw [b3, b7, b31, b127, b8191, ← mul_assoc]
      have hmul {d : ℚ} (hd : D ≤ d) (hd1 : d < 1) :
          (1 : ℚ) / (1 - D) ≤ 1 / (1 - d) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      rcases hcase with ⟨_, hd⟩ | ⟨hn, hd⟩
      · have hh := hmul hd (by norm_num)
        by_cases hb : 8191 ∈ P <;> by_cases ha : 37633 ∈ P <;>
          exact lt_of_le_of_lt
            (mul_le_mul_of_nonneg_left hh (by norm_num [a607, a31, a8191, ha, hb]))
            (by norm_num [a607, a31, a8191, ha, hb])
      · have hh := hmul hd (by norm_num)
        by_cases ha : 37633 ∈ P <;>
          exact lt_of_le_of_lt
            (mul_le_mul_of_nonneg_left hh (by norm_num [a607, a31, a8191, ha, hn]))
            (by norm_num [a607, a31, a8191, ha, hn])
    exact (not_lt_of_ge hprofile hfin).elim
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst c
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5] <;> norm_num
    by_cases e5 : c = 5
    · subst c
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19] <;> norm_num
    by_cases e19 : c = 19
    · subst c
      obtain rfl : p = 607 := T19 p hp hd
      rw [b19, b607] <;> norm_num
    by_cases e607 : c = 607
    · subst c
      have hn607 := big_notMem hNb (show 607 < 2100 by decide)
      by_cases h37633 : 37633 ∈ P
      · have he : p = 37633 := S2 607 (by norm_num) (by decide) hn607
          p hp 37633 h37633 hd (by decide)
        subst p
        have h31' := hmin 31 (by norm_num) (by decide) (big_notMem hNb (by decide)) (by decide)
        omega
      · have hp1213 : p ≠ 1213 := by
          intro hh
          subst p
          have := nodup 1213 hp (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
          omega
        by_cases hp19423 : p = 19423
        · subst p
          rw [b607, b19423]
          norm_num [a607, h37633]
        · have hge := T607sharp (hP p hp).1 (hP p hp).2 hd (sq p 607 hp hc hn607)
            (fun r hr hr2 hrd =>
              if hrN : r ∈ N then by have := hNb r hrN; omega
              else hmin r hr hr2 hrN hrd) hp1213 hp19423
          rw [b607]
          simp only [a607, if_neg h37633]
          exact step_ge (t := 310783) (by decide) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hsq := sq p 31 hp hc (big_notMem hNb (by decide))
      have hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
          r = 31 ∨ r = 223 ∨ r = 607 ∨ 2100 ≤ r := fun r hr hr2 hrd => by
        rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
        · omega
        · have := hmin r hr hr2 hrN hrd
          omega
      have h61 : p ≠ 61 := fun h => by
        have := hs 61 (h ▸ hp) (by decide)
        omega
      have h991 : p ≠ 991 := fun h => by
        have := nodup 991 (h ▸ hp) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
        omega
      by_cases h37633 : 37633 ∈ P
      · have hge := T31c (hP p hp).1 hd hsq hgap h61 h991 (fun h => h3967 (h ▸ hp))
        rw [b31]
        simp only [a31, if_pos h37633]
        exact step_ge (t := 37633) (by decide) hge (hB p hp).2 (by norm_num)
      · have hge := T31sharp (hP p hp).1 hd hsq hgap h61 h991
          (fun h => h3967 (h ▸ hp)) (fun h => h37633 (h ▸ hp))
        rw [b31]
        simp only [a31, if_neg h37633]
        exact step_ge (t := 63487) (by decide) hge (hB p hp).2 (by norm_num)
    by_cases e19423 : c = 19423
    · subst c
      have hge := T19423sharp (hP p hp).1 (hP p hp).2 hd (sq p 19423 hp hc (hPN 19423 hc))
        (hmin2100 p hp 19423 (by decide) hmin)
      rw [b19423]
      exact step_ge (t := 155383) (by decide) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst c
      by_cases h : p = 16381
      · subst p
        rw [b8191, b16381]
        norm_num [a8191, hc]
      · have hge := T8191sharp (hP p hp).1 (hP p hp).2 hd (sq p 8191 hp hc (hPN 8191 hc))
          (hmin2100 p hp 8191 (by decide) hmin) h
        rw [b8191]
        simp only [a8191, if_pos hc]
        exact step_ge (t := 262111) (by decide) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst c
      have hge := T16381sharp (hP p hp).1 (hP p hp).2 hd (sq p 16381 hp hc (hPN 16381 hc))
        (hmin2100 p hp 16381 (by decide) hmin)
      rw [b16381]
      exact step_ge (t := 33548287) (by decide) hge (hB p hp).2 (by norm_num)
    by_cases e7933 : c = 7933
    · subst c
      have hge := T7933sharp (hP p hp).1 (hP p hp).2 hd (sq p 7933 hp hc (hPN 7933 hc))
        (hmin2100 p hp 7933 (by decide) hmin)
      rw [b7933]
      exact step_ge (t := 63463) (by decide) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact (hne (by simp [β, e3, e5, e19, e607, e7, e223, e31, e19423, e8191, e16381, e7933, e127])).elim
  · rw [b3, b7, b31, b127]
    by_cases h : 37633 ∈ P <;> norm_num [a607, a31, h]
  · rw [b8191]
    by_cases h : 8191 ∈ P <;> norm_num [a8191, h]

end Caps

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2
open HeavyLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7

open OMA.R_Erdos1052_erdos_1052_R1

private theorem supplier_constraints {p e : ℕ} (hd : 3967 ∣ 1 + p^e) :
    Odd e ∧ ¬IsSquare (p : ZMod 3967) := by
  letI : Fact (Nat.Prime 3967) := ⟨by norm_num⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hm : (p : ZMod 3967)^e = -1 := by linear_combination hz
  have hn : ¬IsSquare (-1 : ZMod 3967) := fun h => ZMod.exists_sq_eq_neg_one_iff.mp h rfl
  constructor
  · by_contra hh
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hh
    apply hn
    exact ⟨(p : ZMod 3967)^k, by rw [← hm,hk,pow_add]⟩
  · rintro ⟨x,hx⟩
    apply hn
    exact ⟨x^e, by rw [← hm,hx,mul_pow]⟩

private theorem balance {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hlarge : ∀ p ∈ S, 128 ≤ p) (hpar : ∀ p ∈ S, p%3=2 → Even (n.factorization p)) :
    (3967^n.factorization 3967 ∣ ∏ p ∈ n.primeFactors.filter
      (fun p => n.factorization p = 1 ∧ 3967 ∣ p+1), (p+1)) ∨
    (∃ b ∈ S, b ≠ 3967 ∧ b%3=1 ∧ Odd (n.factorization b) ∧
      ¬IsSquare (b : ZMod 3967) ∧ 3967 ∣ 1+b^n.factorization b) := by
  classical
  by_cases hr : ∃ b ∈ S, b ≠ 3967 ∧ b%3=1 ∧ Odd (n.factorization b) ∧
      ¬IsSquare (b : ZMod 3967) ∧ 3967 ∣ 1+b^n.factorization b
  · exact Or.inr hr
  left
  let good (p : ℕ) := n.factorization p = 1 ∧ 3967 ∣ p+1
  let f (p : ℕ) := 1+p^n.factorization p
  have hrest (p : ℕ) (hp : p ∈ n.primeFactors) (hbad : ¬good p) : ¬3967 ∣ f p := by
    intro hd
    obtain ⟨ho,hn⟩ := supplier_constraints hd
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have p2 : p ≠ 2 := by
      rintro rfl
      exact hn ⟨63, by decide⟩
    have epos := pp.factorization_pos_of_dvd h.2.ne' pd
    have ps : p ∈ S := by
      apply (hS p).mpr
      refine ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr ?_⟩
      by_contra! hlt
      have he : n.factorization p = 1 := by omega
      exact hbad ⟨he, by simpa [f,he,add_comm] using hd⟩
    have p0 : p%3 ≠ 0 := by
      intro hz
      have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) pp).mp
        (Nat.dvd_of_mod_eq_zero hz)
      have hl := hlarge p ps
      omega
    have p3 : p%3 ≠ 2 := fun hh => (Nat.not_even_iff_odd.mpr ho) (hpar p ps hh)
    have pn : p ≠ 3967 := by
      rintro rfl
      exact hn ⟨0, by decide⟩
    exact hr ⟨p,ps,pn,by omega,ho,hn,hd⟩
  have hc : Nat.Coprime 3967 (∏ p ∈ n.primeFactors.filter (fun p => ¬good p), f p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
    exact (show Nat.Prime 3967 by norm_num).coprime_iff_not_dvd.mpr (hrest p hp hn)
  have hd : 3967^n.factorization 3967 ∣ ∏ p ∈ n.primeFactors, f p := by
    change _ ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p)
    rw [prod_eq_two_mul h]
    exact (Nat.ordProj_dvd n 3967).mul_left 2
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors good f] at hd
  have hd' := (hc.pow_left (n.factorization 3967)).dvd_of_dvd_mul_right hd
  convert hd' using 1
  apply Finset.prod_congr rfl
  intro p hp
  have he := (Finset.mem_filter.mp hp).2.1
  simp [f,he,add_comm]
private lemma prime_mem {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩

private lemma one_factor_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) : 1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem _ (prime_mem h hp hd)

private lemma two_factors_dvd {n p r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpd : p ∣ n) (hr : r.Prime) (hrd : r ∣ n) (hne : p ≠ r) :
    (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) ∣ 2 * n := by
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact prime_mem h hp hpd
    · exact prime_mem h hr hrd
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rwa [prod_eq_two_mul h, Finset.prod_insert (by simpa using hne),
    Finset.prod_singleton] at hd

private lemma prime_from_factor {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpd : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n :=
  (hq.dvd_mul.mp (hd.trans (one_factor_dvd h hp hpd))).resolve_left
    (fun hq' => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq'))

private lemma not_two_sources {n p r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpd : p ∣ n) (hr : r.Prime) (hrd : r ∣ n) (hne : p ≠ r)
    (hq : q.Prime) (hcop : Nat.Coprime (q ^ 2) 2) (hqe : n.factorization q = 1)
    (hsrc : q ∣ 1 + p ^ n.factorization p) (hsrc' : q ∣ 1 + r ^ n.factorization r) :
    False := by
  have hd : q ^ 2 ∣ 2 * n :=
    (by simpa only [pow_two] using Nat.mul_dvd_mul hsrc hsrc' :
      q ^ 2 ∣ (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r)).trans
    (two_factors_dvd h hp hpd hr hrd hne)
  have hval := (hq.pow_dvd_iff_le_factorization h.2.ne').mp (hcop.dvd_of_dvd_mul_left hd)
  omega

private theorem simple_of_small {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hl : ∀ p ∈ S, 128 ≤ p) (pp : p.Prime) (pn : p≠2) (pd : p∣n) (ps : p<128) :
    n.factorization p=1 := by
  have hp := pp.factorization_pos_of_dvd h.2.ne' pd
  have hn : ¬2 ≤ n.factorization p := fun hh =>
    ps.not_ge (hl p ((hS p).mpr ⟨pp,pn,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr hh⟩))
  omega

private theorem small_suppliers {q : ℕ} (hp : q.Prime) (hd : 3967 ∣ q+1) (hlt : q<126943) :
    q=7933 ∨ q=23801 ∨ q=103141 := by
  obtain ⟨k,hk⟩ := hd
  have hpos : 1≤k := by omega
  have hmax : k≤31 := by omega
  have hform : q = 3967*k-1 := by omega
  subst q
  interval_cases k
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 3966) (by decide) (by decide) (by decide)) hp)
  · exact Or.inl rfl
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 11900) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 15867) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 19834) (by decide) (by decide) (by decide)) hp)
  · exact Or.inr (Or.inl rfl)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 27768) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (n := 31735) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 35702) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 39669) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 43636) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 181) (n := 47603) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 51570) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 19) (n := 55537) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 59504) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 63471) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 67438) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (n := 71405) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 75372) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 13) (n := 79339) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 83306) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 87273) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 91240) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 95207) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 99174) (by decide) (by decide) (by decide)) hp)
  · exact Or.inr (Or.inr rfl)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 107108) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 111075) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 115042) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (n := 119009) (by decide) (by decide) (by decide)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (n := 122976) (by decide) (by decide) (by decide)) hp)

private theorem large_supplier {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hl : ∀ p ∈ S, 128 ≤ p) (hr : 3967 ∈ S) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h13 : ¬13 ∣ n)
    (hs : 3967^n.factorization 3967 ∣ ∏ p ∈ n.primeFactors.filter
      (fun p => n.factorization p = 1 ∧ 3967 ∣ p+1), (p+1)) :
    ∃ p, p.Prime ∧ 126943 ≤ p ∧ n.factorization p = 1 ∧ 3967 ∣ p+1 := by
  classical
  let T := n.primeFactors.filter (fun p => n.factorization p=1 ∧ 3967∣p+1)
  have hq : ∃ p ∈ T, p ≠ 7933 := by
    by_contra! hh
    have hsub : T ⊆ {7933} := fun p hp => Finset.mem_singleton.mpr (hh p hp)
    have hprod := Finset.prod_dvd_prod_of_subset T {7933} (fun p : ℕ => p+1) hsub
    rw [Finset.prod_singleton] at hprod
    have hge : 2 ≤ n.factorization 3967 :=
      ((show Nat.Prime 3967 by norm_num).pow_dvd_iff_le_factorization h.2.ne').mp ((hS 3967).mp hr).2.2
    exact (by decide : ¬3967^2 ∣ 7933+1) ((pow_dvd_pow 3967 hge).trans (hs.trans hprod))
  obtain ⟨p,hp,hn⟩ := hq
  obtain ⟨hmem,he,hd⟩ := Finset.mem_filter.mp hp
  have pp := Nat.prime_of_mem_primeFactors hmem
  have pd := Nat.dvd_of_mem_primeFactors hmem
  refine ⟨p,pp,?_,he,hd⟩
  by_contra! hlt
  rcases small_suppliers pp hd hlt with heq | heq | heq
  · exact hn heq
  · subst p
    have e3 := simple_of_small h hS hl (by norm_num : Nat.Prime 3) (by decide) h3 (by decide)
    have e5 := simple_of_small h hS hl (by norm_num : Nat.Prime 5) (by decide) h5 (by decide)
    exact not_two_sources h pp pd (by norm_num : Nat.Prime 5) h5 (by decide)
      (by norm_num : Nat.Prime 3) (by decide) e3 (by rw [he]; decide) (by rw [e5]; decide)
  · subst p
    exact h13 (prime_from_factor h pp pd (by norm_num : Nat.Prime 13) (by decide) (by rw [he]; decide))
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    (64 ∣ padicValNat 2 n ∨
      (padicValNat 2 n % 32 = 16 ∧ 65537 ∣ n ∧ 0 < n.factorization 65537 ∧
        128 ∣ n.factorization 65537)) →
    3967 ∈ S → S.card ≤ 4 →
    padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → 2 ≤ S.card → (3967^n.factorization 3967 ∣ ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1 ∧ 3967 ∣ p+1), (p+1)) → (∃ p, p.Prime ∧ 126943 ≤ p ∧ n.factorization p = 1 ∧ 3967 ∣ p+1) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    (64 ∣ padicValNat 2 n ∨
      (padicValNat 2 n % 32 = 16 ∧ 65537 ∣ n ∧ 0 < n.factorization 65537 ∧
        128 ∣ n.factorization 65537)) →
    3967 ∈ S → S.card ≤ 4 →
    padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → 3 ≤ S.card → (∃ b ∈ S, b ≠ 3967 ∧ b%3=1 ∧ Odd (n.factorization b) ∧ ¬IsSquare (b : ZMod 3967) ∧ 3967 ∣ 1+b^n.factorization b) → padicValNat 2 n ≤ A



/-- Both shifted-prime paths are necessary in the repeated 3967 family. -/
theorem force_both {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (wt : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (h607 : 607 ∣ n) (h223 : 223 ∣ n) (hr : 3967 ∈ S) (hcz : 2 ≤ S.card)
    (witness : ∃ z ∈ S, z%3=2) (hm : 20 ≤ padicValNat 2 n) :
    n.factorization 7933=1 ∧ n.factorization 8191=1 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 20).trans hm)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩
  have hNb := adm_ge_2100 hNS wt
  have hY := adm_hY hNS wt
  obtain ⟨K,K',P,hP,hK,hKK,hKr0,E,hmem⟩ := setup7 h hS h2
  have hKr := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨_,_,uniq,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  have mem (q : ℕ) (qp : q.Prime) (hd : q ∣ n) (hq : q < 2100) (hq2 : q ≠ 2) :=
    (hmem q).mpr ⟨qp,hq2,hd,big_notMem hNb hq⟩
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have T3 : ∀ p ∈ P, 3 ∣ p+1 → p=5 := fun p hp hd =>
    uniq 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 : ∀ p ∈ P, 5 ∣ p+1 → p=19 := fun p hp hd =>
    uniq 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have low : ∀ q ∈ P, q<152 → q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 := by
    intro q hq hlt
    obtain ⟨qp,q2,hd,_⟩ := (hmem q).mp hq
    exact (small q qp hd hlt).resolve_left q2
  have exp1 (q : ℕ) (hq : q∈P) : n.factorization q = 1 := by
    obtain ⟨qp,q2,hd,hs⟩ := (hmem q).mp hq
    have hpos := qp.factorization_pos_of_dvd h.2.ne' hd
    have hlt : ¬2 ≤ n.factorization q := fun hh =>
      hs ((hS q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization h.2.ne').mpr hh⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)) hpos
  obtain ⟨z,hz,hzmod⟩ := witness
  have hleaf := HeavyLeaves.caps_leaves hP hNb hr hcz (fun z hz => (hNS z hz).1)
    (fun z hz => (adm z hz).1) (fun z hz => (adm z hz).2) wt ⟨z,hz,hzmod⟩
  have cut (D : ℚ) (hD : (∀ L : Finset ℕ, (∀ q ∈ L, q ∈ P ∧ (q + 1) % 3 = 2 ∧
    (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
    ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S) →
      ∏ q ∈ L, (fun q : ℕ => if q = 7933 then (7934 / 7933 : ℚ) * (63464 / 63462)
  else ((q : ℚ) + 1) / ((q : ℚ) - 1)) q ≤ 1 / (1 - D)))
      (hh : (7933 ∉ P ∧ D ≤ 1 / 8500) ∨ (8191 ∉ P ∧ D ≤ 1 / 3600)) : False :=
    Caps.exclude_missing hP hNS (fun p hp => ((hmem p).mp hp).2.2.2) hK hKr hKK hNb D hD E hm T3 T5 low
      (mem 3 (by norm_num) h3 (by decide) (by decide)) m5
      (mem 7 (by norm_num) h7 (by decide) (by decide)) m19
      (mem 31 (by norm_num) h31 (by decide) (by decide))
      (mem 223 (by norm_num) h223 (by decide) (by decide))
      (mem 607 (by norm_num) h607 (by decide) (by decide))
      (fun hh => ((hmem 3967).mp hh).2.2.2 hr) hh
  have h7933 : 7933 ∈ P := by
    by_contra hh
    refine cut (1/8500) ?_ (Or.inl ⟨hh, le_rfl⟩)
    intro L hL
    have hx : 7933 ∉ L := fun hq => hh (hL 7933 hq).1
    simpa only [if_neg hx] using hleaf L hL
  have h8191 : 8191 ∈ P := by
    by_contra hh
    refine cut (1/3600) ?_ (Or.inr ⟨hh, le_rfl⟩)
    intro L hL
    apply (hleaf L hL).trans
    split_ifs <;> norm_num

  exact ⟨exp1 _ h7933, exp1 _ h8191⟩

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro hone htwo
  obtain ⟨A,ha⟩ := hone
  obtain ⟨B,hb⟩ := htwo
  refine ⟨max 20 (max A B),?_⟩
  intro n h hns S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783 h3967 hcase hr hc ha1 ha2
  by_cases hm : 20 ≤ padicValNat 2 n
  swap
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge hm)).trans (le_max_left _ _)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩
  obtain ⟨z,hz,_,hzmod⟩ := (hN S subset_rfl hNS wt).1
  have hcz : 2 ≤ S.card := by
    have hne : z ≠ 3967 := by rintro rfl; norm_num at hzmod
    have hsub : ({z,3967} : Finset ℕ) ⊆ S := Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hr)
    have hh := Finset.card_le_card hsub
    simpa [hne] using hh

  obtain ⟨h7933,h8191⟩ := force_both h hS adm wt h3 h5 h7 h19 h31 small h607 h223 hr hcz ⟨z,hz,hzmod⟩ hm
  rcases balance h hS (fun z hz => (adm z hz).1) (hN S subset_rfl hNS wt).2 with hh | hh
  · have h13 : ¬ 13 ∣ n := by
      intro hd
      have hx := small 13 (by norm_num) hd (by decide)
      norm_num at hx
    have hbig := large_supplier h hS (fun p hp => (adm p hp).1) hr h3 h5 h13 hh
    exact (ha n h hns S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783 h3967 hcase hr hc ha1 ha2 h7933 h8191 hcz hh hbig).trans ((le_max_left A B).trans (le_max_right 20 _))
  · obtain ⟨b,bm,bn,b3,bo,bq,bd⟩ := hh
    have hbz : b ≠ z := fun eq => (by decide : (1 : ℕ) ≠ 2) (b3.symm.trans ((congrArg (fun x : ℕ => x%3) eq).trans hzmod))
    have hsub : ({b,z,3967} : Finset ℕ) ⊆ S :=
      Finset.insert_subset bm (Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hr))
    have hc3 : 3 ≤ S.card := by simpa [hbz,bn,(show z ≠ 3967 by rintro rfl; norm_num at hzmod)] using Finset.card_le_card hsub
    exact (hb n h hns S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783 h3967 hcase hr hc ha1 ha2 h7933 h8191 hc3 ⟨b,bm,bn,b3,bo,bq,bd⟩).trans ((le_max_right A B).trans (le_max_right 20 _))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2
