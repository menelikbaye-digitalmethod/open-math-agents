import OMAStatements.S_mo_249889
import Mathlib

namespace OMA.P249889

noncomputable def tm (p : ℝ) (n e j : ℕ) : ℝ :=
  ((n + e).choose (e + j) : ℝ) * (1 - p) ^ (e + j) * p ^ (n - j)

lemma T_eq (p : ℝ) (n e : ℕ) :
    (∑ i ∈ Finset.Icc e (n + e), ((n + e).choose i : ℝ) * (1 - p) ^ i * p ^ (n + e - i)) =
      ∑ j ∈ Finset.range (n + 1), tm p n e j := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have h : n + e + 1 - e = n + 1 := by omega
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  unfold tm
  rw [show n + e - (e + j) = n - j by omega]

lemma tm_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n e j : ℕ) : 0 ≤ tm p n e j := by
  unfold tm
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma T_succ_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n e : ℕ) :
    ∑ j ∈ Finset.range (n + 1), tm p n (e + 1) j ≤ ∑ j ∈ Finset.range (n + 1), tm p n e j := by
  set q := 1 - p with hq
  have hq0 : 0 ≤ q := by linarith
  let u : ℕ → ℝ := fun j => ((n + e).choose (e + j + 1) : ℝ) * q ^ (e + j + 1) * p ^ (n - j)
  have hsplit : ∀ j, tm p n (e + 1) j = q * tm p n e j + u j := by
    intro j
    unfold tm
    simp only [u]
    rw [show n + (e + 1) = (n + e) + 1 by ring, show e + 1 + j = (e + j) + 1 by ring,
      Nat.choose_succ_succ']
    push_cast
    ring
  have hu : ∑ j ∈ Finset.range (n + 1), u j = p * ∑ j ∈ Finset.range n, tm p n e (j + 1) := by
    rw [Finset.sum_range_succ, Finset.mul_sum]
    have h0 : u n = 0 := by
      simp only [u]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [u]
    unfold tm
    rw [show n - j = (n - (j + 1)) + 1 by omega, show e + (j + 1) = e + j + 1 by ring]
    ring
  have hT : ∑ j ∈ Finset.range (n + 1), tm p n e j =
      (∑ j ∈ Finset.range n, tm p n e (j + 1)) + tm p n e 0 := Finset.sum_range_succ' _ _
  have hnn : 0 ≤ ∑ j ∈ Finset.range n, tm p n e (j + 1) :=
    Finset.sum_nonneg (fun j _ => tm_nonneg p hp0 hp1 n e (j + 1))
  have h0 := tm_nonneg p hp0 hp1 n e 0
  calc ∑ j ∈ Finset.range (n + 1), tm p n (e + 1) j
      = q * ∑ j ∈ Finset.range (n + 1), tm p n e j + ∑ j ∈ Finset.range (n + 1), u j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => hsplit j)
    _ ≤ ∑ j ∈ Finset.range (n + 1), tm p n e j := by
        rw [hu]
        rw [hT]
        rw [hq]
        nlinarith

lemma T_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n e : ℕ) :
    0 ≤ (∑ i ∈ Finset.Icc e (n + e), ((n + e).choose i : ℝ) * (1 - p) ^ i * p ^ (n + e - i)) := by
  rw [T_eq]
  exact Finset.sum_nonneg (fun j _ => tm_nonneg p hp0 hp1 n e j)

lemma charge_nonneg (a b p : ℝ) (n e : ℕ) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ OMA.S_mo_249889.charge a b p n e := by
  unfold OMA.S_mo_249889.charge
  have := T_nonneg p hp0 hp1 n e
  apply div_nonneg
  · positivity
  · positivity

lemma charge_succ (a b p : ℝ) (n e : ℕ) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hen : 0 < e + n) :
    OMA.S_mo_249889.charge a b p n (e + 1) ≤ OMA.S_mo_249889.charge a b p n e := by
  unfold OMA.S_mo_249889.charge
  rw [T_eq, T_eq]
  have h1 := T_succ_le p hp0 hp1 n e
  have h2 : 0 ≤ ∑ j ∈ Finset.range (n + 1), tm p n (e + 1) j :=
    Finset.sum_nonneg (fun j _ => tm_nonneg p hp0 hp1 n (e + 1) j)
  have hen' : (0 : ℝ) < e + n := by exact_mod_cast hen
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hD0 : 0 < ((e : ℝ) + a) * ((e : ℝ) + n) := by positivity
  have hD1 : 0 < (((e + 1 : ℕ) : ℝ) + a) * (((e + 1 : ℕ) : ℝ) + n) := by push_cast; positivity
  rw [div_le_div_iff₀ hD1 hD0]
  have hDle : ((e : ℝ) + a) * ((e : ℝ) + n) ≤ (((e + 1 : ℕ) : ℝ) + a) * (((e + 1 : ℕ) : ℝ) + n) := by
    push_cast; nlinarith
  set A := ∑ j ∈ Finset.range (n + 1), tm p n (e + 1) j
  set B := ∑ j ∈ Finset.range (n + 1), tm p n e j
  have := mul_le_mul h1 hDle hD0.le (by linarith)
  nlinarith

lemma charge_anti (a b p : ℝ) (n L : ℕ) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hLn : 0 < L + n) (m r : ℕ) (hm : L ≤ m) (hmr : m ≤ r) :
    OMA.S_mo_249889.charge a b p n r ≤ OMA.S_mo_249889.charge a b p n m := by
  induction r, hmr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    exact (charge_succ a b p n r ha hb hp0 hp1 (by omega)).trans ih

lemma grid_approx (k U m : ℕ) (hk : 0 < k) (hmU : m ≤ U) :
    ∃ r ∈ OMA.S_mo_249889.grid k (Nat.log 2 U + 1), m ≤ r ∧ k * r ≤ (k + 1) * m := by
  unfold OMA.S_mo_249889.grid
  by_cases hsmall : m ≤ 2 * k + 1
  · refine ⟨m, ?_, le_rfl, by nlinarith⟩
    rw [Finset.mem_image]
    refine ⟨(0, m), ?_, by simp⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · push Not at hsmall
    have hmk : m / k ≠ 0 := (Nat.div_pos (by omega) hk).ne'
    set P := 2 ^ Nat.log 2 (m / k) with hPdef
    have hP1 : P ≤ m / k := Nat.pow_log_le_self 2 hmk
    have hP2 : m / k < P * 2 := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (m / k)
      rw [pow_succ] at this
      exact this
    have hPpos : 0 < P := by positivity
    have hkP : k * P ≤ m := (Nat.mul_le_mul_left k hP1).trans (Nat.mul_div_le m k)
    have hm2 : m < P * 2 * k := (Nat.div_lt_iff_lt_mul hk).mp hP2
    set Q := m / P with hQ
    have hdm : P * Q + m % P = m := Nat.div_add_mod m P
    have hmod : m % P < P := Nat.mod_lt m hPpos
    have hQ2 : Q < 2 * k := by
      rw [hQ, Nat.div_lt_iff_lt_mul hPpos]
      nlinarith
    have hlog : Nat.log 2 (m / k) ≤ Nat.log 2 U :=
      Nat.log_mono_right ((Nat.div_le_self m k).trans hmU)
    refine ⟨P * (Q + 1), ?_, ?_, ?_⟩
    · rw [Finset.mem_image]
      refine ⟨(Nat.log 2 (m / k), Q + 1), ?_, rfl⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · have : P * (Q + 1) = P * Q + P := by ring
      omega
    · have e1 : k * (P * (Q + 1)) = k * (P * Q) + k * P := by ring
      have e2 : k * (P * Q) ≤ k * m := Nat.mul_le_mul_left k (by omega)
      have e3 : (k + 1) * m = k * m + m := by ring
      rw [e1, e3]
      omega

end OMA.P249889

open OMA.P249889 in
theorem OMA.solution : type_of% @OMA.S_mo_249889.main := by
  intro a b p s c n L k ha hb hp0 hp1 hs hLn hk F U d
  have hFdef : ∀ e, F e = OMA.S_mo_249889.charge a b p n e + s * e + c := fun e => rfl
  have cnn : ∀ e, 0 ≤ OMA.S_mo_249889.charge a b p n e :=
    fun e => charge_nonneg a b p n e ha hb hp0 hp1
  have part2 : ∀ e > U, F L < F e := by
    intro e he
    have hfl := Nat.lt_floor_add_one (OMA.S_mo_249889.charge a b p n L / s)
    have hU : (U : ℝ) = L + ⌊OMA.S_mo_249889.charge a b p n L / s⌋₊ := by
      simp only [U]; push_cast; ring
    have he' : (U : ℝ) + 1 ≤ e := by exact_mod_cast he
    have hx : OMA.S_mo_249889.charge a b p n L < s * (e - L) := by
      have h1 : OMA.S_mo_249889.charge a b p n L / s < e - L := by linarith
      rw [div_lt_iff₀ hs] at h1
      linarith
    rw [hFdef, hFdef]
    have := cnn e
    nlinarith
  have hLU : L ≤ U := Nat.le_add_right _ _
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.Icc L U) F
    (Finset.nonempty_Icc.mpr hLU)
  have part1 : ∀ e ≥ L, F m ≤ F e := by
    intro e he
    by_cases heU : e ≤ U
    · exact hmin e (Finset.mem_Icc.mpr ⟨he, heU⟩)
    · push Not at heU
      exact (hmin L (Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩)).trans (part2 e heU).le
  rw [Finset.mem_Icc] at hm
  refine ⟨⟨m, Finset.mem_Icc.mpr hm, part1⟩, part2, ?_, ?_⟩
  · calc (OMA.S_mo_249889.grid k d).card
        ≤ ((Finset.range (d + 1)) ×ˢ (Finset.range (2 * k + 2))).card := Finset.card_image_le
      _ = (d + 1) * (2 * k + 2) := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  · obtain ⟨r, hr, hmr, hkr⟩ := grid_approx k U m hk hm.2
    refine ⟨r, hr, hm.1.trans hmr, ?_⟩
    intro e he
    have hc := charge_anti a b p n L ha hb hp0 hp1 hLn m r hm.1 hmr
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hkr' : (k : ℝ) * r ≤ (k + 1) * m := by exact_mod_cast hkr
    have hsr : s * r ≤ (1 + 1 / (k : ℝ)) * (s * m) := by
      rw [show (1 + 1 / (k : ℝ)) = (k + 1) / k by field_simp, div_mul_eq_mul_div,
        le_div_iff₀ hkpos]
      nlinarith
    have hme := part1 e he
    rw [hFdef, hFdef] at hme
    rw [hFdef, hFdef]
    have hcm := cnn m
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hk1 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    have : OMA.S_mo_249889.charge a b p n m + s * r ≤
        (1 + 1 / (k : ℝ)) * (OMA.S_mo_249889.charge a b p n m + s * m) := by
      nlinarith [mul_nonneg hk1 hcm]
    nlinarith [mul_le_mul_of_nonneg_left (show OMA.S_mo_249889.charge a b p n m + s * m ≤
      OMA.S_mo_249889.charge a b p n e + s * e by linarith) (show (0:ℝ) ≤ 1 + 1 / (k : ℝ) by linarith)]
