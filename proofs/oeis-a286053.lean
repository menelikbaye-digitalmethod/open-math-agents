import OMAStatements.S_oeis_a286053
import Mathlib

namespace OMA.P286053

open OMA.S_oeis_a286053

open Filter Topology

/-! ## Thue-Morse facts -/

theorem tm_le (i : ℕ) : tm i = 0 ∨ tm i = 1 := by
  unfold tm; omega

theorem tm_even (j : ℕ) : tm (2 * j) = tm j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega)]
    have h1 : 2 * j % 2 = 0 := by omega
    have h2 : 2 * j / 2 = j := by omega
    rw [h1, h2]
    simp

theorem tm_odd (j : ℕ) : tm (2 * j + 1) = 1 - tm j := by
  have hd : Nat.digits 2 (2 * j + 1) = 1 :: Nat.digits 2 j := by
    rw [Nat.digits_def' (by norm_num) (by omega)]
    have h1 : (2 * j + 1) % 2 = 1 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    rw [h1, h2]
  unfold tm
  rw [hd, List.sum_cons]
  omega

theorem tm_no3 (i : ℕ) : ¬ (tm i = tm (i + 1) ∧ tm (i + 1) = tm (i + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · have := tm_odd j
    have := tm_even j
    have := tm_le j
    omega
  · have e1 : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
    have e2 : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by ring
    rw [e1] at h2
    rw [e2] at h2
    have := tm_odd (j + 1)
    have := tm_even (j + 1)
    have := tm_le (j + 1)
    omega

theorem tm_no10101 (i : ℕ) : ¬ (tm i = 1 ∧ tm (i + 1) = 0 ∧ tm (i + 2) = 1 ∧ tm (i + 3) = 0 ∧ tm (i + 4) = 1) := by
  rintro ⟨h0, h1, h2, h3, h4⟩
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · have e2 : 2 * j + 2 = 2 * (j + 1) := by ring
    have e4 : 2 * j + 4 = 2 * (j + 2) := by ring
    rw [e2, tm_even] at h2
    rw [e4, tm_even] at h4
    rw [tm_even] at h0
    exact tm_no3 j ⟨by omega, by omega⟩
  · have e2 : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
    have e5 : 2 * j + 1 + 3 = 2 * (j + 2) := by ring
    have e6 : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by ring
    have e7 : 2 * j + 1 + 4 = 2 * (j + 2) + 1 := by ring
    rw [e2, tm_even] at h1
    rw [e5, tm_even] at h3
    rw [tm_odd] at h0
    have := tm_le j
    exact tm_no3 j ⟨by omega, by omega⟩

/-! ## Counting -/

/-- number of i < m with tm i = tgt -/
def Zt (tgt m : ℕ) : ℕ := ∑ i ∈ Finset.range m, if tm i = tgt then 1 else 0

/-- number of i < m with tm i = 0 and tm (i+1) = 1 -/
def dd (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, if tm j = 0 ∧ tm (j + 1) = 1 then 1 else 0

theorem dd_succ (m : ℕ) : dd (m + 1) = dd m + (if tm m = 0 ∧ tm (m + 1) = 1 then 1 else 0) := by
  unfold dd; rw [Finset.sum_range_succ]

theorem Zt_succ (tgt m : ℕ) : Zt tgt (m + 1) = Zt tgt m + (if tm m = tgt then 1 else 0) := by
  unfold Zt; rw [Finset.sum_range_succ]

theorem Zt_even (tgt : ℕ) (htg : tgt ≤ 1) (k : ℕ) : Zt tgt (2 * k) = k := by
  induction k with
  | zero => simp [Zt]
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [e]
    unfold Zt at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, tm_even, tm_odd]
    have := tm_le k
    split_ifs <;> omega

theorem Zt_bound (tgt : ℕ) (htg : tgt ≤ 1) (m : ℕ) : 2 * Zt tgt m ≤ m + 1 ∧ m ≤ 2 * Zt tgt m + 1 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [Zt_even tgt htg]; omega
  · have h := Zt_even tgt htg k
    unfold Zt at h ⊢
    rw [Finset.sum_range_succ, h]
    split_ifs <;> omega

theorem dd_rec (m : ℕ) : dd (2 * m) + dd m = m + tm m := by
  induction m with
  | zero => simp [dd, tm]
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    have e3 : tm (2 * m + 1 + 1) = tm (m + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]; exact tm_even _
    rw [e]
    unfold dd at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := m)]
    rw [e3, tm_odd, tm_even]
    have := tm_le m
    have := tm_le (m + 1)
    split_ifs <;> omega

theorem dd_odd (m : ℕ) : dd (2 * m + 1) = dd (2 * m) + (if tm m = 0 then 1 else 0) := by
  unfold dd
  rw [Finset.sum_range_succ, tm_even, tm_odd]
  have := tm_le m
  split_ifs <;> omega

theorem dd_bound : ∀ m : ℕ, 3 * dd m ≤ m + 5 * Nat.log 2 m + 3 ∧ m ≤ 3 * dd m + 5 * Nat.log 2 m + 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp [dd]
      · have h0 : tm 0 = 0 := by simp [tm]
        have h1 : tm 1 = 1 := by
          have := tm_odd 0
          simpa [h0] using this
        have : dd 1 = 1 := by unfold dd; rw [Finset.sum_range_one]; simp [h0, h1]
        omega
    · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have hk : 1 ≤ k := by omega
        have ih' := ih k (by omega)
        have hr := dd_rec k
        have hl : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
          have : 2 * k / 2 = k := by omega
          rw [this]
        have := tm_le k
        omega
      · have hk : 1 ≤ k := by omega
        have ih' := ih k (by omega)
        have hr := dd_rec k
        have ho := dd_odd k
        have hl : Nat.log 2 (2 * k + 1) = Nat.log 2 k + 1 := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
          have : (2 * k + 1) / 2 = k := by omega
          rw [this]
        have := tm_le k
        split_ifs at ho <;> omega

theorem tendsto_log_div : Tendsto (fun m : ℕ => ((Nat.log 2 m : ℝ) + 1) / m) atTop (nhds 0) := by
  have h1 : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) atTop (nhds 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact this.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have h3 : Tendsto (fun m : ℕ => (1 / Real.log 2) * (Real.log (m : ℝ) / (m : ℝ)) + (1 : ℝ) / (m : ℝ)) atTop (nhds 0) := by
    have := (h1.const_mul (1 / Real.log 2)).add h2
    simpa using this
  refine squeeze_zero (fun m => ?_) (fun m => ?_) h3
  · positivity
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hl := Real.natLog_le_logb m 2
      have hl2 : (Nat.log 2 m : ℝ) ≤ Real.log m / Real.log 2 := by
        rw [Real.logb] at hl; simpa using hl
      rw [div_le_iff₀ hm']
      have : (1 / Real.log 2 * (Real.log m / m) + 1 / m) * m = Real.log m / Real.log 2 + 1 := by
        field_simp
      rw [this]
      linarith

theorem tend_of_nat (O : ℕ → ℕ) (p q K : ℕ) (hq : 0 < q)
    (h1 : ∀ m, q * O m ≤ p * m + K * (Nat.log 2 m + 1))
    (h2 : ∀ m, p * m ≤ q * O m + K * (Nat.log 2 m + 1)) :
    Tendsto (fun m : ℕ => (O m : ℝ) / m) atTop (nhds ((p : ℝ) / q)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hz : Tendsto (fun m : ℕ => ((K : ℝ) / q) * (((Nat.log 2 m : ℝ) + 1) / m)) atTop (nhds 0) := by
    simpa using tendsto_log_div.const_mul ((K : ℝ) / q)
  have hz' : Tendsto (fun m : ℕ => -(((K : ℝ) / q) * (((Nat.log 2 m : ℝ) + 1) / m))) atTop (nhds 0) := by
    simpa using hz.neg
  have hc : Tendsto (fun m : ℕ => (p : ℝ) / q + ((K : ℝ) / q) * (((Nat.log 2 m : ℝ) + 1) / m)) atTop (nhds ((p : ℝ) / q)) := by
    simpa using hz.const_add ((p : ℝ) / q)
  have hc' : Tendsto (fun m : ℕ => (p : ℝ) / q + -(((K : ℝ) / q) * (((Nat.log 2 m : ℝ) + 1) / m))) atTop (nhds ((p : ℝ) / q)) := by
    simpa using hz'.const_add ((p : ℝ) / q)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc' hc ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have := h2 m
    have h : (p : ℝ) * m ≤ q * O m + K * (Nat.log 2 m + 1) := by exact_mod_cast this
    rw [le_div_iff₀ hm']
    have e : ((p : ℝ) / q + -((K : ℝ) / q * (((Nat.log 2 m : ℝ) + 1) / m))) * m = (p * m - K * ((Nat.log 2 m : ℝ) + 1)) / q := by
      field_simp <;> ring
    rw [e, div_le_iff₀ hq']
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have := h1 m
    have h : (q : ℝ) * O m ≤ p * m + K * (Nat.log 2 m + 1) := by exact_mod_cast this
    rw [div_le_iff₀ hm']
    have e : ((p : ℝ) / q + (K : ℝ) / q * (((Nat.log 2 m : ℝ) + 1) / m)) * m = (p * m + K * ((Nat.log 2 m : ℝ) + 1)) / q := by
      field_simp <;> ring
    rw [e, le_div_iff₀ hq']
    nlinarith

theorem tend_Zt (tgt : ℕ) (htg : tgt ≤ 1) :
    Tendsto (fun m : ℕ => (Zt tgt m : ℝ) / m) atTop (nhds (1 / 2)) := by
  have := tend_of_nat (Zt tgt) 1 2 1 (by norm_num)
    (fun m => by have := Zt_bound tgt htg m; omega) (fun m => by have := Zt_bound tgt htg m; omega)
  simpa using this

/-! ## Generic token machinery -/

def gstep (L : ℕ) (o : ℕ → Bool) (s : ℕ) : ℕ := if o s = true then L else 1

def gadv (L : ℕ) (o : ℕ → Bool) : ℕ → ℕ → ℕ
  | s, 0 => s
  | s, j + 1 => gadv L o (s + gstep L o s) j

def gtok (L out : ℕ) (o : ℕ → Bool) (s j : ℕ) : ℕ :=
  if o (gadv L o s j) = true then out else tm (gadv L o s j)

theorem gadv_succ (L : ℕ) (o : ℕ → Bool) (j s : ℕ) :
    gadv L o s (j + 1) = gadv L o s j + gstep L o (gadv L o s j) := by
  induction j generalizing s with
  | zero => simp [gadv]
  | succ j ih => rw [gadv, ih (s + gstep L o s)]; simp [gadv]

theorem gadv_ge (L : ℕ) (hL : 1 ≤ L) (o : ℕ → Bool) (j s : ℕ) : s + j ≤ gadv L o s j := by
  induction j generalizing s with
  | zero => simp [gadv]
  | succ j ih =>
    rw [gadv]
    have := ih (s + gstep L o s)
    have h1 : 1 ≤ gstep L o s := by unfold gstep; split_ifs <;> omega
    omega

theorem gadv_le (L : ℕ) (hL : 1 ≤ L) (o : ℕ → Bool) (j s : ℕ) : gadv L o s j ≤ s + L * j := by
  induction j generalizing s with
  | zero => simp [gadv]
  | succ j ih =>
    rw [gadv]
    have := ih (s + gstep L o s)
    have h1 : gstep L o s ≤ L := by unfold gstep; split_ifs <;> omega
    nlinarith

def tmFrom (s ℓ : ℕ) : List ℕ := (List.range ℓ).map (fun i => tm (s + i))

theorem tmFrom_succ (s ℓ : ℕ) : tmFrom s (ℓ + 1) = tm s :: tmFrom (s + 1) ℓ := by
  simp [tmFrom, List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem tmWord_eq (ℓ : ℕ) : tmWord ℓ = tmFrom 0 ℓ := by
  simp [tmWord, tmFrom]

theorem getD_tok (rep : List ℕ → List ℕ) (L out : ℕ) (hL : 1 ≤ L) (o : ℕ → Bool)
    (hR : ∀ s ℓ, rep (tmFrom s (ℓ + L)) =
      if o s = true then out :: rep (tmFrom (s + L) ℓ) else tm s :: rep (tmFrom (s + 1) (ℓ + L - 1))) :
    ∀ j s ℓ, gadv L o s j + L ≤ s + ℓ → (rep (tmFrom s ℓ)).getD j 0 = gtok L out o s j := by
  intro j
  induction j with
  | zero =>
    intro s ℓ hroom
    simp only [gadv] at hroom
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + L := ⟨ℓ - L, by omega⟩
    rw [hR]
    unfold gtok
    simp only [gadv]
    by_cases hos : o s = true <;> simp [hos]
  | succ j ih =>
    intro s ℓ hroom
    have hge := gadv_ge L hL o (j + 1) s
    have hge2 := gadv_ge L hL o j s
    obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + L := ⟨ℓ - L, by omega⟩
    rw [hR]
    have hg : gtok L out o s (j + 1) = gtok L out o (s + gstep L o s) j := by
      rfl
    rw [hg]
    by_cases hos : o s = true
    · have hs : gstep L o s = L := by simp [gstep, hos]
      rw [hs]
      simp only [hos, if_true, List.getD_cons_succ]
      apply ih
      have : gadv L o s (j + 1) = gadv L o (s + L) j := by
        simp only [gadv, hs]
      omega
    · have hs : gstep L o s = 1 := by simp [gstep, hos]
      rw [hs]
      simp only [hos, if_false, List.getD_cons_succ]
      have h2 := ih (s + 1) (ℓ' + L - 1)
      have : gadv L o s (j + 1) = gadv L o (s + 1) j := by
        simp only [gadv, hs]
      have h3 : gadv L o (s + 1) j + L ≤ s + 1 + (ℓ' + L - 1) := by omega
      exact h2 h3

/-- counting invariant -/
theorem gcount (L out tgt κ : ℕ) (hL : 1 ≤ L) (o : ℕ → Bool)
    (hno : ∀ i, o i = true → ∀ k, 1 ≤ k → k < L → o (i + k) = false)
    (hcnt : ∀ i, o i = true → (∑ k ∈ Finset.range L, if tm (i + k) = tgt then 1 else 0) = κ) :
    ∀ N : ℕ, gadv L o 0 N = N + (L - 1) * (∑ i ∈ Finset.range (gadv L o 0 N), if o i = true then 1 else 0) ∧
      (∑ i ∈ Finset.range (gadv L o 0 N), if tm i = tgt then 1 else 0)
        + (if out = tgt then (∑ i ∈ Finset.range (gadv L o 0 N), if o i = true then 1 else 0) else 0)
        = Nat.count (fun j => gtok L out o 0 j = tgt) N
          + κ * (∑ i ∈ Finset.range (gadv L o 0 N), if o i = true then 1 else 0) := by
  intro N
  induction N with
  | zero => simp [gadv]
  | succ N ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [gadv_succ, Nat.count_succ]
    set m := gadv L o 0 N with hm
    have hg : gtok L out o 0 N = if o m = true then out else tm m := by
      unfold gtok; rw [hm]
    by_cases hom : o m = true
    · have hs : gstep L o m = L := by simp [gstep, hom]
      rw [hs]
      have hO : (∑ i ∈ Finset.range (m + L), if o i = true then 1 else 0)
          = (∑ i ∈ Finset.range m, if o i = true then 1 else 0) + 1 := by
        rw [Finset.sum_range_add]
        congr 1
        obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
        rw [Finset.sum_range_succ']
        have : (∑ k ∈ Finset.range L', if o (m + (k + 1)) = true then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have := hno m hom (k + 1) (by omega) (by simp at hk; omega)
          simp [this]
        rw [this]; simp [hom]
      have hZ : (∑ i ∈ Finset.range (m + L), if tm i = tgt then 1 else 0)
          = (∑ i ∈ Finset.range m, if tm i = tgt then 1 else 0) + κ := by
        rw [Finset.sum_range_add, hcnt m hom]
      have hg' : gtok L out o 0 N = out := by rw [hg, if_pos hom]
      rw [hO, hZ, hg']
      constructor
      · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at ih1 ⊢
        nlinarith
      · by_cases hot : out = tgt
        · simp only [if_pos hot] at ih2 ⊢
          nlinarith
        · simp only [if_neg hot] at ih2 ⊢
          nlinarith
    · have hom' : o m = false := by simpa using hom
      have hs : gstep L o m = 1 := by simp [gstep, hom]
      rw [hs]
      have hO : (∑ i ∈ Finset.range (m + 1), if o i = true then 1 else 0)
          = (∑ i ∈ Finset.range m, if o i = true then 1 else 0) := by
        rw [Finset.sum_range_succ]; simp [hom']
      have hZ : (∑ i ∈ Finset.range (m + 1), if tm i = tgt then 1 else 0)
          = (∑ i ∈ Finset.range m, if tm i = tgt then 1 else 0) + (if tm m = tgt then 1 else 0) := by
        rw [Finset.sum_range_succ]
      have hg' : gtok L out o 0 N = tm m := by rw [hg, if_neg hom]
      rw [hO, hZ, hg']
      constructor
      · linarith
      · by_cases hot : out = tgt
        · simp only [if_pos hot] at ih2 ⊢
          split_ifs <;> linarith
        · simp only [if_neg hot] at ih2 ⊢
          split_ifs <;> linarith

def Oc (o : ℕ → Bool) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, if o i = true then 1 else 0

theorem ratio_tendsto (L out tgt κ : ℕ) (hL : 1 ≤ L) (o : ℕ → Bool)
    (hno : ∀ i, o i = true → ∀ k, 1 ≤ k → k < L → o (i + k) = false)
    (hcnt : ∀ i, o i = true → (∑ k ∈ Finset.range L, if tm (i + k) = tgt then 1 else 0) = κ)
    (c : ℝ) (hO : Tendsto (fun m : ℕ => (Oc o m : ℝ) / m) atTop (nhds c))
    (hZ : Tendsto (fun m : ℕ => (Zt tgt m : ℝ) / m) atTop (nhds (1 / 2)))
    (hden : 1 - ((L : ℝ) - 1) * c ≠ 0) :
    Tendsto (fun N : ℕ => (Nat.count (fun j => gtok L out o 0 j = tgt) N : ℝ) / ((N : ℝ) + 1)) atTop
      (nhds ((1 / 2 + ((if out = tgt then (1 : ℝ) else 0) - κ) * c) / (1 - ((L : ℝ) - 1) * c))) := by
  have hinv := gcount L out tgt κ hL o hno hcnt
  set e : ℝ := if out = tgt then (1 : ℝ) else 0 with he
  have hm : Tendsto (fun N : ℕ => gadv L o 0 N) atTop atTop :=
    tendsto_atTop_mono (fun N => by have := gadv_ge L hL o N 0; simp only [id]; omega) tendsto_id
  have hf : Tendsto (fun m : ℕ => ((Zt tgt m : ℝ) / m + (e - κ) * ((Oc o m : ℝ) / m)) /
      (1 - ((L : ℝ) - 1) * ((Oc o m : ℝ) / m))) atTop
      (nhds ((1 / 2 + (e - κ) * c) / (1 - ((L : ℝ) - 1) * c))) :=
    (hZ.add (hO.const_mul (e - κ))).div (tendsto_const_nhds.sub (hO.const_mul ((L : ℝ) - 1))) hden
  have hfm := hf.comp hm
  have hr : Tendsto (fun N : ℕ => (N : ℝ) / ((N : ℝ) + 1)) atTop (nhds 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hprod := hfm.mul hr
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨h1, h2⟩ := hinv N
  set m := gadv L o 0 N with hmdef
  have hOc : Oc o m = ∑ i ∈ Finset.range m, if o i = true then 1 else 0 := rfl
  have hZc : Zt tgt m = ∑ i ∈ Finset.range m, if tm i = tgt then 1 else 0 := rfl
  rw [← hOc] at h1 h2
  rw [← hZc] at h2
  set C := Nat.count (fun j => gtok L out o 0 j = tgt) N with hC
  have hmge : N ≤ m := by have := gadv_ge L hL o N 0; omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr : (N : ℝ) = m - ((L : ℝ) - 1) * Oc o m := by
    have : (m : ℝ) = N + (((L - 1 : ℕ) : ℝ)) * Oc o m := by exact_mod_cast h1
    rw [Nat.cast_sub hL] at this
    push_cast at this
    linarith
  have hCr : (C : ℝ) = Zt tgt m + (e - κ) * Oc o m := by
    have : ((Zt tgt m : ℕ) : ℝ) + (if out = tgt then (Oc o m : ℝ) else 0) = C + κ * Oc o m := by
      split_ifs at h2 ⊢ <;> exact_mod_cast h2
    by_cases hot : out = tgt
    · simp only [he, hot, if_true] at this ⊢
      linarith
    · simp only [he, hot, if_false] at this ⊢
      linarith
  have hd : (1 - ((L : ℝ) - 1) * ((Oc o m : ℝ) / m)) = (N : ℝ) / m := by
    rw [hNr]; field_simp
  have hn : ((Zt tgt m : ℝ) / m + (e - κ) * ((Oc o m : ℝ) / m)) = (C : ℝ) / m := by
    rw [hCr]; field_simp
  simp only [Function.comp]
  rw [hd, hn]
  field_simp

theorem count_P (A : ℕ → ℕ) (Q : ℕ → Prop) [DecidablePred Q] (tgt : ℕ)
    (hA : ∀ i, 1 ≤ i → (A i = tgt ↔ Q (i - 1))) :
    ∀ N, Nat.count (fun i => 1 ≤ i ∧ A i = tgt) (N + 1) = Nat.count Q N := by
  intro N
  induction N with
  | zero => simp [Nat.count_succ]
  | succ N ih =>
    rw [Nat.count_succ, ih, Nat.count_succ (p := Q)]
    have : (1 ≤ N + 1 ∧ A (N + 1) = tgt) ↔ Q N := by
      have := hA (N + 1) (by omega)
      simpa using this
    simp only [this]

theorem nth_lim (P : ℕ → Prop) [DecidablePred P] (ρ : ℝ) (hρ : 0 < ρ)
    (h : Tendsto (fun N : ℕ => (Nat.count P (N + 1) : ℝ) / ((N : ℝ) + 1)) atTop (nhds ρ)) :
    Tendsto (fun n : ℕ => (Nat.nth P (n - 1) : ℝ) / n) atTop (nhds ρ⁻¹) := by
  have hinf : (Set.ofPred P).Infinite := by
    intro hfin
    have hb := Nat.count_le_card hfin
    have hz : Tendsto (fun N : ℕ => ((hfin.toFinset.card : ℕ) : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) := by
      have := tendsto_const_div_atTop_nhds_zero_nat ((hfin.toFinset.card : ℕ) : ℝ)
      exact ((tendsto_add_atTop_iff_nat 1).2 this).congr' (by
        filter_upwards with N; push_cast; rfl)
    have hl : Tendsto (fun N : ℕ => (Nat.count P (N + 1) : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) := by
      refine squeeze_zero (fun N => by positivity) (fun N => ?_) hz
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hb (N + 1)
    have := tendsto_nhds_unique h hl
    linarith
  have hsm := Nat.nth_strictMono hinf
  have hu : Tendsto (fun k : ℕ => Nat.nth P k) atTop atTop := hsm.tendsto_atTop
  have hk : ∀ k, Nat.count P (Nat.nth P k + 1) = k + 1 := by
    intro k
    rw [Nat.count_succ, Nat.count_nth_of_infinite hinf k, if_pos (Nat.nth_mem_of_infinite hinf k)]
  have h1 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((Nat.nth P k : ℝ) + 1)) atTop (nhds ρ) := by
    have := h.comp hu
    refine this.congr (fun k => ?_)
    simp [Function.comp, hk k]
  have h2 : Tendsto (fun k : ℕ => (((Nat.nth P k : ℝ) + 1) / ((k + 1 : ℕ) : ℝ))) atTop (nhds ρ⁻¹) := by
    have := h1.inv₀ hρ.ne'
    refine this.congr (fun k => ?_)
    simp [inv_div]
  have h4 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) := by
    have := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    exact ((tendsto_add_atTop_iff_nat 1).2 this).congr' (by
      filter_upwards with N; push_cast; rfl)
  have h5 := h2.sub h4
  rw [sub_zero] at h5
  have h6 : Tendsto (fun k : ℕ => (Nat.nth P k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (nhds ρ⁻¹) := by
    refine h5.congr (fun k => ?_)
    push_cast
    ring
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa using h6


def oo (i : ℕ) : Bool := decide (tm i = 1 ∧ tm (i + 1) = 0 ∧ tm (i + 2) = 1)

theorem oo_no : ∀ i, oo i = true → ∀ k, 1 ≤ k → k < 3 → oo (i + k) = false := by
  intro i hi k hk1 hk2
  simp only [oo, decide_eq_true_eq] at hi
  have n3a := tm_no3 i
  have n3b : ¬ (tm (i + 1) = tm (i + 2) ∧ tm (i + 2) = tm (i + 3)) := tm_no3 (i + 1)
  have n5 := tm_no10101 i
  have t1 := tm_le i
  have t2 := tm_le (i + 1)
  have t3 := tm_le (i + 2)
  have t4 := tm_le (i + 3)
  have t5 := tm_le (i + 4)
  interval_cases k <;> simp only [oo, decide_eq_false_iff_not, Nat.add_assoc, Nat.reduceAdd] <;> intro h <;> omega

theorem oo_cnt : ∀ i, oo i = true → (∑ k ∈ Finset.range 3, if tm (i + k) = 0 then 1 else 0) = 1 := by
  intro i hi
  simp only [oo, decide_eq_true_eq] at hi
  obtain ⟨h0, h1, h2⟩ := hi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp [h0, h1, h2]

theorem oo_rep : ∀ s ℓ, rep101 (tmFrom s (ℓ + 3)) =
    if oo s = true then 0 :: rep101 (tmFrom (s + 3) ℓ) else tm s :: rep101 (tmFrom (s + 1) (ℓ + 3 - 1)) := by
  intro s ℓ
  have e1 : tmFrom s (ℓ + 3) = tm s :: tm (s + 1) :: tm (s + 2) :: tmFrom (s + 3) ℓ := by
    rw [show ℓ + 3 = ℓ + 1 + 1 + 1 from rfl, tmFrom_succ, tmFrom_succ, tmFrom_succ]
  have e2 : tmFrom (s + 1) (ℓ + 3 - 1) = tm (s + 1) :: tm (s + 2) :: tmFrom (s + 3) ℓ := by
    rw [show ℓ + 3 - 1 = ℓ + 1 + 1 from rfl, tmFrom_succ, tmFrom_succ]
  rw [e1, e2]
  rcases tm_le s with h0 | h0 <;> rcases tm_le (s + 1) with h1 | h1 <;> rcases tm_le (s + 2) with h2 | h2 <;> simp [oo, rep101, h0, h1, h2]


theorem Oc_succ (m : ℕ) : Oc oo (m + 1) = Oc oo m + (if oo m = true then 1 else 0) := by
  unfold Oc; rw [Finset.sum_range_succ]
theorem Oc_even (k : ℕ) : Oc oo (2 * k) + 2 * dd k = k + tm k := by
  induction k with
  | zero => simp [Oc, dd, tm]
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [e, Oc_succ, Oc_succ, dd_succ]
    have e3 : tm (2 * k + 2) = tm (k + 1) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact tm_even _
    have e4 : tm (2 * k + 3) = 1 - tm (k + 1) := by
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring]; exact tm_odd _
    simp only [oo, decide_eq_true_eq, Nat.add_assoc, Nat.reduceAdd]
    have h1 := tm_le k
    have h2 := tm_le (k + 1)
    have e0 := tm_even k
    have e1 := tm_odd k
    split_ifs <;> omega
theorem oo_tend : Tendsto (fun m : ℕ => (Oc oo m : ℝ) / m) atTop (nhds (1 / 6)) := by
  have hmono : ∀ m, Oc oo m ≤ Oc oo (m + 1) ∧ Oc oo (m + 1) ≤ Oc oo m + 1 := by
    intro m; rw [Oc_succ]; split_ifs <;> omega
  have key : ∀ m, 6 * Oc oo m ≤ m + 24 * (Nat.log 2 m + 1) ∧ m ≤ 6 * Oc oo m + 24 * (Nat.log 2 m + 1) := by
    intro m
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have := dd_bound k
      have := Oc_even k
      have := tm_le k
      have := Nat.log_mono_right (b := 2) (show k ≤ 2 * k by omega)
      omega
    · have := dd_bound k
      have := Oc_even k
      have := tm_le k
      have := hmono (2 * k)
      have := Nat.log_mono_right (b := 2) (show k ≤ 2 * k + 1 by omega)
      omega
  have := tend_of_nat (Oc oo) 1 6 24 (by norm_num) (fun m => by have := key m; omega) (fun m => by have := key m; omega)
  simpa using this

theorem A_eq (i : ℕ) (hi : 1 ≤ i) : A286052 i = gtok 3 0 oo 0 (i - 1) := by
  unfold A286052
  rw [tmWord_eq]
  apply getD_tok rep101 3 0 (by norm_num) oo oo_rep
  have := gadv_le 3 (by norm_num) oo (i - 1) 0
  omega

theorem final_aux : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds (4 / 3)) := by
  have hA : ∀ i, 1 ≤ i → (A286052 i = 0 ↔ gtok 3 0 oo 0 (i - 1) = 0) := by
    intro i hi; rw [A_eq i hi]
  have hcount := count_P A286052 (fun j => gtok 3 0 oo 0 j = 0) 0 hA
  have hr := ratio_tendsto 3 0 0 1 (by norm_num) oo oo_no oo_cnt (1 / 6) oo_tend
    (tend_Zt 0 (by norm_num)) (by norm_num)
  have hρ : (1 / 2 + ((if 0 = 0 then (1 : ℝ) else 0) - ((1 : ℕ) : ℝ)) * (1 / 6)) / (1 - (((3 : ℕ) : ℝ) - 1) * (1 / 6)) = 3 / 4 := by
    norm_num
  rw [hρ] at hr
  have h := nth_lim (fun i => 1 ≤ i ∧ A286052 i = 0) (3 / 4) (by norm_num) (by simpa [hcount] using hr)
  have e : (4 / 3 : ℝ) = (3 / 4)⁻¹ := by norm_num
  rw [e]
  exact h

end OMA.P286053

theorem OMA.solution : type_of% @OMA.S_oeis_a286053.main := OMA.P286053.final_aux
