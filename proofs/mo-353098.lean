import OMAStatements.S_mo_353098
import Mathlib

open OMA.S_mo_353098
open Filter Topology

theorem re_eq (k : ℕ) (u : ℝ) :
    rootEquation k u = u ^ (2 * k + 2) * ((2 * k + 3 : ℝ) + (2 * k + 2) * u) := by
  unfold rootEquation degree
  rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega]
  push_cast
  ring

theorem deg_eq (k : ℕ) : (degree k : ℝ) = 2 * k + 3 := by
  unfold degree; push_cast; ring

theorem part1 (k : ℕ) (x : ℝ) (hx : x < 0) :
    deriv (secant k) x = 0 ↔ rootEquation k (-x) = 1 := by
  have hx1 : x - 1 ≠ 0 := by linarith
  have hd := ((hasDerivAt_pow (degree k) x).sub_const 1).div
    ((hasDerivAt_id x).sub_const 1) hx1
  change HasDerivAt (secant k) _ x at hd
  rw [hd.deriv, re_eq, div_eq_zero_iff]
  have hsq : (x - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hx1
  simp only [id_eq, hsq, or_false]
  rw [deg_eq]
  unfold degree
  rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega]
  rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ,
    Even.neg_pow ⟨k + 1, by ring⟩]
  constructor <;> intro h <;> linear_combination (-1 : ℝ) * h

theorem F_strict (k : ℕ) (v w : ℝ) (hv : 0 < v) (hvw : v < w) :
    v ^ (2 * k + 2) * ((2 * k + 3 : ℝ) + (2 * k + 2) * v)
      < w ^ (2 * k + 2) * ((2 * k + 3 : ℝ) + (2 * k + 2) * w) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  apply mul_lt_mul (pow_lt_pow_left₀ hvw hv.le (by omega)) (by nlinarith) (by nlinarith)
    (pow_nonneg (by linarith) _)

theorem exists_root (k : ℕ) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ u ^ (2 * k + 2) * ((2 * k + 3 : ℝ) + (2 * k + 2) * u) = 1 := by
  set f : ℝ → ℝ := fun u => u ^ (2 * k + 2) * ((2 * k + 3 : ℝ) + (2 * k + 2) * u) with hf
  have hc : ContinuousOn f (Set.Icc 0 1) := by
    rw [hf]; fun_prop
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (1 : ℝ) ∈ Set.Ioo (f 0) (f 1) := by
    rw [Set.mem_Ioo, hf]
    simp only
    rw [zero_pow (by omega), one_pow]
    constructor <;> nlinarith
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := intermediate_value_Ioo zero_le_one hc h1
  exact ⟨u, hu0, hu1, hu⟩

theorem lim_aux (n : ℕ) :
    Tendsto (fun k : ℕ => Real.log (4 * (k : ℝ) + 5) ^ n / (2 * (k : ℝ) + 2)) atTop (𝓝 0) := by
  have hT := Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) (-1 / 2) n (by norm_num)
  have hg : Tendsto (fun k : ℕ => 4 * (k : ℝ) + 5) atTop atTop :=
    tendsto_atTop_add_const_right _ 5
      ((tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  refine (hT.comp hg).congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply]
  congr 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_353098.main := by
  refine ⟨part1, ?_⟩
  choose u hu0 hu1 hu using exists_root
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  have hD : ∀ k : ℕ, 0 < (2 * k + 3 : ℝ) + (2 * k + 2) * u k := by
    intro k; have := hu0 k; have := hk0 k; positivity
  have hlog : ∀ k : ℕ, (2 * k + 2 : ℝ) * Real.log (u k)
      + Real.log ((2 * k + 3 : ℝ) + (2 * k + 2) * u k) = 0 := by
    intro k
    have h := congrArg Real.log (hu k)
    rw [Real.log_mul (pow_ne_zero _ (hu0 k).ne') (hD k).ne', Real.log_pow, Real.log_one] at h
    push_cast at h
    linarith
  have hε : ∀ k : ℕ, 1 - u k ≤ -Real.log (u k) := by
    intro k; linarith [Real.log_le_sub_one_of_pos (hu0 k)]
  have hlo : ∀ k : ℕ, -(1 - u k) / u k ≤ Real.log (u k) := by
    intro k
    have h := Real.one_sub_inv_le_log_of_pos (hu0 k)
    have hne := (hu0 k).ne'
    have : -(1 - u k) / u k = 1 - (u k)⁻¹ := by field_simp; ring
    linarith
  have hub : ∀ k : ℕ, 1 - u k ≤ Real.log (4 * (k : ℝ) + 5) / (2 * k + 2) := by
    intro k
    have hk := hk0 k
    have hDle : (2 * k + 3 : ℝ) + (2 * k + 2) * u k ≤ 4 * k + 5 := by nlinarith [hu1 k]
    have hl := Real.log_le_log (hD k) hDle
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hε k, hlog k]
  -- ε → 0 and u → 1
  have hε0 : Tendsto (fun k => 1 - u k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using lim_aux 1)
      (fun k => by linarith [hu1 k]) (fun k => by simpa using hub k)
  have hu1l : Tendsto u atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hε0
    simpa using this
  have hε2 : Tendsto (fun k : ℕ => (2 * k + 2 : ℝ) * (1 - u k) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lim_aux 2)
      (fun k => by have := hk0 k; positivity) (fun k => ?_)
    have hk := hk0 k
    have hp : (0 : ℝ) < 2 * k + 2 := by positivity
    have h0 : 0 ≤ 1 - u k := by linarith [hu1 k]
    have hsq : (1 - u k) ^ 2 ≤ (Real.log (4 * (k : ℝ) + 5) / (2 * k + 2)) ^ 2 :=
      pow_le_pow_left₀ h0 (hub k) 2
    calc (2 * k + 2 : ℝ) * (1 - u k) ^ 2
        ≤ (2 * k + 2) * (Real.log (4 * (k : ℝ) + 5) / (2 * k + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hp.le
      _ = Real.log (4 * (k : ℝ) + 5) ^ 2 / (2 * k + 2) := by field_simp
  have hc : Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ) + 3)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 3
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  refine ⟨u, fun k => ⟨hu0 k, hu1 k, by rw [re_eq]; exact hu k, ?_⟩, ?_, ?_⟩
  · intro v hv hvr
    rw [re_eq] at hvr
    rcases lt_trichotomy v (u k) with h | h | h
    · have := F_strict k v (u k) hv h; linarith [hu k]
    · exact h
    · have := F_strict k (u k) v (hu0 k) h; linarith [hu k]
  · -- E = A + B
    have hA : Tendsto (fun k : ℕ => (2 * k + 3 : ℝ) * (1 - u k) + (2 * k + 2) * Real.log (u k))
        atTop (𝓝 0) := by
      have hlow : Tendsto (fun k : ℕ => (1 - u k) - (2 * k + 2 : ℝ) * (1 - u k) ^ 2 / u k)
          atTop (𝓝 0) := by
        have := hε0.sub (hε2.div hu1l one_ne_zero)
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hε0 (fun k => ?_) (fun k => ?_)
      · have hk := hk0 k
        have hp : (0 : ℝ) ≤ 2 * k + 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_left (hlo k) hp
        have heq : (2 * k + 3 : ℝ) * (1 - u k) + (2 * k + 2) * (-(1 - u k) / u k)
            = (1 - u k) - (2 * k + 2 : ℝ) * (1 - u k) ^ 2 / u k := by
          have hne := (hu0 k).ne'
          field_simp
          ring
        simp only
        linarith
      · have hk := hk0 k
        have hp : (0 : ℝ) ≤ 2 * k + 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_left (hε k) hp
        simp only
        nlinarith
    have hB : Tendsto (fun k : ℕ => Real.log (1 / 2 + u k / 2 - u k * (1 / (2 * (k : ℝ) + 3)) / 2))
        atTop (𝓝 0) := by
      have harg : Tendsto (fun k : ℕ => 1 / 2 + u k / 2 - u k * (1 / (2 * (k : ℝ) + 3)) / 2)
          atTop (𝓝 1) := by
        have := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hu1l.div_const 2)).sub
          ((hu1l.mul hc).div_const 2)
        convert this using 2
        norm_num
      have := harg.log one_ne_zero
      simpa using this
    have hAB := hA.add hB
    rw [add_zero] at hAB
    refine hAB.congr' (Eventually.of_forall fun k => ?_)
    have hk := hk0 k
    have hN : (0 : ℝ) < 2 * k + 3 := by positivity
    have harg : 1 / 2 + u k / 2 - u k * (1 / (2 * (k : ℝ) + 3)) / 2
        = ((2 * k + 3 : ℝ) + (2 * k + 2) * u k) / (2 * (2 * k + 3)) := by
      field_simp
      ring
    simp only
    rw [harg, Real.log_div (hD k).ne' (by positivity), deg_eq]
    linarith [hlog k]
  · have hden : Tendsto (fun k : ℕ => 1 + u k - u k * (1 / (2 * (k : ℝ) + 3))) atTop (𝓝 2) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).add hu1l).sub (hu1l.mul hc)
      convert this using 2
      norm_num
    have hlim := hu1l.neg.div hden (by norm_num)
    refine hlim.congr' (Eventually.of_forall fun k => ?_)
    have hk := hk0 k
    have hN : (0 : ℝ) < 2 * k + 3 := by positivity
    have hpos : 0 < 1 + u k - u k * (1 / (2 * (k : ℝ) + 3)) := by
      have : u k * (1 / (2 * (k : ℝ) + 3)) ≤ u k * 1 := by
        apply mul_le_mul_of_nonneg_left _ (hu0 k).le
        rw [div_le_one hN]; linarith
      linarith [hu0 k]
    show -u k / (1 + u k - u k * (1 / (2 * (k : ℝ) + 3))) = (degree k : ℝ) * (-u k) ^ degree k
    rw [div_eq_iff hpos.ne', deg_eq]
    unfold degree
    have e : (-u k) ^ (2 * k + 3) = -(u k ^ (2 * k + 2) * u k) := by
      rw [Odd.neg_pow ⟨k + 1, by ring⟩, pow_succ]
    rw [e]
    have hc' : (2 * k + 3 : ℝ) * (1 / (2 * k + 3)) = 1 := by field_simp
    linear_combination (u k) * hu k - (u k ^ (2 * k + 2) * u k ^ 2) * hc'
