import OMAStatements.S_mo_424659
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN S a γ p q hγ hγS hγp hpa hγq hqmin r hr0 hrec F D
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_sub : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  have hS_pos : 0 < S := by
    dsimp only [S]
    positivity
  have ha_gt1 : 1 < a := by
    dsimp only [a, S]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [lt_div_iff₀ hN_sub]
    linarith
  have ha_sub_pos : 0 < a - 1 := by linarith
  have ha_pos : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have ha_sub_ne : a - 1 ≠ 0 := ne_of_gt ha_sub_pos
  have hq_lt_S : q < S := lt_of_lt_of_le hqmin (min_le_right _ _)
  have hS_eq_2a : S = 2 * a := by
    dsimp only [a]
    ring
  have hD_pos : 0 < D := by
    have hD_eq : D = a * (S - q) / (a - 1) := by
      dsimp only [D, F]
      field_simp [ha_sub_ne]
      rw [hS_eq_2a]
      ring
    rw [hD_eq]
    have hSq : 0 < S - q := by linarith
    positivity
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      field_simp [ha_sub_ne]
      ring
  have hr_closed : ∀ k : ℕ, r k = F + D * a ^ k := by
    intro k
    induction k with
    | zero =>
      rw [hr0, pow_zero, mul_one]
      dsimp only [D]
      ring
    | succ k ih =>
      rw [hrec k, ih, pow_succ]
      dsimp only [F]
      field_simp [ha_sub_ne]
      ring
  have hinv_lt1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha_gt1
  have hinv_nonneg : 0 ≤ a⁻¹ := by positivity
  have hpow_zero : Tendsto (fun k : ℕ => (a⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt1
  have hden_lim : Tendsto (fun k : ℕ => D + F * (a⁻¹) ^ k) atTop (𝓝 D) := by
    have := (tendsto_const_nhds (x := D)).add (hpow_zero.const_mul F)
    simpa using this
  have hlim1 : Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, a ^ (i + 1)) / r k)
      atTop (𝓝 (a / ((a - 1) * D))) := by
    have hnum_lim : Tendsto (fun k : ℕ => (a / (a - 1)) * (1 - (a⁻¹) ^ k))
        atTop (𝓝 (a / (a - 1))) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_zero).const_mul (a / (a - 1))
      simpa using this
    have hdiv_lim : Tendsto (fun k : ℕ => ((a / (a - 1)) * (1 - (a⁻¹) ^ k)) / (D + F * (a⁻¹) ^ k))
        atTop (𝓝 ((a / (a - 1)) / D)) := hnum_lim.div hden_lim hD_ne
    have htarget : (a / (a - 1)) / D = a / ((a - 1) * D) := div_div a (a - 1) D
    rw [htarget] at hdiv_lim
    refine hdiv_lim.congr fun k => ?_
    rw [hgeom k, hr_closed k]
    have hak_ne : a ^ k ≠ 0 := pow_ne_zero k ha_ne
    have hinv_pow : (a⁻¹) ^ k = (a ^ k)⁻¹ := inv_pow a k
    rw [hinv_pow]
    field_simp [ha_sub_ne, hak_ne]
    ring
  have hlim2 : Tendsto (fun k : ℕ => a ^ k * r 0 / r k) atTop (𝓝 (S / D)) := by
    have hdiv_lim : Tendsto (fun k : ℕ => S / (D + F * (a⁻¹) ^ k)) atTop (𝓝 (S / D)) :=
      (tendsto_const_nhds (x := S)).div hden_lim hD_ne
    refine hdiv_lim.congr fun k => ?_
    rw [hr0, hr_closed k]
    have hak_ne : a ^ k ≠ 0 := pow_ne_zero k ha_ne
    have hinv_pow : (a⁻¹) ^ k = (a ^ k)⁻¹ := inv_pow a k
    rw [hinv_pow]
    field_simp [hak_ne]
    ring
  exact ⟨hD_pos, hgeom, hlim1, hlim2⟩
