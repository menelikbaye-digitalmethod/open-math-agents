import OMAStatements.S_mo_173492
import Mathlib

open OMA.S_mo_173492 Set Filter Topology

private lemma Li2_cont : ContinuousOn Li2 (Icc 0 1) := by
  refine continuousOn_tsum (u := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (fun _ => by fun_prop)
    (by simpa [add_comm] using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)))
    fun n x hx => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := hx.1; positivity)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ hx.1 hx.2) (by positivity)

private lemma Li2_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Li2 (-Real.log (1 - x) / x) x := by
  obtain ⟨hx0, hx1⟩ := hx
  set r : ℝ := (1 + x) / 2 with hr
  have hxr : x < r := by linarith
  have hr1 : r < 1 := by linarith
  have hr0 : 0 < r := by linarith
  have hsr : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0.le hr1
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (0 : ℝ) r →
      HasDerivAt (fun z : ℝ => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (y ^ n / ((n : ℝ) + 1)) y := fun n y _ => by
    refine ((hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 2)).congr_deriv ?_
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp; field_simp
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo (0 : ℝ) r → ‖y ^ n / ((n : ℝ) + 1)‖ ≤ r ^ n := fun n y hy => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hy.1; positivity)]
    exact (div_le_self (by have := hy.1; positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
      (pow_le_pow_left₀ hy.1.le hy.2.le n)
  have hs0 : Summable fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun n =>
      (div_le_self (by positivity) (by have : (1 : ℝ) ≤ n + 1 := by { linarith [Nat.cast_nonneg (α := ℝ) n] }; nlinarith)).trans
        ((pow_le_pow_of_le_one hx0.le hx1.le (by omega)).trans (pow_le_pow_left₀ hx0.le hxr.le n))) hsr
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (z : ℝ) => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
    (g' := fun (n : ℕ) (y : ℝ) => y ^ n / ((n : ℝ) + 1)) (u := fun n : ℕ => r ^ n) (t := Ioo (0 : ℝ) r)
    (y₀ := x) (y := x) hsr isOpen_Ioo isPreconnected_Ioo hg hg' ⟨hx0, hxr⟩ hs0 ⟨hx0, hxr⟩
  have hsum := (Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_pos hx0])).div_const x
  have e2 : (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) / x) = fun n : ℕ => x ^ n / ((n : ℝ) + 1) := by
    funext n; field_simp; ring
  rw [e2] at hsum; rwa [hsum.tsum_eq] at key

theorem OMA.solution : type_of% @OMA.S_mo_173492.main := by
  let phi (x : ℝ) : ℝ := Li2 x + Li2 (1 - x) + Real.log x * Real.log (1 - x)
  have phi_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt phi 0 x := fun x ⟨hx0, hx1⟩ => by
    have h2 := (Li2_deriv (x := 1 - x) ⟨by linarith, by linarith⟩).comp x ((hasDerivAt_id x).const_sub 1)
    have h3 := (Real.hasDerivAt_log hx0.ne').mul (((hasDerivAt_id x).const_sub 1).log (by simp; linarith))
    refine (((Li2_deriv ⟨hx0, hx1⟩).add h2).add h3).congr_deriv ?_
    have : 1 - x ≠ 0 := by linarith
    have := hx0.ne'; simp only [sub_sub_cancel, id]; field_simp; ring
  have phi_const : ∀ x ∈ Ioo (0 : ℝ) 1, phi x = phi (1 / 2) := fun x hx =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (phi_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (phi_deriv y hy).deriv) hx ⟨by norm_num, by norm_num⟩
  have hlog : Tendsto (fun x : ℝ => Real.log x * Real.log (1 - x)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    have hg : Tendsto (fun x : ℝ => |x * Real.log x| / (1 - x)) (𝓝 0) (𝓝 0) := by
      have a : Tendsto (fun x : ℝ => |x * Real.log x|) (𝓝 0) (𝓝 0) := by simpa using Real.continuous_mul_log.abs.tendsto 0
      have b : Tendsto (fun x : ℝ => 1 - x) (𝓝 0) (𝓝 1) := by simpa using (show Continuous fun x : ℝ => (1 : ℝ) - x by fun_prop).tendsto 0
      have h := a.div b one_ne_zero; rwa [zero_div] at h
    refine squeeze_zero_norm' ?_ (hg.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x ⟨hx0, hx1⟩
    have h1x : 0 < 1 - x := by linarith
    have hlog1 : -Real.log (1 - x) ≤ x / (1 - x) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.2 h1x)
      rw [Real.log_inv] at this; have : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (Real.log_nonpos h1x.le (by linarith))]
    calc |Real.log x| * -Real.log (1 - x) ≤ |Real.log x| * (x / (1 - x)) := mul_le_mul_of_nonneg_left hlog1 (abs_nonneg _)
      _ = |x * Real.log x| / (1 - x) := by rw [abs_mul, abs_of_pos hx0]; field_simp
  have hA : Tendsto Li2 (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    simpa [Li2] using ((Li2_cont 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self).tendsto
  have h1 : Li2 1 = Real.pi ^ 2 / 6 := by
    have := ((hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).2 (by simpa using hasSum_zeta_two)).tsum_eq
    simpa [Li2] using this
  have hB : Tendsto (fun x : ℝ => Li2 (1 - x)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
    have h10 : Tendsto (fun x : ℝ => 1 - x) (𝓝 0) (𝓝 1) := by
      simpa using (show Continuous fun x : ℝ => (1 : ℝ) - x by fun_prop).tendsto 0
    have hmap : Tendsto (fun x : ℝ => 1 - x) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[Icc (0 : ℝ) 1] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨h10.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
    have := (Li2_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hmap
    rwa [h1] at this
  have hne : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo (by norm_num)]; exact ⟨le_rfl, zero_le_one⟩)
  have hc : Tendsto phi (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (phi (1 / 2))) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (phi_const x hx).symm)
  have ht : Tendsto phi (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (Real.pi ^ 2 / 6)) := by simpa using (hA.add hB).add hlog
  have h := tendsto_nhds_unique hc ht
  have e : phi (1 / 2) = 2 * Li2 (1 / 2) + Real.log 2 ^ 2 := by
    dsimp only [phi]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_one]; ring
  linarith
