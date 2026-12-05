import OMAStatements.S_mo_286326
section
open OMA.S_mo_286326 Metric MeasureTheory Filter
open scoped Topology
namespace ParallelBody
noncomputable section
def κ (n : ℕ) := volume.real (ball (0:E n) 1)
lemma κpos (n : ℕ) : 0 < κ n := by
  exact ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' (measure_ball_lt_top.ne)
lemma vol (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : V n a = a^(n+1)*κ n := by
  simpa [V,κ,E] using Measure.addHaar_real_closedBall (volume : Measure (E n)) (0:E n) ha
lemma thick (n : ℕ) {a δ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ δ) :
    parallel n a δ = (a+δ)^(n+1)*κ n := by
  rw [parallel,cthickening_closedBall hd ha,add_comm δ a]; exact vol n (add_nonneg ha hd)

lemma inc (n : ℕ) {a δ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ δ) :
    (a+δ)^(n+1)-a^(n+1) ≤ (n+1:ℝ)*2^n*(δ*a^n + δ^(n+1)) := by
  have h := geom_sum₂_mul (a+δ) a (n+1)
  rw [add_sub_cancel_left] at h
  have hb : (a+δ)^n ≤ 2^n*(a^n+δ^n) := by
    rcases le_total a δ with h|h
    · calc
        _ ≤ (2*δ)^n := by gcongr <;> linarith
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha _)) (by positivity)
    · calc
        _ ≤ (2*a)^n := by gcongr <;> linarith
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hd _)) (by positivity)
  have hsum : (∑ i ∈ Finset.range (n+1), (a+δ)^i*a^(n+1-1-i)) ≤ (n+1:ℝ)*(a+δ)^n := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (n+1), (a+δ)^n := by
        apply Finset.sum_le_sum; intro i hi
        have hi' := Finset.mem_range.mp hi
        calc
          _ ≤ (a+δ)^i*(a+δ)^(n+1-1-i) := by gcongr <;> linarith
          _ = _ := by rw [←pow_add]; congr 1; omega
      _ = _ := by simp
  rw [←h]
  calc
    _ ≤ ((n+1:ℝ)*(2^n*(a^n+δ^n)))*δ :=
      mul_le_mul_of_nonneg_right (hsum.trans (mul_le_mul_of_nonneg_left hb (by positivity))) hd
    _ = _ := by rw [pow_succ δ]; ring

lemma scale_eq (n : ℕ) {a δ : ℝ} (ha : 0 ≤ a) :
    scale n a δ = δ*(a^n*(κ n)^((n:ℝ)/(n+1))) + δ^(n+1) := by
  rw [scale,vol n ha, Real.mul_rpow (pow_nonneg ha _) (κpos n).le,
    ← Real.rpow_natCast_mul ha]
  have he : ((n+1:ℕ):ℝ)*((n:ℝ)/(n+1)) = n := by push_cast; field_simp
  rw [he,Real.rpow_natCast]

lemma diverge (n : ℕ) {a : ℝ} (ha : 0 < a) :
      Tendsto (fun δ => parallel n a δ / δ) (𝓝[>] 0) atTop ∧
      Tendsto (fun δ => parallel n a δ / scale n a δ) (𝓝[>] 0) atTop := by
  have hK := κpos n
  have hn : Tendsto (parallel n a) (𝓝[>] 0) (𝓝 (a^(n+1)*κ n)) := by
    have he : (parallel n a) =ᶠ[𝓝[>] 0] (fun δ => (a+δ)^(n+1)*κ n) := by
      filter_upwards [self_mem_nhdsWithin] with δ hd; exact thick n ha.le (le_of_lt hd)
    apply Tendsto.congr' he.symm
    have hl : Continuous (fun δ : ℝ => (a+δ)^(n+1)*κ n) := by fun_prop
    simpa using (hl.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hs : Tendsto (scale n a) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hl : Continuous (scale n a) := by unfold scale; fun_prop
      simpa [scale] using (hl.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with δ hd; change 0 < scale n a δ
      rw [scale_eq n ha.le]; have : 0 < δ := hd; positivity
  have hp : 0 < a^(n+1)*κ n := by positivity
  constructor
  · simpa [div_eq_mul_inv,mul_comm] using tendsto_inv_nhdsGT_zero.atTop_mul_pos hp hn
  · simpa [div_eq_mul_inv,mul_comm] using (tendsto_inv_nhdsGT_zero.comp hs).atTop_mul_pos hp hn
lemma uniform (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ a δ : ℝ, 0 ≤ a → 0 < δ →
    parallel n a δ - V n a ≤ C * scale n a δ := by
  let c := (κ n)^((n:ℝ)/(n+1))
  let T := max 1 c⁻¹
  have hK := κpos n
  have hc : 0 < c := Real.rpow_pos_of_pos hK _
  have hT : 1 ≤ T := le_max_left _ _
  have hTc : 1 ≤ T*c := by
    calc
      _ = c⁻¹*c := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le
  let B := ((n:ℝ)+1)*2^n * κ n
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B*T,mul_pos hB (zero_lt_one.trans_le hT),fun a δ ha hd => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right hTc (show 0 ≤ δ*a^n by positivity)
  have h2 := mul_le_mul_of_nonneg_right hT (show 0 ≤ δ^(n+1) by positivity)
  rw [thick n ha hd.le,vol n ha,←sub_mul,scale_eq n ha]
  calc
    _ ≤ B*(δ*a^n+δ^(n+1)) := by
      simpa [B,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right (inc n ha hd.le) hK.le
    _ ≤ _ := by
      rw [mul_assoc B]; apply mul_le_mul_of_nonneg_left _ hB.le
      change _ ≤ T*(δ*(a^n*c)+δ^(n+1)); linarith
end
end ParallelBody

end

open ParallelBody OMA.S_mo_286326 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_286326.main := fun n => ⟨fun _ => diverge n,uniform n⟩
