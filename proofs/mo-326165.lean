import OMAStatements.S_mo_326165

open MeasureTheory Set Filter Real
open scoped Topology
open OMA.S_mo_326165

namespace OMA.X_mo_326165

noncomputable def kernel (s x t : ℝ) := t ^ (s-1) * exp (-t^2 + 2*x*t)

lemma kernel_nonneg (s x : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kernel s x t :=
  mul_nonneg (Real.rpow_nonneg ht _) (exp_pos _).le

lemma kernel_mono (s : ℝ) {x a t : ℝ} (h : x ≤ a) (ht : 0 ≤ t) :
    kernel s x t ≤ kernel s a t := by
  unfold kernel
  gcongr

lemma kernel_int (s x : ℝ) (hs : 0 < s) :
    IntegrableOn (kernel s x) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)
    (s := s-1) (by linarith)).const_mul (exp (2*x^2))
  apply h.mono' (by unfold kernel; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (kernel_nonneg _ _ ht.le)]
  unfold kernel
  calc
    _ ≤ t ^ (s-1) * exp (2*x^2 + -(1/2)*t^2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (t-2*x)]
    _ = _ := by rw [Real.exp_add]; ring

lemma shift (s x : ℝ) {t : ℝ} (ht : 0 < t) :
    kernel (s+1) x t = t * kernel s x t := by
  unfold kernel
  rw [show s+1-1 = (s-1)+1 by ring, Real.rpow_add_one ht.ne']
  ring

lemma dkernel (s x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => kernel s u t) (2*kernel (s+1) x t) x := by
  rw [shift _ _ ht]
  unfold kernel
  apply (((((hasDerivAt_id x).const_mul 2).mul_const t).const_add (-(t^2))).exp.const_mul
    (t^(s-1))).congr_deriv
  simp only [id_eq]
  ring

lemma dmoment (s x : ℝ) (hs : 0 < s) :
    HasDerivAt (moment s) (2*moment (s+1) x) x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hmeas (r v : ℝ) : AEStronglyMeasurable (kernel r v) μ := by
    unfold kernel
    fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun v t => kernel s v t) (F' := fun v t => 2*kernel (s+1) v t)
    (s := Iio (x+1)) (bound := fun t => 2*kernel (s+1) (x+1) t)
    (Iio_mem_nhds (by linarith : x < x+1)) (.of_forall fun _ => hmeas _ _)
    (kernel_int s x hs) ((hmeas (s+1) x).const_mul 2)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      intro v hv
      rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (kernel_nonneg _ _ ht.le))]
      exact mul_le_mul_of_nonneg_left (kernel_mono _ hv.le ht.le) (by norm_num))
    ((kernel_int (s+1) (x+1) (by linarith)).const_mul 2)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact fun v _ => dkernel s v ht)
  change HasDerivAt (fun v => ∫ t in Ioi (0:ℝ), kernel s v t) (2*moment (s+1) x) x
  simpa only [moment, kernel, μ, integral_const_mul] using h.2

lemma moment_zero (s : ℝ) (hs : 0 < s) : moment s 0 = Gamma (s/2)/2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := s-1) (by norm_num) (by linarith)
  simpa [moment, Real.rpow_two, div_eq_inv_mul] using h

lemma moment_bot (s : ℝ) (hs : 0 < s) : Tendsto (moment s) atBot (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0:ℝ))) (l := atBot) (F := kernel s) (f := fun _ => 0)
    (kernel s 0) (by apply Eventually.of_forall; intro x; unfold kernel; fun_prop)
    (by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (kernel_nonneg _ _ ht.le)]
      exact kernel_mono _ hx ht.le)
    (kernel_int s 0 hs) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have hlin : Tendsto (fun x : ℝ => x * (2*t)) atBot atBot :=
        (tendsto_mul_const_atBot_of_pos (by linarith [ht.out])).2 tendsto_id
      have he := Real.tendsto_exp_atBot.comp hlin
      have hp := he.const_mul (t^(s-1) * exp (-t^2))
      simpa [kernel, Real.exp_add, Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using hp)
  change Tendsto (fun v => moment s v) atBot (𝓝 0)
  simpa [moment, kernel] using h

lemma moment_mono (s : ℝ) (hs : 0 < s) : Monotone (moment s) := by
  intro a b hab
  apply integral_mono_ae (kernel_int s a hs) (kernel_int s b hs)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact kernel_mono s hab ht.le

lemma recurrence (s x : ℝ) (hs : 0 < s) :
    s*moment s x + 2*x*moment (s+1) x - 2*moment (s+1+1) x = 0 := by
  let g (t : ℝ) := t^s * exp (-t^2+2*x*t)
  let g' (t : ℝ) := s*kernel s x t + (2*x)*kernel (s+1) x t - 2*kernel (s+1+1) x t
  have hder (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt g (g' t) t := by
    have h : HasDerivAt (fun u : ℝ => -u^2+2*x*u) (-2*t+2*x) t := by
      apply (((hasDerivAt_id t).pow 2).neg.add ((hasDerivAt_id t).const_mul (2*x))).congr_deriv
      simp only [id_eq]
      ring
    have H := (Real.hasDerivAt_rpow_const (p := s) (Or.inl ht.ne')).mul h.exp
    apply H.congr_deriv
    dsimp only [g']
    rw [shift (s+1) x ht, shift s x ht]
    unfold kernel
    have hpow : t^s = t^(s-1)*t := by
      convert Real.rpow_add_one ht.ne' (s-1) using 2 <;> ring
    rw [hpow]
    ring
  have i₀ := (kernel_int s x hs).const_mul s
  have i₁ := (kernel_int (s+1) x (by linarith)).const_mul (2*x)
  have i₂ := (kernel_int (s+1+1) x (by linarith)).const_mul 2
  have hcont : Continuous g := (Real.continuous_rpow_const hs.le).mul (by fun_prop)
  have htop : Tendsto g atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 one_pos)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht _) (exp_pos _).le
    · filter_upwards [eventually_ge_atTop (2*x+1), eventually_ge_atTop (0:ℝ)] with t htx ht
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht _)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ht (sub_nonneg.mpr htx)]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hder
    ((i₀.add i₁).sub i₂) htop
  change (∫ t in Ioi (0:ℝ), s*kernel s x t + (2*x)*kernel (s+1) x t -
    2*kernel (s+1+1) x t) = 0 - g 0 at h
  have i₀₁ : IntegrableOn (fun t => s*kernel s x t + (2*x)*kernel (s+1) x t) (Ioi 0) :=
    i₀.add i₁
  rw [integral_sub i₀₁ i₂, integral_add i₀ i₁] at h
  simpa only [integral_const_mul,
    moment, kernel, g, Real.zero_rpow hs.ne', zero_mul, sub_zero] using h

noncomputable def lin (s A B x : ℝ) := A*moment s x + B*moment s (-x)

lemma dlin (s A B x : ℝ) (hs : 0 < s) :
    HasDerivAt (lin s A B) (lin (s+1) (2*A) (-2*B) x) x := by
  have h := ((dmoment s x hs).const_mul A).add
    (((dmoment s (-x) hs).comp x (hasDerivAt_id x).neg).const_mul B)
  apply h.congr_deriv
  dsimp [lin]
  ring

lemma lin_bot (s A B : ℝ) (hs : 0 < s) : Tendsto (lin s A B) atBot (𝓝 0) ↔ B = 0 := by
  constructor
  · intro h
    by_contra hn
    have h₁ := (moment_bot s hs).const_mul A
    have h₂ := (h.sub h₁).div_const B
    have h₃ : Tendsto (fun t => moment s (-t)) atBot (𝓝 0) := by
      simpa [lin, hn] using h₂
    have h₄ : moment s 0 ≤ 0 := ge_of_tendsto h₃
      ((eventually_le_atBot (0:ℝ)).mono fun t ht => moment_mono s hs (by linarith : 0 ≤ -t))
    rw [moment_zero s hs] at h₄
    linarith [Real.Gamma_pos_of_pos (by linarith : 0 < s/2)]
  · rintro rfl
    change Tendsto (fun x => lin s A 0 x) atBot (𝓝 0)
    simpa [lin] using (moment_bot s hs).const_mul A

end OMA.X_mo_326165

open OMA.X_mo_326165

theorem OMA.solution : type_of% @OMA.S_mo_326165.main := by
  intro l hl _ a b
  let s := -l
  let A := a / Gamma (s/2)
  let B := A + b / Gamma s
  have hs : 0 < s := neg_pos.mpr hl
  have h₁ : hermiteSolution l a b = lin s A B := by
    funext x
    dsimp [hermiteSolution, lin, s, A, B]
    ring
  have D (r P Q : ℝ) (hr : 0 < r) : deriv (lin r P Q) = lin (r+1) (2*P) (-2*Q) :=
    funext fun x => (dlin r P Q x hr).deriv
  change Differentiable ℝ (hermiteSolution l a b) ∧ _
  rw [h₁, D _ _ _ hs]
  refine ⟨fun x => (dlin _ _ _ x hs).differentiableAt,
    fun x => (dlin _ _ _ x (by linarith)).differentiableAt, ?_, ?_⟩
  · intro x
    rw [D _ _ _ (by linarith)]
    dsimp [lin]
    have h := recurrence s x hs
    have h' := recurrence s (-x) hs
    have hl' : l = -s := by dsimp [s]; ring
    rw [hl']
    linear_combination (-2*A)*h + (-2*B)*h'
  · rw [lin_bot _ _ _ (by linarith)]
    have hg := (Real.Gamma_pos_of_pos hs).ne'
    have hg' := (Real.Gamma_pos_of_pos (by linarith : 0 < s/2)).ne'
    change -2 * (a / Gamma (s/2) + b / Gamma s) = 0 ↔ a * Gamma s + b * Gamma (s/2) = 0
    field_simp
    constructor <;> intro h <;> linarith

