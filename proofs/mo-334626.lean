import OMAStatements.S_mo_334626

/-!
# Spectral radius of the unit-circle Kac–Murdock–Szegő matrix

The finite spectral parametrization agrees with George Fikioris,
“Spectral properties of Kac–Murdock–Szegő matrices with a complex parameter”,
arXiv:1804.08140. The large eigenvalue comes from a zero close to a
logarithmically displaced phase. The minimum modulus principle produces
this zero, and the scalar secular equation bounds every competing eigenvalue.
-/

section
namespace FelixKMS
open Filter Set Metric Complex
open scoped Topology

private theorem zero_of_center_lt {F : ℂ → ℂ} (hF : Differentiable ℂ F) {r u : ℝ}
    (hr : 0<r) (hu : 0<u) (hc : ‖F 0‖ < u)
    (hb : ∀ z : ℂ, ‖z‖ = r → u ≤ ‖F z‖) : ∃ z, ‖z‖ ≤ r ∧ F z=0 := by
  by_contra! hno
  have hnone {z : ℂ} (hz : z ∈ closure (ball (0:ℂ) r)) : F z ≠ 0 := by
    apply hno
    rwa [closure_ball _ hr.ne',mem_closedBall,dist_zero_right] at hz
  have hd : DiffContOnCl ℂ (fun z => (F z)⁻¹) (ball 0 r) :=
    ⟨fun z hz => (hF z).differentiableWithinAt.inv (hnone (subset_closure hz)),
     hF.continuous.continuousOn.inv₀ (fun z hz => hnone hz)⟩
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x:=(0:ℂ)) (r:=r)) hd (C:=u⁻¹) (fun z hz => by
      rw [frontier_ball _ hr.ne',mem_sphere,dist_zero_right] at hz
      simpa only [norm_inv] using inv_anti₀ hu (hb z hz))
    (subset_closure (mem_ball_self hr))
  rw [norm_inv] at hm
  exact (lt_irrefl _) ((inv_strictAnti₀ (norm_pos_iff.mpr (hno 0 (by simpa using hr.le))) hc).trans_le hm)

private theorem uniform_from_paths {F : ℕ → ℂ → ℂ}
    (h : ∀ z : ℕ→ℂ, (∀ n, ‖z n‖≤1) → Tendsto (fun n => F n (z n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0<ε) : ∀ᶠ n in atTop, ∀ z, ‖z‖ ≤ 1 → ‖F n z‖ < ε := by
  classical
  let z (n : ℕ) : ℂ := if hn : ∃ z : ℂ, ‖z‖≤1 ∧ ε≤‖F n z‖ then hn.choose else 0
  have hz (n) : ‖z n‖ ≤ 1 := by
    dsimp [z]; split <;> rename_i a
    · exact a.choose_spec.1
    · simp
  filter_upwards [((Metric.tendsto_nhds.mp (h z hz)) ε he)] with n hn w hw
  by_contra! ha
  have hex : ∃ w : ℂ, ‖w‖≤1 ∧ ε≤‖F n w‖ := ⟨w,hw,ha⟩
  rw [dist_zero_right] at hn
  have hh : ε ≤ ‖F n (z n)‖ := by simpa only [z,dif_pos hex] using hex.choose_spec.2
  linarith

/-- A sequence of holomorphic functions converging uniformly on the unit disk to exp(s)-1
has zeros tending to zero. Only the minimum modulus principle is needed. -/
theorem zeros_tendsto {H : ℕ → ℂ → ℂ} (hd : ∀ n, Differentiable ℂ (H n))
    (hu : ∀ s : ℕ → ℂ, (∀ n, ‖s n‖ ≤ 1) →
      Tendsto (fun n => H n (s n) - (Complex.exp (s n) - 1)) atTop (𝓝 0)) :
    ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 0) ∧ ∀ᶠ n in atTop, H n (s n)=0 := by
  classical
  have hex {r : ℝ} (hr : 0<r) (hr' : r≤1/2) :
      ∀ᶠ n in atTop, ∃ z, ‖z‖ ≤ r ∧ H n z=0 := by
    filter_upwards [uniform_from_paths (F:=fun n z => H n z-(Complex.exp z-1)) hu
      (show 0<r/8 by positivity)] with n hn
    apply zero_of_center_lt (hd n) hr (u:=r/4) (by positivity)
    · have h0 := hn (0:ℂ) (by simp)
      simp at h0
      linarith
    · intro z hz
      have hz1 : ‖z‖≤1 := by linarith
      have he := Complex.norm_exp_sub_one_sub_id_le hz1
      have h1 := norm_sub_norm_le (Complex.exp z-1) (H n z)
      rw [norm_sub_rev (Complex.exp z-1) (H n z)] at h1
      have h2 := norm_sub_norm_le z (Complex.exp z-1)
      rw [norm_sub_rev z (Complex.exp z-1)] at h2
      have h3 := hn z hz1
      rw [hz] at he h2
      nlinarith [mul_nonneg hr.le (show 0 ≤ 1/2-r by linarith)]
  let S (n:ℕ) := closedBall (0:ℂ) 1 ∩ (H n) ⁻¹' {0}
  have hS (n) : IsCompact (S n) :=
    (isCompact_closedBall _ _).inter_right (isClosed_singleton.preimage (hd n).continuous)
  let f (n:ℕ) : ℂ := if hs : (S n).Nonempty then
    ((hS n).exists_isMinOn hs continuous_norm.continuousOn).choose else 0
  have spec {n z} (hz:‖z‖≤1) (he:H n z=0) : H n (f n)=0 ∧ ‖f n‖≤‖z‖ := by
    have hzS : z ∈ S n := ⟨by simpa using hz,he⟩
    have hnon : (S n).Nonempty := ⟨z,hzS⟩
    simp only [f,dif_pos hnon]
    have h := ((hS n).exists_isMinOn hnon continuous_norm.continuousOn).choose_spec
    exact ⟨h.1.2,h.2 hzS⟩
  refine ⟨f,Metric.tendsto_nhds.mpr (fun ε he => ?_),?_⟩
  · let r := min (1/2) (ε/2)
    have hr : 0<r := lt_min (by norm_num) (by positivity)
    filter_upwards [hex hr (min_le_left ..)] with n hn
    obtain ⟨z,hz,h⟩ := hn
    rw [dist_zero_right]
    have hsmall : r≤1/2 := min_le_left .. 
    have he' : r ≤ ε/2 := min_le_right .. 
    exact lt_of_le_of_lt (spec (show ‖z‖≤1 by linarith) h).2 (by linarith)
  · filter_upwards [hex (r:=1/2) (by norm_num) le_rfl] with n hn
    obtain ⟨z,hz,h⟩ := hn
    exact (spec (show ‖z‖≤1 by linarith) h).1

end FelixKMS
end

section
namespace FelixKMS
open Filter Set
open scoped Topology

noncomputable def scale (n : ℕ) : ℝ := Real.log n
noncomputable def center (A : ℝ) (b : ℕ → ℝ) (n:ℕ) : ℂ :=
  ((scale n - Real.log (scale n) + Real.log A : ℝ) : ℂ) + (b n : ℂ) * Complex.I

theorem scale_top : Tendsto scale atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem scale_small : Tendsto (fun n : ℕ => scale n / n) atTop (𝓝 0) := by
  simpa [scale,Function.comp_def] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem scale_sq_small : Tendsto (fun n : ℕ => (scale n)^2 / n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (r:=(2:ℕ)) (s:=1) one_pos).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa [scale,Function.comp_def] using h

theorem norm_mul_small {f g : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 0)) {C : ℝ}
    (hg : ∀ᶠ n in atTop, ‖g n‖ ≤ C) : Tendsto (fun n => f n * g n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hg.mono fun n hn => show ‖f n*g n‖ ≤ ‖f n‖*C by rw [norm_mul]; gcongr)
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hf).mul_const C

theorem center_ratio {A : ℝ} {b : ℕ → ℝ} (hb : ∀ n, |b n| ≤ Real.pi)
    {s : ℕ → ℂ} (hs : ∀ n, ‖s n‖ ≤ 1) :
    Tendsto (fun n => (center A b n+s n)/(scale n : ℂ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n => Real.log (scale n) / scale n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp scale_top
  have hi : Tendsto (fun n => ((scale n : ℂ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp scale_top)
  let u (n:ℕ) := ((Real.log A : ℝ):ℂ) + (b n:ℂ)*Complex.I + s n
  have hu : ∀ n, ‖u n‖ ≤ ‖((Real.log A : ℝ):ℂ)‖ + Real.pi + 1 := by
    intro n
    calc
      _ ≤ (‖((Real.log A : ℝ):ℂ)‖+‖(b n:ℂ)*Complex.I‖)+‖s n‖ :=
        (norm_add_le _ _).trans (by gcongr; apply norm_add_le)
      _ ≤ _ := by simpa [Complex.norm_real] using add_le_add
                    (add_le_add_right (hb n) ‖((Real.log A : ℝ):ℂ)‖) (hs n)
  have hlog' : Tendsto (fun n => (Real.log (scale n) : ℂ)/(scale n:ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hlog
  have hout := (tendsto_const_nhds (f:=atTop) (x:=(1:ℂ))).sub hlog' |>.add
    (norm_mul_small hi (Eventually.of_forall hu))
  simp only [sub_zero,add_zero] at hout
  apply hout.congr'
  filter_upwards [scale_top.eventually_gt_atTop 0] with n hn
  dsimp [center,u]
  push_cast
  have hn' : (scale n:ℂ)≠0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem nat_ratio {w : ℕ→ℂ} (hw : Tendsto (fun n => w n/(scale n:ℂ)) atTop (𝓝 1)) :
    Tendsto (fun n => w n / (n:ℂ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => (scale n:ℂ)/(n:ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp scale_small
  have h := hw.mul hs
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [scale_top.eventually_gt_atTop 0] with n hn
  field_simp [show (scale n : ℂ) ≠ 0 by exact_mod_cast hn.ne']

theorem log_error {w : ℕ → ℂ} (hw : Tendsto (fun n => w n/(scale n:ℂ)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n:ℂ)*Complex.log (1+w n/(n:ℂ))-w n) atTop (𝓝 0) := by
  have hw0 := nat_ratio hw
  have hsq : Tendsto (fun n : ℕ => ‖w n‖^2 / n) atTop (𝓝 0) := by
    have h := ((hw.norm.pow 2).mul scale_sq_small)
    simp only [norm_one,one_pow,mul_zero] at h
    apply h.congr'
    filter_upwards [scale_top.eventually_gt_atTop 0] with n hn
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
    field_simp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hsq
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hw0).eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    eventually_gt_atTop 0] with n hn hn'
  set z := w n/(n:ℂ)
  have hn0 : (n:ℂ)≠0 := by exact_mod_cast hn'.ne'
  have ez : (n:ℂ)*z = w n := by dsimp [z]; field_simp
  rw [← ez,← mul_sub, norm_mul, Complex.norm_natCast]
  have ht := Complex.norm_log_one_add_sub_self_le (z:=z) (show ‖z‖<1 by linarith)
  have hu : ‖Complex.log (1+z)-z‖ ≤ ‖z‖^2 := by
    have hpos : 0<1-‖z‖ := by linarith
    rw [← div_eq_mul_inv] at ht
    apply ht.trans
    rw [div_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg ‖z‖) (show 0≤1-2*‖z‖ by linarith)]
  calc
    _ ≤ (n:ℝ)*‖z‖^2 := by gcongr
    _ = _ := by dsimp [z]; rw [norm_div,Complex.norm_natCast]; field_simp

end FelixKMS
end

section
namespace FelixKMS
open Filter Set Complex
open scoped Topology

noncomputable def phase (ρ : ℂ) (n:ℕ) := Complex.arg ((1-ρ^2)/ρ^(n+1))

theorem one_sub_sq_ne {ρ : ℂ} (hp : ρ ≠ 1) (hm : ρ ≠ -1) : 1-ρ^2 ≠ 0 := by
  intro he
  have h : (ρ-1)*(ρ+1)=0 := by linear_combination -he
  rcases mul_eq_zero.mp h with h|h
  · exact hp (sub_eq_zero.mp h)
  · exact hm (eq_neg_of_add_eq_zero_left h)

private theorem exp_center {ρ : ℂ} (hρ : ‖ρ‖=1) (hp : ρ≠1) (hm : ρ≠ -1) {n : ℕ}
    (hn : 0<(n:ℝ)) (hl : 0<scale n) :
    Complex.exp (center ‖1-ρ^2‖ (phase ρ) n) =
      (n:ℂ) * ((1-ρ^2)/ρ^(n+1)) / (scale n:ℂ) := by
  let A := ‖1-ρ^2‖
  let v := (1-ρ^2)/ρ^(n+1)
  have hA : 0<A := norm_pos_iff.mpr (one_sub_sq_ne hp hm)
  have hv : ‖v‖=A := by simp [v,A,norm_pow,hρ]
  have he : Real.exp (scale n-Real.log (scale n)+Real.log A) = (n:ℝ)/(scale n)*A := by
    rw [Real.exp_add,Real.exp_sub,Real.exp_log hA,Real.exp_log hl]
    simp [scale,Real.exp_log hn]
  change Complex.exp (((scale n-Real.log (scale n)+Real.log A : ℝ):ℂ) + (v.arg:ℂ)*Complex.I) = _
  rw [Complex.exp_add,← Complex.ofReal_exp,he]
  push_cast
  rw [mul_assoc,← hv,Complex.norm_mul_exp_arg_mul_I]
  ring

private theorem small_error {ρ : ℂ} (s : ℕ → ℂ) (hs : ∀n, ‖s n‖≤1) :
    let c := center ‖1-ρ^2‖ (phase ρ)
    let w := fun n => c n + s n
    Tendsto (fun n : ℕ => (w n/(scale n:ℂ))*((1+w n/(n:ℂ))^n / Complex.exp (c n)) -
      Complex.exp (s n)) atTop (𝓝 0) := by
  dsimp only
  let c := center ‖1-ρ^2‖ (phase ρ)
  let w := fun n => c n+s n
  have hw : Tendsto (fun n => w n/(scale n:ℂ)) atTop (𝓝 1) :=
    center_ratio (fun n => Complex.abs_arg_le_pi _) hs
  let err (n:ℕ) := (n:ℂ)*Complex.log (1+w n/(n:ℂ)) - w n
  have herr : Tendsto err atTop (𝓝 0) := log_error hw
  have hf : Tendsto (fun n => (w n/(scale n:ℂ))*Complex.exp (err n)-1) atTop (𝓝 0) := by
    simpa using (hw.mul (Complex.continuous_exp.continuousAt.tendsto.comp herr)).sub
      (tendsto_const_nhds (x:=(1:ℂ)))
  have hmul := norm_mul_small hf (C:=Real.exp 1)
    (g:=fun n => Complex.exp (s n)) (Eventually.of_forall fun n => by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((s n).re_le_norm.trans (hs n)))
  apply hmul.congr'
  have hz := (tendsto_zero_iff_norm_tendsto_zero.mp (nat_ratio hw)).eventually_lt_const
    (by norm_num : (0:ℝ)<1)
  filter_upwards [hz] with n hn
  have hne : 1+w n/(n:ℂ) ≠ 0 := by
    intro h
    have h' : w n/(n:ℂ) = -1 := by linear_combination h
    rw [h'] at hn
    simp at hn
  change (w n / (scale n:ℂ)*Complex.exp (err n)-1)*Complex.exp (s n) = _
  rw [sub_mul,mul_assoc,← Complex.exp_add]
  have heq : err n + s n = (n:ℂ)*Complex.log (1+w n/(n:ℂ))-c n := by
    dsimp [err,w]; ring
  rw [heq,Complex.exp_sub,Complex.exp_nat_mul,Complex.exp_log hne,one_mul]

theorem exists_branch {ρ : ℂ} (hρ : ‖ρ‖=1) (hp : ρ≠1) (hm : ρ≠ -1) :
    ∃ w : ℕ → ℂ, Tendsto (fun n => w n - center ‖1-ρ^2‖ (phase ρ) n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, let z := ρ*(1+w n/(n:ℂ)); z^n*(z-ρ)=1-ρ*z := by
  let c := center ‖1-ρ^2‖ (phase ρ)
  let H (n:ℕ) (s:ℂ) := ((c n+s)/(scale n:ℂ))*((1+(c n+s)/(n:ℂ))^n / Complex.exp (c n)) -
    1 + (ρ^2/(1-ρ^2))*((c n+s)/(n:ℂ))
  have hd (n:ℕ) : Differentiable ℂ (H n) := by dsimp [H]; fun_prop
  have hu (s:ℕ→ℂ) (hs : ∀n, ‖s n‖≤1) :
      Tendsto (fun n => H n (s n) - (Complex.exp (s n) - 1)) atTop (𝓝 0) := by
    have ha := small_error (ρ:=ρ) s hs
    have hw := center_ratio (A:=‖1-ρ^2‖) (b:=phase ρ) (fun n => Complex.abs_arg_le_pi _) hs
    have hc := (nat_ratio hw).const_mul (ρ^2/(1-ρ^2))
    have h := ha.add hc
    simp only [mul_zero,add_zero] at h
    apply h.congr
    intro n
    dsimp [H,c]
    ring
  obtain ⟨s,hs,hs0⟩ := zeros_tendsto hd hu
  refine ⟨fun n => c n+s n,?_,?_⟩
  · simpa [c] using hs
  · filter_upwards [hs0,scale_top.eventually_gt_atTop 0,eventually_gt_atTop 0] with n he hl hn
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    let w := c n+s n
    let u := 1+w/(n:ℂ)
    change (w/(scale n:ℂ))*(u^n/Complex.exp (c n))-1+(ρ^2/(1-ρ^2))*(w/(n:ℂ))=0 at he
    rw [exp_center hρ hp hm hn' hl] at he
    have hg : ρ ≠ 0 := by intro e; simp [e] at hρ
    have hN : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
    have hL : (scale n:ℂ)≠0 := by exact_mod_cast hl.ne'
    have ha := one_sub_sq_ne hp hm
    have he' : ρ^(n+1) * w*u^n = (n:ℂ)*(1-ρ^2) - ρ^2*w := by
      field_simp [hg,hN,hL,ha] at he
      linear_combination he
    change (ρ*u)^n*(ρ*u-ρ)=1-ρ*(ρ*u)
    rw [mul_pow]
    have eu : ρ*u-ρ = ρ*w/(n:ℂ) := by dsimp [u]; ring
    have ev : 1-ρ*(ρ*u) = ((n:ℂ)*(1-ρ^2)-ρ^2*w)/(n:ℂ) := by dsimp [u]; field_simp [hN]; ring
    rw [eu,ev]
    field_simp [hN]
    rw [pow_succ] at he'
    linear_combination he'

end FelixKMS
end

section
open Matrix
open scoped Matrix
noncomputable section
namespace FelixKMS

theorem mem_spec_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {ev : ℂ} :
    ev ∈ spectrum ℂ A ↔ ∃ v : Fin N → ℂ, v ≠ 0 ∧ A *ᵥ v = ev • v := by
  rw [← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h.exists_hasEigenvector
    exact ⟨v,hv.2,hv.apply_eq_smul⟩
  · rintro ⟨v,hv,he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩

theorem pair_eigen {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} {α β : ℂ}
    (hprod : B*A = α • 1) {v : Fin N → ℂ} (hv : v ≠ 0) (he : A *ᵥ v = β • v)
    (ha : α ≠ 0) : β ≠ 0 ∧ B *ᵥ v = (α/β) • v := by
  have hb : β • (B *ᵥ v) = α • v := by
    rw [← Matrix.mulVec_smul,← he,Matrix.mulVec_mulVec,hprod,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hn : β ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hb
    exact (smul_ne_zero ha hv) hb.symm
  refine ⟨hn,?_⟩
  funext i
  have h := congrFun hb i
  simp only [Pi.smul_apply,smul_eq_mul] at h ⊢
  apply (mul_left_cancel₀ hn)
  rw [h]
  field_simp

theorem companion_root (c : ℂ) : ∃ z : ℂ, z≠0 ∧ z+z⁻¹=c := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (c^2-4) (by norm_num : 0 < 2)
  let z := (c+s)/2
  have he : z^2-c*z+1=0 := by dsimp [z]; linear_combination hs/4
  have hz : z≠0 := by rintro hz; simp [hz] at he
  refine ⟨z,hz,?_⟩
  apply (mul_right_cancel₀ hz)
  rw [add_mul,inv_mul_cancel₀ hz]
  linear_combination he

theorem rho_sq_ne {r : ℂ} (hp : r≠1) (hm : r≠-1) : 1-r^2≠0 := by
  intro hh
  have h : (r-1)*(r+1)=0 := by linear_combination -hh
  rcases mul_eq_zero.mp h with h|h
  · exact hp (sub_eq_zero.mp h)
  · exact hm (eq_neg_of_add_eq_zero_left h)

theorem denom_factor {r z : ℂ} (hz : z≠0) :
    (1-r*z)*(1-r/z) = 1+r^2-r*(z+z⁻¹) := by field_simp; ring

end FelixKMS
end
end

section
noncomputable section
namespace FelixKMS

def boundaryRow (N : ℕ) (r : ℂ) (i : ℕ) (f : ℕ → ℂ) : ℂ :=
  if i = 0 then f 0-r*f 1 else if i+1=N then f i-r*f (i-1)
  else (1+r^2)*f i-r*(f (i-1)+f (i+1))

def ghost (N : ℕ) (r : ℂ) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j = 0 then r*f 0 else if j=N+1 then r*f (N-1) else f (j-1)

theorem ghost_inside {N i : ℕ} (hi : i<N) (r : ℂ) (f : ℕ → ℂ) :
    ghost N r f (i+1) = f i := by
  simp [ghost,hi.ne]

theorem ghost_zero {N : ℕ} (hn : 0<N) (r : ℂ) (f : ℕ → ℂ) :
    ghost N r f 0 = r*ghost N r f 1 := by
  rw [show 1=0+1 by rfl,ghost_inside hn]
  simp [ghost]

theorem ghost_end {N : ℕ} (hn : 0<N) (r : ℂ) (f : ℕ → ℂ) :
    ghost N r f (N+1) = r*ghost N r f N := by
  simp [ghost,hn.ne']

theorem ghost_rec {N : ℕ} (hN : 2≤N) {r c : ℂ} (hr : r≠0) (f : ℕ → ℂ)
    (hf : ∀ i, i<N → boundaryRow N r i f=(1+r^2-r*c)*f i) (j : ℕ) (hj : j<N) :
    ghost N r f (j+2)=c*ghost N r f (j+1)-ghost N r f j := by
  have he := hf j hj
  rw [ghost_inside hj]
  by_cases hz : j=0
  · subst j
    rw [show 2=1+1 by rfl,ghost_inside (by omega : 1<N)]
    simp [ghost,boundaryRow] at he ⊢
    apply mul_left_cancel₀ hr
    linear_combination -he
  · have hp : ghost N r f j=f (j-1) := by simp [ghost,hz,show j≠N+1 by omega]
    rw [hp]
    by_cases hl : j+1=N
    · rw [show j+2=N+1 by omega]
      have hg : ghost N r f (N+1) = r*f j := by simp [ghost,show N-1=j by omega]
      rw [hg]
      simp only [boundaryRow,hz,hl,if_false,if_true] at he
      apply mul_left_cancel₀ hr
      linear_combination -he
    · rw [show j+2=(j+1)+1 by omega,ghost_inside (by omega : j+1<N)]
      simp only [boundaryRow,hz,hl,if_false] at he
      apply mul_left_cancel₀ hr
      linear_combination -he

theorem first_nonzero {N : ℕ} {r c : ℂ} {w : ℕ → ℂ} (h0 : w 0=r*w 1)
    (hrec : ∀ j, j<N → w (j+2)=c*w (j+1)-w j) (hnz : ∃ i<N, w (i+1)≠0) :
    w 1≠0 := by
  intro hz
  have both (i : ℕ) (hi : i≤N) : w i=0 ∧ w (i+1)=0 := by
    induction i with
    | zero => simp [h0,hz]
    | succ i ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      exact ⟨h2,by simpa [h1,h2] using hrec i (by omega)⟩
  obtain ⟨i,hi,hh⟩ := hnz
  exact hh (both i hi.le).2

theorem rows_of_ghost {N : ℕ} (hN : 2≤N) {r c : ℂ} {w : ℕ → ℂ}
    (h0 : w 0=r*w 1) (hE : w (N+1)=r*w N)
    (hrec : ∀ j, j<N → w (j+2)=c*w (j+1)-w j)
    (f : ℕ → ℂ) (hf : ∀ i, i<N → f i=w (i+1)) (j : ℕ) (hj : j<N) :
    boundaryRow N r j f=(1+r^2-r*c)*f j := by
  have he := hrec j hj
  by_cases hz : j=0
  · subst j
    simp only [boundaryRow,if_true,hf 0 (by omega),hf 1 (by omega)] at *
    rw [h0] at he
    linear_combination -r*he
  · have hp := hf (j-1) (by omega)
    rw [show j-1+1=j by omega] at hp
    by_cases hl : j+1=N
    · simp only [boundaryRow,hz,hl,if_false,if_true,hp,hf j hj]
      rw [show j+2=N+1 by omega,hE,← hl] at he
      rw [← hl]
      linear_combination -r*he
    · simp only [boundaryRow,hz,hl,if_false,hp,hf j hj,hf (j+1) (by omega)]
      linear_combination -r*he
end FelixKMS
end
end

section
namespace FelixKMS
open OMA.S_mo_334626
open scoped Matrix
noncomputable section

def atNat {N : ℕ} (x : Fin N → ℂ) (i : ℕ) : ℂ :=
  if hi : i < N then x ⟨i,hi⟩ else 0

@[simp] theorem atNat_fin {N : ℕ} (x : Fin N → ℂ) (i : Fin N) : atNat x i.val = x i := by
  simp [atNat,i.isLt]

theorem atNat_lt {N i : ℕ} (x : Fin N → ℂ) (hi : i<N) : atNat x i = x ⟨i,hi⟩ := by
  simp [atNat,hi]

def row (N : ℕ) (ρ : ℂ) (i : ℕ) (f : ℕ → ℂ) : ℂ :=
  if i=0 then f 0-ρ*f 1 else if i+1=N then f i-ρ*f (i-1)
  else (1+ρ^2)*f i-ρ*(f (i-1)+f (i+1))

private def delta {N : ℕ} (j : Fin N) (i : ℕ) : ℂ := if i=j.val then 1 else 0

def tri (N : ℕ) (ρ : ℂ) : Matrix (Fin N) (Fin N) ℂ := fun i j => row N ρ i.val (delta j)

private theorem sum_delta {N : ℕ} (x : Fin N → ℂ) (i : ℕ) :
    (∑ j, delta j i*x j) = atNat x i := by
  by_cases hi : i<N
  · let u : Fin N := ⟨i,hi⟩
    have eqj (j : Fin N) : i=j.val ↔ u=j := by change u.val=j.val ↔ u=j; exact Fin.ext_iff.symm
    simp [delta,eqj,ite_mul,atNat,hi,u]
  · simp [delta,show ∀ j : Fin N, i≠j.val by intro j; omega,atNat,hi]

theorem tri_mulVec (N : ℕ) (ρ : ℂ) (x : Fin N → ℂ) (i : Fin N) :
    ((tri N ρ) *ᵥ x) i = row N ρ i.val (atNat x) := by
  unfold Matrix.mulVec dotProduct tri row
  split_ifs <;> simp [sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_delta,mul_add] <;> simp_all

private theorem tri_symm (N : ℕ) (ρ : ℂ) : (tri N ρ).IsSymm := by
  ext i j
  by_cases he : i=j
  · subst j; rfl
  · have hij : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp only [Matrix.transpose_apply,tri,row,delta]
    split_ifs <;> first | omega | ring

private theorem col_row {N : ℕ} (hN : 2≤N) (ρ : ℂ) (i j : Fin N) :
    row N ρ i.val (atNat (fun a => kms N ρ a j)) =
      if i=j then 1-ρ^2 else 0 := by
  have col (p : ℕ) (hp : p<N) : atNat (fun a => kms N ρ a j) p = ρ^Nat.dist p j.val := by
    rw [atNat_lt _ hp]
    rfl
  by_cases hi : i.val=0
  · rw [row,if_pos hi,col 0 (by omega),col 1 (by omega)]
    by_cases hij : i=j
    · subst j; simp [hi,Nat.dist]; ring
    · have hj : 0<j.val := by have : i.val≠j.val := fun h => hij (Fin.ext h); omega
      rw [if_neg hij,show Nat.dist 0 j.val = Nat.dist 1 j.val+1 by simp [Nat.dist]; omega,
        pow_succ]
      ring
  · rw [row,if_neg hi]
    by_cases hlast : i.val+1=N
    · rw [if_pos hlast,col _ i.isLt,col _ (by omega)]
      by_cases hij : i=j
      · subst j
        rw [if_pos rfl, Nat.dist_self,show Nat.dist (i.val-1) i.val=1 by simp [Nat.dist]; omega]
        ring
      · have hj : j.val < i.val := by have : i.val≠j.val := fun h => hij (Fin.ext h); omega
        rw [if_neg hij,show Nat.dist i.val j.val=Nat.dist (i.val-1) j.val+1 by simp [Nat.dist]; omega,
          pow_succ]
        ring
    · rw [if_neg hlast,col _ i.isLt,col _ (by omega),col _ (by omega)]
      by_cases hij : i=j
      · subst j
        rw [if_pos rfl,Nat.dist_self,show Nat.dist (i.val-1) i.val=1 by simp [Nat.dist]; omega,
          show Nat.dist (i.val+1) i.val=1 by simp [Nat.dist]]
        ring
      · rw [if_neg hij]
        have hne : i.val≠j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with h|h
        · rw [show Nat.dist (i.val-1) j.val=Nat.dist i.val j.val+1 by simp [Nat.dist]; omega,
            show Nat.dist i.val j.val=Nat.dist (i.val+1) j.val+1 by simp [Nat.dist]; omega,
            pow_succ, pow_succ]
          ring
        · rw [show Nat.dist (i.val+1) j.val=Nat.dist i.val j.val+1 by simp [Nat.dist]; omega,
            show Nat.dist i.val j.val=Nat.dist (i.val-1) j.val+1 by simp [Nat.dist]; omega,
            pow_succ, pow_succ]
          ring

theorem tri_mul_kms {N : ℕ} (hN : 2≤N) (ρ : ℂ) :
    tri N ρ * kms N ρ = (1-ρ^2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  change ((tri N ρ) *ᵥ (fun a => kms N ρ a j)) i = _
  rw [tri_mulVec,col_row hN]
  by_cases hij : i=j <;> simp [hij]

theorem kms_mul_tri {N : ℕ} (hN : 2≤N) (ρ : ℂ) :
    kms N ρ * tri N ρ = (1-ρ^2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hk : (kms N ρ).IsSymm := by ext i j; simp [kms,Nat.dist_comm]
  simpa only [Matrix.transpose_mul, hk.eq, (tri_symm N ρ).eq,Matrix.transpose_smul,
    Matrix.transpose_one] using congrArg Matrix.transpose (tri_mul_kms hN ρ)

end
end FelixKMS
end

section
namespace FelixKMS

/-- Multiply each of the first-difference solutions along the finite interval. -/
theorem wave_differences {N : ℕ} {z : ℂ} (hz : z≠0) (w : ℕ → ℂ)
    (h : ∀ j, j<N → w (j+2)=(z+z⁻¹)*w (j+1)-w j) :
    (w (N+1)-z⁻¹*w N = z^N*(w 1-z⁻¹*w 0)) ∧
    (w (N+1)-z*w N = (z⁻¹)^N*(w 1-z*w 0)) := by
  have gen (j : ℕ) (hj : j≤N) :
      w (j+1)-z⁻¹*w j = z^j*(w 1-z⁻¹*w 0) ∧
      w (j+1)-z*w j = (z⁻¹)^j*(w 1-z*w 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨he,hf⟩ := ih (by omega)
      have hr := h j (by omega)
      constructor
      · calc
          _ = z*(w (j+1)-z⁻¹*w j) := by rw [show j+1+1=j+2 by omega,hr]; field_simp; ring
          _ = _ := by rw [he,pow_succ]; ring
      · calc
          _ = z⁻¹*(w (j+1)-z*w j) := by rw [show j+1+1=j+2 by omega,hr]; field_simp; ring
          _ = _ := by rw [hf,pow_succ]; ring
  exact gen N le_rfl

theorem secular_of_wave {N : ℕ} {ρ z : ℂ} (hz : z≠0) (w : ℕ → ℂ)
    (h : ∀ j, j<N → w (j+2)=(z+z⁻¹)*w (j+1)-w j)
    (h0 : w 0=ρ*w 1) (hN : w (N+1)=ρ*w N) (h1 : w 1≠0) :
    z^N*(z-ρ)=1-ρ*z ∨ z^N*(z-ρ)=-(1-ρ*z) := by
  obtain ⟨ha,hb⟩ := wave_differences hz w h
  rw [hN,h0] at ha hb
  let a := z^N*(z-ρ)
  let b := 1-ρ*z
  have rel₁ : a*w 1 = -b*w N := by
    dsimp [a,b]
    field_simp at ha
    linear_combination -ha
  have rel₂ : a*w N = -b*w 1 := by
    dsimp [a,b]
    rw [inv_pow] at hb
    field_simp at hb
    linear_combination -hb
  have hc : (a-b)*(a+b)*w 1 = 0 := by
    linear_combination a*rel₁ - b*rel₂
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right h1))
  exact hh.imp sub_eq_zero.mp (fun e => eq_neg_of_add_eq_zero_left e)

/-- A finite antisymmetric solution of the second-order recurrence. -/
noncomputable def antiWave (N : ℕ) (z : ℂ) (j : ℕ) : ℂ := z^j-z^(N+1)*(z⁻¹)^j

theorem antiWave_recurrence (N : ℕ) {z : ℂ} (hz : z≠0) (j : ℕ) :
    antiWave N z (j+2)=(z+z⁻¹)*antiWave N z (j+1)-antiWave N z j := by
  simp only [antiWave,pow_add,pow_one,pow_two]
  field_simp
  ring

theorem antiWave_ends {N : ℕ} {ρ z : ℂ} (hz : z≠0) (he : z^N*(z-ρ)=1-ρ*z) :
    antiWave N z 0=ρ*antiWave N z 1 ∧ antiWave N z (N+1)=ρ*antiWave N z N := by
  have hA : antiWave N z 1 = z-z^N := by simp [antiWave,pow_succ,hz]
  have hB : antiWave N z N = z^N-z := by
    simp only [antiWave,pow_succ,inv_pow]; field_simp
  have hC : antiWave N z (N+1)=z^(N+1)-1 := by simp [antiWave,inv_pow,hz]
  rw [hA,hB,hC]
  simp only [antiWave,pow_zero,pow_succ,mul_one]
  constructor
  · linear_combination -he
  · linear_combination he

theorem antiWave_nonzero {N : ℕ} {ρ z : ℂ} (hz : z≠0) (hp : z≠1) (hm : z≠-1)
    (he : z^N*(z-ρ)=1-ρ*z) : antiWave N z 1 ≠ 0 := by
  intro ha
  have h0 := (antiWave_ends hz he).1
  rw [ha,mul_zero] at h0
  have hn : z=z^N := by
    apply sub_eq_zero.mp
    simpa [antiWave,pow_succ,hz] using ha
  have hs : (z-1)*(z+1)=0 := by
    simp only [antiWave,pow_zero,pow_succ,mul_one,← hn] at h0
    linear_combination -h0
  exact (mul_eq_zero.mp hs).elim (fun h => hp (sub_eq_zero.mp h))
    (fun h => hm (eq_neg_of_add_eq_zero_left h))

theorem wave_of_secular {N : ℕ} {ρ z : ℂ} (hz : z≠0) (hp : z≠1) (hm : z≠-1)
    (he : z^N*(z-ρ)=1-ρ*z) :
    ∃ w : ℕ → ℂ, (∀ j, j<N → w (j+2)=(z+z⁻¹)*w (j+1)-w j) ∧
      w 0=ρ*w 1 ∧ w (N+1)=ρ*w N ∧ w 1≠0 := by
  obtain ⟨h0,hN⟩ := antiWave_ends hz he
  exact ⟨antiWave N z,fun j _ => antiWave_recurrence N hz j,h0,hN,antiWave_nonzero hz hp hm he⟩

end FelixKMS
end

section
open OMA.S_mo_334626 Matrix
open scoped Matrix
noncomputable section
namespace FelixKMS

theorem spectral_param {N : ℕ} (hN : 2≤N) {ρ ev : ℂ} (hρ : ‖ρ‖=1)
    (h1 : ρ≠1) (hm : ρ≠-1) (he : ev ∈ spectrum ℂ (kms N ρ)) :
    ∃ z : ℂ, z≠0 ∧
      (z=1 ∨ z=-1 ∨ z^N*(z-ρ)=1-ρ*z ∨ z^N*(z-ρ)=-(1-ρ*z)) ∧
      ev=(1-ρ^2)/((1-ρ*z)*(1-ρ/z)) := by
  have hr : ρ≠0 := by intro h; simp [h] at hρ
  have ha := rho_sq_ne h1 hm
  obtain ⟨v,hv,hw⟩ := mem_spec_iff.mp he
  obtain ⟨he0,ht⟩ := pair_eigen (tri_mul_kms hN ρ) hv hw ha
  let μ := (1-ρ^2)/ev
  let c := (1+ρ^2-μ)/ρ
  have hμ : 1+ρ^2-ρ*c=μ := by dsimp [c]; field_simp; ring
  obtain ⟨z,hz,hzc⟩ := companion_root c
  have hrow (i : ℕ) (hi : i<N) : boundaryRow N ρ i (atNat v)=(1+ρ^2-ρ*c)*atNat v i := by
    have hu := congrFun ht (⟨i,hi⟩ : Fin N)
    rw [tri_mulVec] at hu
    rw [hμ,atNat_lt v hi]
    exact hu
  let w := ghost N ρ (atNat v)
  have hs : w 0 = ρ*w 1 := ghost_zero (by omega) _ _
  have hlast : w (N+1)=ρ*w N := ghost_end (by omega) _ _
  have hsteps (j) (hj : j<N) : w (j+2)=(z+z⁻¹)*w (j+1)-w j := by
    rw [hzc]
    exact ghost_rec hN hr _ hrow j hj
  have hnon : ∃ i<N, w (i+1)≠0 := by
    by_contra! hz'
    apply hv; funext i
    simpa [w,ghost_inside i.isLt] using hz' i.val i.isLt
  have hf := first_nonzero hs hsteps hnon
  refine ⟨z,hz,Or.inr (Or.inr (secular_of_wave hz w hsteps hs hlast hf)),?_⟩
  rw [denom_factor hz,hzc,hμ]
  dsimp [μ]
  field_simp

theorem spectral_of_root {N : ℕ} (hN : 2≤N) {ρ z : ℂ}
    (h1 : ρ≠1) (hm : ρ≠-1) (hz : z≠0) (hp : z≠1) (hn : z≠-1)
    (he : z^N*(z-ρ)=1-ρ*z) :
    (1-ρ^2)/((1-ρ*z)*(1-ρ/z)) ∈ spectrum ℂ (kms N ρ) := by
  obtain ⟨w,hrec,h0,hEnd,hw⟩ := wave_of_secular hz hp hn he
  let v : Fin N → ℂ := fun i => w (i.val+1)
  have hv : v≠0 := by
    intro h
    exact hw (congrFun h ⟨0,by omega⟩)
  have hf (i : ℕ) (hi : i<N) : atNat v i=w (i+1) := atNat_lt v hi
  let μ := 1+ρ^2-ρ*(z+z⁻¹)
  have hTri : (tri N ρ) *ᵥ v = μ • v := by
    funext i
    rw [tri_mulVec]
    exact (rows_of_ghost hN h0 hEnd hrec (atNat v) hf i.val i.isLt).trans
      (by simp [μ])
  have h := pair_eigen (kms_mul_tri hN ρ) hv hTri (rho_sq_ne h1 hm)
  rw [denom_factor hz]
  exact mem_spec_iff.mpr ⟨v,hv,h.2⟩
end FelixKMS
end
end

section
namespace FelixKMS
open Filter OMA.S_mo_334626
open scoped Topology

/-- Comparison of a realized eigenvalue with all the competing spectral points. -/
theorem spectral_squeeze {ρ : ℂ} (hp : ρ≠1) (hm : ρ≠-1) {z : ℕ → ℂ}
    (hgood : ∀ᶠ n : ℕ in atTop, z n≠0 ∧ z n≠1 ∧ z n≠-1 ∧ (1-ρ*z n)*(1-ρ/z n)≠0)
    (hroot : ∀ᶠ n : ℕ in atTop, z n^n*(z n-ρ)=1-ρ*z n)
    (hval : Tendsto (fun n : ℕ => (n:ℝ)/‖(1-ρ^2)/((1-ρ*z n)*(1-ρ/z n))‖-scale n+Real.log (scale n)) atTop (𝓝 (Real.log ‖1-ρ^2‖)))
    (hlower : (∀ᶠ n : ℕ in atTop, 0<radius n ρ) → (∀ᶠ n : ℕ in atTop, (n:ℝ)/radius n ρ≤2*scale n) →
      ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, Real.log ‖1-ρ^2‖-ε≤(n:ℝ)/radius n ρ-scale n+Real.log (scale n)) :
    Tendsto (fun n : ℕ => (n:ℝ)/radius n ρ-scale n+Real.log (scale n)) atTop (𝓝 (Real.log ‖1-ρ^2‖)) := by
  let ev := fun n => (1-ρ^2)/((1-ρ*z n)*(1-ρ/z n))
  let c := Real.log ‖1-ρ^2‖
  change Tendsto (fun n : ℕ => (n:ℝ)/‖ev n‖-scale n+Real.log (scale n)) atTop (𝓝 c) at hval
  have hdom : ∀ᶠ n : ℕ in atTop, 0<‖ev n‖ ∧ ‖ev n‖≤radius n ρ := by
    filter_upwards [hgood,hroot,eventually_ge_atTop 2] with n hg hr hn
    have hmem := spectral_of_root hn hp hm hg.1 hg.2.1 hg.2.2.1 hr
    exact ⟨norm_pos_iff.mpr (div_ne_zero (one_sub_sq_ne hp hm) hg.2.2.2),
      le_csSup ((kms n ρ).finite_spectrum.image _).bddAbove ⟨ev n,hmem,rfl⟩⟩
  have hpos := hdom.mono fun n h => lt_of_lt_of_le h.1 h.2
  have hquot := hdom.mono fun n h => div_le_div_of_nonneg_left (Nat.cast_nonneg n : 0≤(n:ℝ)) h.1 h.2
  have hcomp : ∀ᶠ n : ℕ in atTop, (n:ℝ)/radius n ρ≤2*scale n := by
    filter_upwards [hquot,hval.eventually_lt_const (lt_add_one c),scale_top.eventually_ge_atTop (c+1),
      scale_top.eventually_ge_atTop 1] with n hq hv hc hs
    have hlog := Real.log_nonneg hs
    linarith
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have h := hlower hpos hcomp ((c-a)/2) (by change a<c at ha; linarith)
    filter_upwards [h] with n hn
    change c-_≤_ at hn
    change a<c at ha
    linarith
  · intro b hb
    filter_upwards [hquot,hval.eventually_lt_const hb] with n hq hv
    linarith

end FelixKMS
end

section
namespace FelixKMS
open Filter
open scoped Topology

private theorem abs_norm_gap {f g : ℕ → ℂ}
    (h : Tendsto (fun n => f n-g n) atTop (𝓝 0)) :
    Tendsto (fun n => ‖f n‖-‖g n‖) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun n => abs_norm_sub_norm_le (f n) (g n))
  exact tendsto_zero_iff_norm_tendsto_zero.mp h

private theorem near_center {A : ℝ} {b : ℕ → ℝ} (hb : ∀ n, |b n|≤Real.pi)
    {w : ℕ → ℂ} (hw : Tendsto (fun n => w n-center A b n) atTop (𝓝 0)) :
    Tendsto (fun n => w n/(scale n:ℂ)) atTop (𝓝 1) ∧
    Tendsto (fun n => ‖w n‖-scale n+Real.log (scale n)) atTop (𝓝 (Real.log A)) := by
  let X := fun n => scale n - Real.log (scale n) + Real.log A
  have hxratio : Tendsto (fun n => X n/scale n) atTop (𝓝 1) := by
    have hlog : Tendsto (fun n => Real.log (scale n)/scale n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp scale_top
    have hinv := (tendsto_inv_atTop_zero.comp scale_top).const_mul (Real.log A)
    have hh := (tendsto_const_nhds (f:=(atTop : Filter ℕ)) (x:=(1:ℝ))).sub hlog |>.add hinv
    simp only [mul_zero,sub_zero,add_zero] at hh
    apply hh.congr' _
    filter_upwards [scale_top.eventually_gt_atTop 0] with n hn
    dsimp [X]; field_simp
  have hX : Tendsto X atTop atTop := by
    apply tendsto_atTop_mono' _ _ (scale_top.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
    filter_upwards [hxratio.eventually_const_lt (by norm_num : (1/2:ℝ)<1),
      scale_top.eventually_gt_atTop 0] with n h hn
    exact ((lt_div_iff₀ hn).mp h).le
  have hi : Tendsto (fun n => ((scale n:ℂ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp scale_top)
  have hcent : Tendsto (fun n => center A b n/(scale n:ℂ)) atTop (𝓝 1) := by
    simpa using center_ratio (A:=A) hb (s:=fun _ => 0) (fun _ => by simp)
  have hgap : Tendsto (fun n => ‖center A b n‖-X n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa using (tendsto_inv_atTop_zero.comp hX).const_mul (Real.pi^2))
    · exact Eventually.of_forall fun n => sub_nonneg.mpr (by simpa [center,X] using Complex.re_le_norm (center A b n))
    · filter_upwards [hX.eventually_gt_atTop 0] with n hn
      change ‖center A b n‖-X n ≤ Real.pi^2*(X n)⁻¹
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ hn).2
      have hnorm : ‖center A b n‖^2 = (X n)^2+(b n)^2 := by
        rw [Complex.sq_norm,Complex.normSq_apply]; simp [center,X]; ring
      have ha : X n ≤ ‖center A b n‖ := by simpa [center,X] using Complex.re_le_norm (center A b n)
      have hb2 := sq_le_sq' (abs_le.mp (hb n)).1 (abs_le.mp (hb n)).2
      nlinarith [sq_nonneg (‖center A b n‖-X n)]
  constructor
  · have h := (hw.mul hi).add hcent
    simp only [zero_mul,zero_add] at h
    exact h.congr fun n => by ring
  · have h := ((abs_norm_gap hw).add hgap).add_const (Real.log A)
    simp only [zero_add] at h
    exact h.congr fun n => by dsimp [X]; ring

/-- The eigenvalue quotient at the branch has inverse modulus with an additive
o(1) error after its two logarithmic terms. -/
theorem branch_value {ρ : ℂ} (hρ : ‖ρ‖=1) (hp : ρ≠1) (hm : ρ≠-1)
    {b : ℕ → ℝ} (hb : ∀ n, |b n|≤Real.pi) {w : ℕ → ℂ}
    (hw : Tendsto (fun n => w n-center ‖1-ρ^2‖ b n) atTop (𝓝 0)) :
    let z := fun n => ρ*(1+w n/(n:ℂ))
    let ev := fun n => (1-ρ^2)/((1-ρ*z n)*(1-ρ/z n))
    (∀ᶠ n in atTop, z n≠0 ∧ z n≠1 ∧ z n≠-1 ∧ (1-ρ*z n)*(1-ρ/z n)≠0) ∧
    Tendsto (fun n : ℕ => (n:ℝ)/‖ev n‖-scale n+Real.log (scale n)) atTop (𝓝 (Real.log ‖1-ρ^2‖)) := by
  let T := fun n => w n/(n:ℂ)
  let z := fun n => ρ*(1+T n)
  let ev := fun n => (1-ρ^2)/((1-ρ*z n)*(1-ρ/z n))
  have hr : ρ≠0 := by intro h; simp [h] at hρ
  have ha := rho_sq_ne hp hm
  obtain ⟨hw1,hwn⟩ := near_center hb hw
  have hT : Tendsto T atTop (𝓝 0) := nat_ratio hw1
  have hz : Tendsto z atTop (𝓝 ρ) := by simpa [z] using (hT.const_add 1).const_mul ρ
  have hleft : Tendsto (fun n => 1-ρ*z n) atTop (𝓝 (1-ρ^2)) := by
    simpa [pow_two] using tendsto_const_nhds.sub (hz.const_mul ρ)
  have hn0 : ∀ᶠ n : ℕ in atTop, (n:ℂ)≠0 := (eventually_gt_atTop 0).mono fun n hn => by exact_mod_cast hn.ne'
  have hw0 : ∀ᶠ n in atTop, w n≠0 := by
    filter_upwards [hw1.eventually_ne (by norm_num : (1:ℂ)≠0)] with n hn hw'
    simp [hw'] at hn
  have good : ∀ᶠ n in atTop, z n≠0 ∧ z n≠1 ∧ z n≠-1 ∧ (1-ρ*z n)*(1-ρ/z n)≠0 := by
    filter_upwards [hz.eventually_ne hr,hz.eventually_ne hp,hz.eventually_ne hm,
      hleft.eventually_ne ha,hn0,hw0] with n hz0 hz1 hzm hL hn hwp
    refine ⟨hz0,hz1,hzm,mul_ne_zero hL ?_⟩
    intro he
    have hzr : (1:ℂ)*z n=ρ := (eq_div_iff hz0).mp (sub_eq_zero.mp he)
    change 1*(ρ*(1+w n/(n:ℂ)))=ρ at hzr
    field_simp at hzr
    exact hwp (by linear_combination hzr)
  have hsq : Tendsto (fun n => (w n)^2/(n:ℂ)) atTop (𝓝 0) := by
    have hsc : Tendsto (fun n => (scale n:ℂ)^2/(n:ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp scale_sq_small
    have h := (hw1.pow 2).mul hsc
    simp only [one_pow,mul_zero] at h
    apply h.congr' _
    filter_upwards [scale_top.eventually_gt_atTop 0] with n hn
    field_simp [show (scale n:ℂ)≠0 by exact_mod_cast hn.ne']
  have hdiff : Tendsto (fun n : ℕ => (n:ℂ)/ev n-w n) atTop (𝓝 0) := by
    have hden : Tendsto (fun n => (1-ρ^2)*(1+T n)) atTop (𝓝 (1-ρ^2)) := by
      simpa using (hT.const_add 1).const_mul (1-ρ^2)
    have h := hsq.neg.div hden ha
    simp only [neg_zero,zero_div] at h
    apply h.congr' _
    filter_upwards [good,hn0] with n hg hn
    have ht : 1+T n≠0 := by intro h; exact hg.1 (by simp [z,h])
    have h1t : 1+w n/(n:ℂ)≠0 := ht
    have hsum : (n:ℂ)+w n≠0 := by intro he; apply h1t; field_simp; simpa using he
    have hsum' : w n+(n:ℂ)≠0 := add_comm (w n) (n:ℂ) ▸ hsum
    have hρz : ρ*(1+w n/(n:ℂ))≠0 := hg.1
    change -((w n)^2/(n:ℂ))/((1-ρ^2)*(1+w n/(n:ℂ))) =
      (n:ℂ)/((1-ρ^2)/((1-ρ*(ρ*(1+w n/(n:ℂ))))*(1-ρ/(ρ*(1+w n/(n:ℂ))))))-w n
    field_simp
    ring
  refine ⟨good,?_⟩
  have hh := (abs_norm_gap hdiff).add hwn
  simp only [zero_add] at hh
  apply hh.congr fun n => ?_
  rw [norm_div,Complex.norm_natCast]
  ring

end FelixKMS
end

section
namespace FelixKMS
open OMA.S_mo_334626
open scoped Matrix
noncomputable section

theorem radius_realized {n : ℕ} (hn : 2≤n) (ρ : ℂ) :
    ∃ v ∈ spectrum ℂ (kms n ρ), ‖v‖ = radius n ρ := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hf := (kms n ρ).finite_spectrum
  have hi := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (kms n ρ)
  obtain ⟨v,hv,hm⟩ := hf.exists_maximalFor (norm : ℂ → ℝ) _ hi
  refine ⟨v,hv,le_antisymm ?_ ?_⟩
  · exact le_csSup (hf.image _).bddAbove ⟨v,hv,rfl⟩
  · apply csSup_le (hi.image _)
    rintro _ ⟨w,hw,rfl⟩
    exact le_of_not_gt (fun hn => hn.not_ge (hm hw hn.le))

private lemma inv_gap (z r : ℂ) (hz : z≠0) : z⁻¹-r=(1-r*z)/z := by field_simp
private lemma div_gap (z r : ℂ) (hz : z≠0) : 1-r/z=(z-r)/z := by field_simp

private lemma oriented {N : ℕ} (hN : 2≤N) {ρ v : ℂ} (hρ : ‖ρ‖=1)
    (h1 : ρ≠1) (hm : ρ≠-1) (hv : v∈spectrum ℂ (kms N ρ)) :
    ∃ z : ℂ, 1≤‖z‖ ∧ ‖1-ρ*z‖=‖z‖^N*‖z-ρ‖ ∧
      v=(1-ρ^2)/((1-ρ*z)*(1-ρ/z)) := by
  obtain ⟨z,hz,he,hv'⟩ := spectral_param hN hρ h1 hm hv
  have hb : ‖1-ρ*z‖=‖z‖^N*‖z-ρ‖ := by
    rcases he with rfl|rfl|he|he
    · simp
    · simp only [mul_neg_one,sub_neg_eq_add,norm_neg,norm_one,one_pow,one_mul]
      rw [show -1-ρ= -(1+ρ) by ring,norm_neg]
    · simpa [norm_mul] using (congrArg norm he).symm
    · simpa only [norm_neg,norm_mul,norm_pow] using (congrArg norm he).symm
  by_cases h : 1≤‖z‖
  · exact ⟨z,h,hb,hv'⟩
  · refine ⟨z⁻¹,?_,?_,?_⟩
    · rw [norm_inv,one_le_inv₀ (norm_pos_iff.mpr hz)]
      exact (lt_of_not_ge h).le
    · rw [inv_gap _ _ hz,← div_eq_mul_inv,div_gap _ _ hz,norm_inv,norm_div,norm_div,hb]
      have hzn := norm_ne_zero_iff.mpr hz
      rw [inv_pow]
      field_simp
    · rw [hv',div_inv_eq_mul,← div_eq_mul_inv ρ z,mul_comm (1-ρ/z)]

/-- Real parameters of every spectral point after orientation by |z|≥1.
Here p=|z|, d=|z-ρ|, b=|1-ρz|. -/
theorem norm_parameters {N : ℕ} (hN : 2≤N) {ρ v : ℂ} (hρ : ‖ρ‖=1)
    (h1 : ρ≠1) (hm : ρ≠-1) (hv : v∈spectrum ℂ (kms N ρ)) :
    ∃ (p d b : ℝ), 1≤p ∧ 0≤d ∧ 0≤b ∧ p≤1+d ∧
      |b-‖1-ρ^2‖|≤d ∧ b=p^N*d ∧ ‖v‖*b*d=‖1-ρ^2‖*p := by
  obtain ⟨z,hp,hb,he⟩ := oriented hN hρ h1 hm hv
  have hzp : 0<‖z‖ := zero_lt_one.trans_le hp
  have hz : z≠0 := norm_pos_iff.mp hzp
  let A := ‖1-ρ^2‖
  have ha : 0<A := norm_pos_iff.mpr (rho_sq_ne h1 hm)
  have hab : |‖1-ρ*z‖-A|≤‖z-ρ‖ := by
    have heq : (1-ρ*z)-(1-ρ^2)=ρ*(ρ-z) := by ring
    have h := abs_norm_sub_norm_le (1-ρ*z) (1-ρ^2)
    rw [heq,norm_mul,hρ,one_mul,norm_sub_rev ρ z] at h
    exact h
  have hd : 0<‖z-ρ‖ := by
    by_contra! hn
    have hd₀ := le_antisymm hn (norm_nonneg _)
    rw [hd₀,mul_zero] at hb
    rw [hb,hd₀,zero_sub,abs_neg,abs_of_pos ha] at hab
    linarith
  have hb₀ : 0<‖1-ρ*z‖ := hb ▸ mul_pos (pow_pos hzp _) hd
  refine ⟨‖z‖,‖z-ρ‖,‖1-ρ*z‖,hp,hd.le,hb₀.le,?_,hab,hb,?_⟩
  · have ht := norm_add_le (z-ρ) ρ
    rw [sub_add_cancel,hρ] at ht
    linarith
  · rw [he,norm_div,norm_mul,div_gap _ _ hz,norm_div]
    field_simp [hd.ne',hb₀.ne',hzp.ne']

end
end FelixKMS
end

section
namespace FelixKMS
open Real
noncomputable section

/-- Finite form of the global estimate; it is uniform over all spectral points
whose moduli already satisfy the coarse lower bound. -/
theorem scalar_bound {n : ℕ} {R A p d b : ℝ} (hn : 0<(n:ℝ)) (hR : 0<R) (hA : 0<A)
    (hp : 1≤p) (hd : 0≤d) (hpd : p≤1+d) (hab : |b-A|≤d)
    (hb : b=p^n*d) (hprod : R*b*d=A*p)
    (hs : 0<log n) (hcoarse : (n:ℝ)/R ≤ 2*log n) (hsn : 8*log n≤n)
    (hgap : 8*log n/(n:ℝ)<A) (hsize : A≤log n) :
    log (A-8*log n/n) - (64*((1+A)/A)) * ((log n)^2/n) ≤
      (n:ℝ)/R-log n+log (log n) := by
  let s := log (n:ℝ)
  let y := (n:ℝ)*d
  have hp₀ : 0<p := zero_lt_one.trans_le hp
  have hd₀ : 0<d := by
    by_contra! hh
    rw [le_antisymm hh hd,mul_zero] at hprod
    exact (mul_pos hA hp₀).ne' hprod.symm
  have hb₀ : 0<b := hb ▸ mul_pos (pow_pos hp₀ _) hd₀
  have hdb : d≤b := by
    rw [hb]; simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hp) hd
  have hdif := abs_le.mp hab
  have hrd : R*d≤2*p := by
    apply le_of_mul_le_mul_right (a:=b) _ hb₀
    calc
      _ = A*p := by linarith only [hprod]
      _ ≤ (2*b)*p := mul_le_mul_of_nonneg_right (by linarith) hp₀.le
      _ = _ := by ring
  have hc : (n:ℝ) ≤ 2*s*R := (div_le_iff₀ hR).mp hcoarse
  have hyB : y≤8*s := by
    have hstep := mul_le_mul_of_nonneg_right hc hd
    have hstep' := mul_le_mul_of_nonneg_left hrd (show 0≤2*s by dsimp [s]; positivity)
    change 8*s≤(n:ℝ) at hsn
    have hnd := mul_le_mul_of_nonneg_right hsn hd
    dsimp [y]
    nlinarith [mul_le_mul_of_nonneg_left hpd (show 0≤4*s by dsimp [s]; positivity)]
  have hdB : d≤8*s/n := (le_div_iff₀ hn).mpr (by simpa [y,mul_comm] using hyB)
  have hdSq : (n:ℝ)*d^2 ≤ 64*(s^2/n) := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hn.le hd) hyB 2
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hn).mpr
    nlinarith only [hsq]
  have hC : 0≤ (1+A)/A := by positivity
  have hlow : 1-((1+A)/A)*d ≤ b/(A*p) := by
    apply (le_div_iff₀ (mul_pos hA hp₀)).mpr
    have h1 := mul_le_mul_of_nonneg_left hpd hA.le
    have h2 := mul_le_mul_of_nonneg_left hp (show 0≤(1+A)*d by positivity)
    field_simp [hA.ne']
    nlinarith [mul_le_mul_of_nonneg_left (show A*p-b≤(1+A)*d by linarith) hA.le,
      mul_le_mul_of_nonneg_left h2 hA.le]
  have hrel : y*(b/(A*p))=(n:ℝ)/R := by
    dsimp [y]; field_simp; linear_combination hprod
  have happrox : y-(64*((1+A)/A))*(s^2/n) ≤ (n:ℝ)/R := by
    have h1 := mul_le_mul_of_nonneg_left hlow (mul_nonneg hn.le hd)
    change y*(1-((1+A)/A)*d) ≤ y*(b/(A*p)) at h1
    rw [hrel] at h1
    dsimp [y] at h1 ⊢
    nlinarith only [h1,mul_le_mul_of_nonneg_left hdSq hC]
  have hg : 0<A-8*s/n := sub_pos.mpr hgap
  have hypos : 0<y := mul_pos hn hd₀
  have hbexp : b≤exp y*d := by
    rw [hb,show exp y = (exp d)^n from exp_nat_mul d n]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp₀.le
      (hpd.trans (by linarith [Real.add_one_le_exp d])) _) hd
  have hlog : log (A-8*s/n) ≤ y-s+log s := by
    by_cases hys : y ≤ s
    · have hh : (n:ℝ)*(A-8*s/n)≤ exp y*y := by
        have h1 : A-8*s/n≤b := by linarith
        calc
          _ ≤ (n:ℝ)*b := mul_le_mul_of_nonneg_left h1 hn.le
          _ ≤ (n:ℝ)*(exp y*d) := mul_le_mul_of_nonneg_left hbexp hn.le
          _ = _ := by dsimp [y]; ring
      have hl := log_le_log (mul_pos hn hg) hh
      rw [log_mul hn.ne' hg.ne',log_mul (exp_pos _).ne' hypos.ne',log_exp] at hl
      change s + _ ≤ _ at hl
      linarith [log_le_log hypos hys]
    · have hg' : A-8*s/n ≤ s := by
        have hsmall : 0≤8*s/n := by dsimp [s]; positivity
        change A ≤ s at hsize
        linarith
      linarith [log_le_log hg hg']
  change log (A-8*s/n)-_ ≤ _-s+log s
  linarith

end
end FelixKMS
end

section
namespace FelixKMS
open Filter Real OMA.S_mo_334626
open scoped Topology
noncomputable section

/-- No spectral point exceeds the matching root to second order. -/
theorem global_lower {ρ : ℂ} (hρ : ‖ρ‖=1) (h1 : ρ≠1) (hm : ρ≠-1)
    (hpos : ∀ᶠ n : ℕ in atTop, 0<radius n ρ)
    (hcomp : ∀ᶠ n : ℕ in atTop, (n:ℝ)/radius n ρ ≤ 2*scale n) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, log ‖1-ρ^2‖-ε ≤ (n:ℝ)/radius n ρ-scale n+log (scale n) := by
  let A := ‖1-ρ^2‖
  have ha : 0<A := norm_pos_iff.mpr (rho_sq_ne h1 hm)
  have hx : Tendsto (fun n : ℕ => 8*scale n/n) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using scale_small.const_mul 8
  have hlog : Tendsto (fun n : ℕ => log (A-8*scale n/n)) atTop (𝓝 (log A)) := by
    have hlim : Tendsto (fun n : ℕ => A-8*scale n/n) atTop (𝓝 A) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=A)).sub hx
    exact hlim.log ha.ne'
  have herr : Tendsto (fun n : ℕ => (64*((1+A)/A))*((scale n)^2/n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using scale_sq_small.const_mul (64*((1+A)/A))
  have hlim := hlog.sub herr
  rw [sub_zero] at hlim
  filter_upwards [eventually_ge_atTop 2,hpos,hcomp,scale_top.eventually_gt_atTop 0,
    scale_top.eventually_ge_atTop A,hx.eventually_lt_const ha,
    hx.eventually_lt_const (by norm_num : (0:ℝ)<1),
    hlim.eventually_const_lt (sub_lt_self (log A) he)] with n hn hR hc hs hA hg hx' hlim'
  obtain ⟨v,hv,hval⟩ := radius_realized hn ρ
  obtain ⟨p,d,b,hp,hd,_,hpd,hab,hb,hprod⟩ := norm_parameters hn hρ h1 hm hv
  rw [hval] at hprod
  have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hsn : 8*scale n≤n := by
    have hh := (div_lt_iff₀ hn').mp hx'
    linarith
  exact hlim'.le.trans (scalar_bound hn' hR ha hp hd hpd hab hb hprod hs hc hsn hg hA)

end
end FelixKMS
end

section
namespace FelixKMS
open Filter OMA.S_mo_334626
open scoped Topology

theorem answer : ∀ ρ : ℂ, ‖ρ‖ = 1 → ρ ≠ 1 → ρ ≠ -1 →
    Tendsto (fun n : ℕ => (n:ℝ)/radius n ρ-Real.log n+Real.log (Real.log n)) atTop (𝓝 (Real.log ‖1-ρ^2‖)) := by
  intro ρ hρ hp hm
  obtain ⟨w,hw,hr⟩ := exists_branch hρ hp hm
  obtain ⟨hg,hv⟩ := branch_value hρ hp hm (fun n => Complex.abs_arg_le_pi _) hw
  exact spectral_squeeze hp hm hg hr hv fun hpos hcomp _ he => global_lower hρ hp hm hpos hcomp he

end FelixKMS
end

theorem OMA.solution : type_of% @OMA.S_mo_334626.main := FelixKMS.answer
