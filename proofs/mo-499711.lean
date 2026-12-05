import OMAStatements.S_mo_499711

namespace OMA.PoissonAnnuli
open MeasureTheory Filter Set Metric
open scoped Topology Gradient RealInnerProductSpace ContDiff ENNReal

private noncomputable def outerRadius (n : ℕ) : ℝ := Real.exp (-(n:ℝ)-4)
private noncomputable def depth (n : ℕ) : ℝ := ((n:ℝ)+2)^2
private noncomputable def innerRadius (n : ℕ) : ℝ := outerRadius n * Real.exp (-depth n)
private noncomputable def flux (n : ℕ) : ℝ := ((outerRadius n)^2-(innerRadius n)^2)/(4*depth n)
private noncomputable def profile (n : ℕ) (r : ℝ) : ℝ :=
  ((outerRadius n)^2-r^2)/4 + flux n * Real.log (r/outerRadius n)

private theorem radii (n : ℕ) :
    0 < innerRadius n ∧ 4*innerRadius n < outerRadius n ∧ 0 < outerRadius n := by
  have hR : 0 < outerRadius n := Real.exp_pos _
  have hL : 4 ≤ depth n := by dsimp [depth]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have he : 4 < Real.exp (depth n) := by linarith [Real.add_one_le_exp (depth n)]
  have h : 4 * Real.exp (-depth n) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]; exact he
  refine ⟨mul_pos hR (Real.exp_pos _), ?_, hR⟩
  dsimp [innerRadius]
  nlinarith [mul_pos hR (sub_pos.mpr h)]

private theorem boundary_profile (n : ℕ) :
    profile n (innerRadius n) = 0 ∧ profile n (outerRadius n) = 0 := by
  have hR := (radii n).2.2
  have hL : 0 < depth n := by dsimp [depth]; positivity
  constructor
  · unfold profile flux
    have he : innerRadius n / outerRadius n = Real.exp (-depth n) := by dsimp [innerRadius]; field_simp
    rw [he, Real.log_exp]; field_simp; ring
  · simp [profile, hR.ne']

private theorem profile_deriv (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (profile n) (-r/2 + flux n/r) r := by
  have hR := (radii n).2.2
  have hd := (((hasDerivAt_const r ((outerRadius n)^2)).sub ((hasDerivAt_id r).pow 2)).div_const 4).add
    ((((hasDerivAt_id r).div_const (outerRadius n)).log (div_pos hr hR).ne').const_mul (flux n))
  have he : -r/2 + flux n/r = (0 - (2:ℝ)*r^(2-1:ℕ)*1)/4 +
      flux n*(1/outerRadius n/(r/outerRadius n)) := by field_simp; ring
  rw [he]
  exact hd

private theorem profile_equation (n : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (profile n)) r + deriv (profile n) r /r = -1 := by
  have heq : deriv (profile n) =ᶠ[𝓝 r] (fun s : ℝ => -s/2 + flux n/s) :=
    (lt_mem_nhds hr).mono (fun _ hs => (profile_deriv n hs).deriv)
  have hd := (((hasDerivAt_id r).neg.div_const 2).add
    ((hasDerivAt_const r (flux n)).div (hasDerivAt_id r) hr.ne'))
  have hd' : HasDerivAt (fun s : ℝ => -s/2+flux n/s)
      (-1/2 + (0*r-flux n*1)/r^2) r := hd
  rw [heq.deriv_eq, hd'.deriv, (profile_deriv n hr).deriv]
  field_simp; ring

private theorem flux_lower (n : ℕ) : outerRadius n ^2 ≤ 8*depth n*flux n := by
  have ⟨hi, h, hR⟩ := radii n
  have hL : 0 < depth n := by dsimp [depth]; positivity
  unfold flux
  field_simp
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < outerRadius n + 4*innerRadius n by positivity)]

private theorem hole_scale (n : ℕ) : 32*depth n*innerRadius n^2 ≤ outerRadius n^2 := by
  let L := depth n
  have hL : 4 ≤ L := by dsimp [L, depth]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : 64 ≤ L^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hL 3
    norm_num at h; exact h
  have he := Real.pow_div_factorial_le_exp (2*L) (show 0 ≤ 2*L by linarith) 4
  norm_num [Nat.factorial] at he
  have hexp : 32*L ≤ Real.exp (2*L) := by nlinarith [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hpow)]
  have hp : 32*L * Real.exp (-L)^2 ≤ 1 := by
    rw [Real.exp_neg, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity),
      ← Real.exp_nat_mul]
    simpa only [Nat.cast_ofNat] using hexp
  change 32*L*(outerRadius n*Real.exp (-L))^2 ≤ _
  nlinarith [mul_nonneg (sq_nonneg (outerRadius n)) (sub_nonneg.mpr hp)]

private theorem boundary_slope (n : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 2*innerRadius n) :
    (outerRadius n)^2 / (32*depth n*innerRadius n) ≤ deriv (profile n) s := by
  have ⟨hi, _, hR⟩ := radii n
  have hL : 0 < depth n := by dsimp [depth]; positivity
  have hf := flux_lower n
  have hw := hole_scale n
  have hs2 := pow_le_pow_left₀ hs.le hs' 2
  have hc : (outerRadius n)^2 / (16*depth n) ≤ flux n - s^2/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hs2)]
  rw [(profile_deriv n hs).deriv]
  calc
    _ ≤ (outerRadius n)^2/(16*depth n)/s := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by
        nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hs')])
    _ ≤ (flux n-s^2/2)/s := div_le_div_of_nonneg_right hc hs.le
    _ = _ := by field_simp; ring

private theorem slope_mass_unbounded {p : ℝ} (hp : 2 < p) (C : ℝ) :
    ∃ n : ℕ, C < innerRadius n^2 *
      ((outerRadius n)^2/(32*depth n*innerRadius n))^p := by
  have hp0 : 0 < p := by linarith
  let a := p-2
  let b := p+2+2*p
  let c := 4*(p+2)+p*(Real.log 32+4)
  have ha : 0 < a := sub_pos.mpr hp
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (max ((b+1)/a) (C+c)))
  have hn1 : (1:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn2 : (b+1)/a < (n:ℝ) := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hn
  have hn3 : C+c < (n:ℝ) := (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hn
  have hquad : C < a*((n:ℝ)+2)^2 - b*n-c := by
    have h1 := (div_lt_iff₀ ha).mp hn2
    nlinarith [mul_pos (show (0:ℝ)<n by linarith) (sub_pos.mpr h1),
      mul_nonneg ha.le (show (0:ℝ) ≤ n by positivity)]
  refine ⟨n, ?_⟩
  have hi := (radii n).1
  have hR := (radii n).2.2
  have hL : 0 < depth n := by dsimp [depth]; positivity
  have hlo : Real.log (depth n) ≤ 2*((n:ℝ)+2) := by
    rw [depth, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+2 by positivity)]
  have hlogR : Real.log (outerRadius n) = -(n:ℝ)-4 := by simp [outerRadius]
  have hlogr : Real.log (innerRadius n) = -(n:ℝ)-4-depth n := by
    rw [innerRadius, Real.log_mul hR.ne' (Real.exp_pos _).ne', hlogR, Real.log_exp]; ring
  let m := innerRadius n^2 * ((outerRadius n)^2/(32*depth n*innerRadius n))^p
  have hm : 0 < m := by dsimp [m]; positivity
  have ht : C < Real.log m := by
    dsimp only [m]
    rw [Real.log_mul (pow_pos hi 2).ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity), Real.log_div (pow_pos hR 2).ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by positivity) hi.ne',
      Real.log_mul (by norm_num) hL.ne', hlogR, hlogr]
    dsimp [a,b,c] at hquad
    change C < 2* (-(n:ℝ)-4-depth n) + p*_
    dsimp [depth] at hquad hlo ⊢
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hlo)]
  exact ht.trans (by linarith [Real.log_le_sub_one_of_pos hm])

private noncomputable def center (n : ℕ) : ℂ := (16*outerRadius n : ℝ)
private def cell (n : ℕ) : Set ℂ := {z | innerRadius n < ‖z-center n‖ ∧ ‖z-center n‖ < outerRadius n}
private def domain : Set ℂ := ⋃ n, cell n
private noncomputable def witnessBall (n : ℕ) : Set ℂ :=
  ball (center n + ((3*innerRadius n/2 : ℝ) : ℂ)) (innerRadius n/4)
private noncomputable def radial (n : ℕ) (z : ℂ) := profile n ‖z-center n‖

private theorem radius_mono {m n : ℕ} (h : m < n) : 2*outerRadius n ≤ outerRadius m := by
  have hh : (m:ℝ)+1 ≤ n := by exact_mod_cast h
  have h' := Real.exp_le_exp.mpr (show -(n:ℝ)-4+1 ≤ -(m:ℝ)-4 by linarith)
  rw [Real.exp_add] at h'
  exact (mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (Real.exp_pos _).le).trans
    (by simpa only [outerRadius, mul_comm] using h')

private theorem center_separation {m n : ℕ} (hne : m ≠ n) :
    3*outerRadius m + 3*outerRadius n < dist (center m) (center n) := by
  have hr (k : ℕ) := (radii k).2.2
  rw [dist_eq_norm, center, center, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := radius_mono h
    rw [abs_of_nonneg (by linarith [hr n])]
    linarith [hr n]
  · have hh := radius_mono h
    rw [abs_of_nonpos (by linarith [hr m])]
    linarith [hr m]

private theorem cell_open (n : ℕ) : IsOpen (cell n) :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

private theorem domain_open : IsOpen domain := isOpen_iUnion cell_open

private theorem domain_bounded : Bornology.IsBounded domain := by
  apply (isBounded_ball (x := (0:ℂ)) (r := 18)).subset
  intro z hz
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
  have h := hn.2
  have hR : outerRadius n ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hc : ‖center n‖ = 16*outerRadius n := by
    simp only [center,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 16*outerRadius n from mul_nonneg (by norm_num) (radii n).2.2.le)]
  rw [mem_ball,dist_zero_right]
  linarith [norm_le_norm_sub_add z (center n)]

private theorem witness_radii (n : ℕ) {z : ℂ} (hz : z ∈ witnessBall n) :
    innerRadius n < ‖z-center n‖ ∧ ‖z-center n‖ < 2*innerRadius n := by
  let c := center n + ((3*innerRadius n/2 : ℝ) : ℂ)
  have hi := (radii n).1
  have hd : dist z c < innerRadius n/4 := hz
  have he : dist c (center n) = 3*innerRadius n/2 := by
    simp only [c,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 3*innerRadius n/2 by positivity)]
  rw [← dist_eq_norm]
  have h1 := dist_triangle z c (center n)
  have h2 := dist_triangle c z (center n)
  rw [dist_comm c z] at h2
  constructor <;> linarith

private theorem witness_subset (n : ℕ) : witnessBall n ⊆ cell n := by
  intro z hz
  have h := witness_radii n hz
  exact ⟨h.1,by linarith [(radii n).1,(radii n).2.1,h.2]⟩

private theorem witness_area (n : ℕ) :
    volume.real (witnessBall n) = Real.pi/16 * innerRadius n ^2 := by
  rw [Measure.real_def, witnessBall, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (div_nonneg (radii n).1.le (by norm_num))]
  change (innerRadius n / 4)^2 * Real.pi = _
  ring

private theorem radial_gradient_size (n : ℕ) {z : ℂ} (hz : z ≠ center n) :
    deriv (profile n) ‖z-center n‖ ≤ ‖gradient (radial n) z‖ := by
  let v := z-center n
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hd : HasFDerivAt (fun w : ℂ => w-center n) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).sub_const (center n)
  have hn := (Real.hasDerivAt_sqrt (sq_pos_of_pos hv).ne').comp_hasFDerivAt z hd.norm_sq
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at hn
  have hp := (profile_deriv n hv).comp_hasFDerivAt z hn
  simp only [Function.comp_def] at hp
  have hfr := hp.fderiv
  have hk : inner ℝ (gradient (radial n) z) v = deriv (profile n) ‖v‖ * ‖v‖ := by
    rw [inner_gradient_left]
    change fderiv ℝ (fun w : ℂ => profile n ‖w-center n‖) z v = _
    rw [hfr,(profile_deriv n hv).deriv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    change (-‖v‖/2 + flux n/‖v‖) * ((1/(2*‖v‖))*(2*inner ℝ v v)) = _
    rw [real_inner_self_eq_norm_sq]
    field_simp
  have hb := real_inner_le_norm (gradient (radial n) z) v
  rw [hk] at hb
  exact (mul_le_mul_iff_left₀ hv).mp hb

private theorem no_higher_integral {G : ℂ → ℂ}
    (agree : ∀ n, G =ᵐ[volume.restrict (cell n)] gradient (radial n))
    {p : ℝ} (hp : 2 < p) : ¬MemLp G (ENNReal.ofReal p) (volume.restrict domain) := by
  intro hmem
  have hp0 : 0 < p := by linarith
  have hint : IntegrableOn (fun z => ‖G z‖ ^ p) domain volume := by
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le] using hmem.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  let I := ∫ z in domain, ‖G z‖ ^ p
  obtain ⟨n,hn⟩ := slope_mass_unbounded hp (16*I/Real.pi)
  have hwd := (witness_subset n).trans (Set.subset_iUnion cell n)
  let W := witnessBall n
  let d := (outerRadius n)^2/(32*depth n*innerRadius n)
  have hd : 0 ≤ d := by dsimp [d, depth]; positivity [(radii n).1]
  have hl : (fun _ : ℂ => d^p) ≤ᵐ[volume.restrict W] (fun z => ‖G z‖^p) := by
    have hg := (agree n).filter_mono (ae_mono (Measure.restrict_mono (witness_subset n) le_rfl))
    filter_upwards [hg, ae_restrict_mem (s := W) isOpen_ball.measurableSet] with z hgz hz
    have hh := witness_radii n hz
    have hv := hh.1.trans' (radii n).1
    have hnz : z ≠ center n := sub_ne_zero.mp (norm_pos_iff.mp hv)
    rw [hgz]
    exact Real.rpow_le_rpow hd ((boundary_slope n hv hh.2.le).trans (radial_gradient_size n hnz)) hp0.le
  have hwi := hint.mono_set hwd
  have hwfin : volume W ≠ ⊤ := measure_ball_ne_top
  have hcw : IntegrableOn (fun _ : ℂ => d^p) W volume := integrableOn_const hwfin
  have hlow := integral_mono_ae (μ := volume.restrict W) hcw hwi hl
  rw [setIntegral_const, smul_eq_mul, witness_area] at hlow
  have hu : (∫ z in W, ‖G z‖^p) ≤ I := setIntegral_mono_set hint
    (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _) (Eventually.of_forall hwd)
  have hlarge := (div_lt_iff₀ Real.pi_pos).mp hn
  change 16*I < innerRadius n^2*d^p*Real.pi at hlarge
  nlinarith

open OMA.S_mo_499711

private theorem test_gradient_mem {D : Set ℂ} {φ : ℂ → ℝ} (hφ : Test D φ) :
    MemLp (gradient φ) 2 (volume.restrict D) := by
  have hc : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp (hφ.1.continuous_fderiv (by simp))
  have hcompact : HasCompactSupport (gradient φ) :=
    (hφ.2.1.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ ℂ).symm)
  exact hc.memLp_of_hasCompactSupport hcompact

private def GradientClosure (D : Set ℂ) (G : ℂ → ℂ) : Prop :=
  MemLp G 2 (volume.restrict D) ∧ ∃ ψ : ℕ → ℂ → ℝ, (∀ j, Test D (ψ j)) ∧
    Tendsto (fun j => eLpNorm (fun x => gradient (ψ j) x-G x) 2 (volume.restrict D)) atTop (𝓝 0)

private theorem pair_toLp {μ : Measure ℂ} {F H : ℂ → ℂ} (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
    inner ℝ (hF.toLp F) (hH.toLp H) = ∫ x, inner ℝ (F x) (H x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp,hH.coeFn_toLp] with x h1 h2
  rw [h1,h2]

private theorem equality_on_gradient_closure {D : Set ℂ} {F H V : ℂ → ℂ}
    (hF : MemLp F 2 (volume.restrict D)) (hH : MemLp H 2 (volume.restrict D))
    (hV : GradientClosure D V)
    (eqTest : ∀ φ : ℂ → ℝ, Test D φ →
      (∫ x in D, inner ℝ (F x) (gradient φ x)) = ∫ x in D, inner ℝ (H x) (gradient φ x)) :
    inner ℝ (hF.toLp F) (hV.1.toLp V) = inner ℝ (hH.toLp H) (hV.1.toLp V) := by
  obtain ⟨ψ,hψ,hlim⟩ := hV.2
  let v (j : ℕ) := (test_gradient_mem (hψ j)).toLp (gradient (ψ j))
  have hv : Tendsto v atTop (𝓝 (hV.1.toLp V)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm v V hV.1).2
    apply hlim.congr
    intro j
    apply eLpNorm_congr_ae
    filter_upwards [(test_gradient_mem (hψ j)).coeFn_toLp] with x hx
    simp only [Pi.sub_apply, v, hx]
  have heq (j : ℕ) : inner ℝ (hF.toLp F) (v j) = inner ℝ (hH.toLp H) (v j) := by
    dsimp only [v]
    rw [pair_toLp, pair_toLp, eqTest _ (hψ j)]
  exact tendsto_nhds_unique ((tendsto_const_nhds.inner hv).congr heq)
    (tendsto_const_nhds.inner hv)

private theorem unique_gradient {D : Set ℂ} {F H : ℂ → ℂ}
    (hF : GradientClosure D F) (hH : GradientClosure D H)
    (eqTest : ∀ φ : ℂ → ℝ, Test D φ →
      (∫ x in D, inner ℝ (F x) (gradient φ x)) = ∫ x in D, inner ℝ (H x) (gradient φ x)) :
    F =ᵐ[volume.restrict D] H := by
  have e1 := equality_on_gradient_closure hF.1 hH.1 hF eqTest
  have e2 := equality_on_gradient_closure hF.1 hH.1 hH eqTest
  apply (hF.1.toLp_eq_toLp_iff hH.1).mp
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right, inner_sub_left, inner_sub_left, e1, e2]
  ring

private theorem component_near (n : ℕ) {x : ℂ} (hx : x ∈ domain)
    (hd : dist x (center n) ≤ 2*outerRadius n) : x ∈ cell n := by
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hx
  by_contra hbad
  have hmn : m ≠ n := by rintro rfl; exact hbad hm
  have he := center_separation hmn
  have hxm : dist x (center m) < outerRadius m := by simpa only [dist_eq_norm] using hm.2
  have ht := dist_triangle (center m) x (center n)
  rw [dist_comm (center m) x] at ht
  linarith [(radii m).2.2,(radii n).2.2]

private theorem restrict_gradient {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : ZeroTrace volume domain u G) (n : ℕ) : GradientClosure (cell n) G := by
  let b : ContDiffBump (center n) := ⟨outerRadius n,2*outerRadius n,(radii n).2.2,
    by linarith [(radii n).2.2]⟩
  have hmeas : volume.restrict (cell n) ≤ volume.restrict domain :=
    Measure.restrict_mono (Set.subset_iUnion cell n) le_rfl
  obtain ⟨v,hv,_,hgrad⟩ := hu.2.2
  let ψ (j : ℕ) := (b:ℂ → ℝ) * v j
  have ht (j : ℕ) : Test (cell n) (ψ j) := by
    refine ⟨b.contDiff.mul (hv j).1,b.hasCompactSupport.mul_right,?_⟩
    intro x hx
    have hl := (closure_mono (Function.support_mul_subset_left (b:ℂ → ℝ) (v j))) hx
    have hr := (closure_mono (Function.support_mul_subset_right (b:ℂ → ℝ) (v j))) hx
    change x ∈ tsupport b at hl
    rw [b.tsupport_eq] at hl
    exact component_near n ((hv j).2.2 hr) hl
  have heq (j : ℕ) (x : ℂ) (hx : x ∈ cell n) : gradient (ψ j) x = gradient (v j) x := by
    apply Filter.EventuallyEq.gradient_eq
    have hh : x ∈ ball (center n) b.rIn := by simpa only [mem_ball,dist_eq_norm,b] using hx.2
    filter_upwards [b.eventuallyEq_one_of_mem_ball hh] with y hy
    change b y = 1 at hy
    simp only [ψ,Pi.mul_apply,hy,one_mul]
  refine ⟨hu.2.1.mono_measure hmeas,ψ,ht,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad (fun _ => bot_le)
  intro j
  calc
    _ = eLpNorm (fun x => gradient (v j) x-G x) 2 (volume.restrict (cell n)) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem (cell_open n).measurableSet] with x hx
      rw [heq j x hx]
    _ ≤ _ := eLpNorm_mono_measure _ hmeas

private theorem test_integrals {D : Set ℂ} {G : ℂ → ℂ} {f φ : ℂ → ℝ} (hφ : Test D φ) :
    (∫ x in D, inner ℝ (G x) (gradient φ x)) = (∫ x, inner ℝ (G x) (gradient φ x)) ∧
    (∫ x in D, f x*φ x) = ∫ x, f x*φ x := by
  have hz (x : ℂ) (hx : x ∉ D) : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
  constructor <;> apply setIntegral_eq_integral_of_forall_compl_eq_zero <;> intro x hx
  · have he : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (hz x hx)
    rw [he.gradient_eq]; simp
  · have hv := (notMem_tsupport_iff_eventuallyEq.mp (hz x hx)).eq_of_nhds
    simp only [Pi.zero_apply] at hv
    rw [hv,mul_zero]

private theorem restrict_weak {f : ℂ → ℝ} {G : ℂ → ℂ}
    (h : WeakPoisson volume domain f G) (n : ℕ) : WeakPoisson volume (cell n) f G := by
  intro φ hφ
  have ht : Test domain φ := ⟨hφ.1,hφ.2.1,hφ.2.2.trans (Set.subset_iUnion cell n)⟩
  have hD := test_integrals (G := G) (f := f) ht
  have hn := test_integrals (G := G) (f := f) hφ
  exact hn.1.trans (hD.1.symm.trans ((h φ ht).trans (hD.2.trans hn.2.symm)))

private noncomputable def taper (j : ℕ) (s : ℝ) :=
  Real.smoothTransition (((j:ℝ)+1)*s-1)

private noncomputable def primitive (j : ℕ) (s : ℝ) := ∫ t in (0:ℝ)..s, taper j t

private theorem taper_smooth (j : ℕ) : ContDiff ℝ ∞ (taper j) :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => ((j:ℝ)+1)*s-1))

private theorem primitive_deriv (j : ℕ) (s : ℝ) : HasDerivAt (primitive j) (taper j s) s :=
  ((taper_smooth j).continuous.integral_hasStrictDerivAt 0 s).hasDerivAt

private theorem primitive_smooth (j : ℕ) : ContDiff ℝ ∞ (primitive j) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun s => (primitive_deriv j s).differentiableAt, ?_⟩
  rw [show deriv (primitive j) = taper j from funext (fun s => (primitive_deriv j s).deriv)]
  exact taper_smooth j

private theorem primitive_zero {j : ℕ} {s : ℝ} (hs : s ≤ 1/((j:ℝ)+1)) : primitive j s = 0 := by
  have hpos : (0:ℝ) < (j:ℝ)+1 := by positivity
  have h (t : ℝ) (ht : t ∈ Set.uIcc 0 s) : taper j t = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have hu : t ≤ 1/((j:ℝ)+1) := ht.2.trans (max_le (by positivity) hs)
    linarith [(le_div_iff₀ hpos).mp hu]
  unfold primitive
  calc
    _ = ∫ _ in (0:ℝ)..s, (0:ℝ) := intervalIntegral.integral_congr h
    _ = _ := by simp

private theorem smooth_gradient_closure {D : Set ℂ} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {U : ℂ → ℝ} (hU : ∀ x ∈ closure D, ContDiffAt ℝ ∞ U x) (hpos : ∀ x ∈ D, 0 < U x)
    (hzero : ∀ x ∈ frontier D, U x = 0) : GradientClosure D (gradient U) := by
  classical
  let v (j : ℕ) := D.indicator (fun x => primitive j (U x))
  have near_in (j : ℕ) {x : ℂ} (hx : x ∈ D) :
      v j =ᶠ[𝓝 x] (fun y => primitive j (U y)) := by
    filter_upwards [ho.mem_nhds hx] with y hy using Set.indicator_of_mem hy _
  have near_out (j : ℕ) {x : ℂ} (hx : x ∉ D) : v j =ᶠ[𝓝 x] 0 := by
    by_cases hc : x ∈ closure D
    · have hfront : x ∈ frontier D := by simpa only [frontier, ho.interior_eq, Set.mem_sdiff] using And.intro hc hx
      have hsmall : U x < 1/((j:ℝ)+1) := by rw [hzero x hfront]; positivity
      filter_upwards [(hU x hc).continuousAt.eventually_lt continuousAt_const hsmall] with y hy
      by_cases h : y ∈ D <;> simp [v,h,primitive_zero hy.le]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      exact Set.indicator_of_notMem (fun h => hy (subset_closure h)) _
  have ht (j : ℕ) : Test D (v j) := by
    have hsub : tsupport (v j) ⊆ D := by
      intro x hx
      by_contra h
      exact (notMem_tsupport_iff_eventuallyEq.mpr (near_out j h)) hx
    refine ⟨contDiff_iff_contDiffAt.mpr ?_, ?_, hsub⟩
    · intro x
      by_cases hx : x ∈ D
      · exact ((primitive_smooth j).contDiffAt.comp x (hU x (subset_closure hx))).congr_of_eventuallyEq (near_in j hx)
      · exact contDiffAt_const.congr_of_eventuallyEq (near_out j hx)
    · exact hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (hsub.trans subset_closure)
  have gradCont (x : ℂ) (hx : x ∈ closure D) : ContinuousAt (gradient U) x :=
    (InnerProductSpace.toDual ℝ ℂ).symm.continuous.continuousAt.comp
      ((hU x hx).fderiv_right (m := 1) (by norm_cast)).continuousAt
  have gc : ContinuousOn (gradient U) (closure D) := fun x hx => (gradCont x hx).continuousWithinAt
  have gmem : MemLp (gradient U) 2 (volume.restrict D) := by
    apply (memLp_two_iff_integrable_sq_norm ((gc.mono subset_closure).aestronglyMeasurable ho.measurableSet)).mpr
    exact ((gc.norm.pow 2).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have gform (j : ℕ) {x : ℂ} (hx : x ∈ D) :
      gradient (v j) x = taper j (U x) • gradient U x := by
    rw [(near_in j hx).gradient_eq]
    have hd := (primitive_deriv j (U x)).comp_hasFDerivAt x
      ((hU x (subset_closure hx)).differentiableAt (by simp)).hasFDerivAt
    simp only [Function.comp_def] at hd
    change (InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ (fun y => primitive j (U y)) x) = _
    rw [hd.fderiv, map_smul]
    rfl
  let e (j : ℕ) (x : ℂ) := gradient (v j) x-gradient U x
  have em (j : ℕ) : MemLp (e j) 2 (volume.restrict D) := (test_gradient_mem (ht j)).sub gmem
  have hlim : Tendsto (fun j => ∫ x in D, ‖e j x‖^2) atTop (𝓝 0) := by
    have hi := (memLp_two_iff_integrable_sq_norm gmem.aestronglyMeasurable).mp gmem
    have lim := tendsto_integral_of_dominated_convergence (μ := volume.restrict D)
      (F := fun j x => ‖e j x‖^2) (f := fun _ => (0:ℝ)) (fun x => ‖gradient U x‖^2)
      (fun j => ((em j).aestronglyMeasurable.norm.pow 2)) hi
    apply (by simpa only [integral_zero] using lim : _ → _ → _)
    · intro j
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      have he : taper j (U x) • gradient U x - gradient U x = (taper j (U x)-1) • gradient U x := by rw [sub_smul, one_smul]
      simp only [e, gform j hx, he, norm_smul, Real.norm_eq_abs]
      have hl : 0 ≤ taper j (U x) := Real.smoothTransition.nonneg _
      have hu : taper j (U x) ≤ 1 := Real.smoothTransition.le_one _
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonpos (sub_nonpos.mpr hu)]
      apply pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_right (by linarith : -(taper j (U x)-1) ≤ 1)
        (norm_nonneg _)).trans_eq (one_mul _)
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      obtain ⟨N,hN⟩ := exists_nat_gt (2/(U x))
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with j hj
      have hNj : (N:ℝ) ≤ j := by exact_mod_cast hj
      have hh : taper j (U x) = 1 := Real.smoothTransition.one_of_one_le (by
        nlinarith [(div_lt_iff₀ (hpos x hx)).mp hN,
          mul_nonneg (sub_nonneg.mpr hNj) (hpos x hx).le, hpos x hx])
      simp [e,gform j hx,hh]
  refine ⟨gmem,v,ht,?_⟩
  have hh : Tendsto (fun j => ENNReal.ofReal (Real.sqrt (∫ x in D, ‖e j x‖^2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp hlim)
  apply hh.congr
  intro j
  change _ = eLpNorm (e j) 2 (volume.restrict D)
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (em j)]
  simp [Real.sqrt_eq_rpow]


private theorem profile_positive (n : ℕ) {s : ℝ} (hs : innerRadius n < s) (hs' : s < outerRadius n) :
    0 < profile n s := by
  have ⟨hr, h4, hR⟩ := radii n
  have hL : 0 < depth n := by unfold depth; positivity
  have hf : 0 < flux n := by
    unfold flux
    have hprod := mul_pos (sub_pos.mpr h4) (show 0 < outerRadius n + 4*innerRadius n by positivity)
    exact div_pos (by nlinarith) (by positivity)
  have hc : StrictConcaveOn ℝ (Icc (innerRadius n) (outerRadius n)) (profile n) := by
    apply strictConcaveOn_of_deriv2_neg' (convex_Icc _ _)
    · exact fun x hx => (profile_deriv n (hr.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      have hx0 := hr.trans_le hx.1
      have he := profile_equation n hx0
      rw [(profile_deriv n hx0).deriv] at he
      change deriv (deriv (profile n)) x < 0
      have hval : (-x/2 + flux n/x)/x = -1/2 + flux n/x^2 := by field_simp
      rw [hval] at he
      linarith [div_pos hf (sq_pos_of_pos hx0)]
  have hslope := hc.slope_anti_adjacent (left_mem_Icc.mpr (hs.trans hs').le)
    (right_mem_Icc.mpr (hs.trans hs').le) hs hs'
  rw [(boundary_profile n).1,(boundary_profile n).2,zero_sub,sub_zero] at hslope
  by_contra! h
  exact (not_lt_of_ge ((div_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hs.le)).trans
    (div_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hs'.le)))) hslope

private theorem radial_smooth (n : ℕ) {z : ℂ} (hz : z ≠ center n) :
    ContDiffAt ℝ ∞ (radial n) z := by
  have hd : ContDiffAt ℝ ∞ (fun x : ℂ => ‖x-center n‖) z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hz)
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  unfold radial profile
  exact ((contDiffAt_const.sub (hd.pow 2)).div_const 4).add
    (contDiffAt_const.mul ((hd.div_const _).log (div_ne_zero hn (radii n).2.2.ne')))

private theorem radial_closure (n : ℕ) : GradientClosure (cell n) (gradient (radial n)) := by
  have hcl : closure (cell n) ⊆ {z : ℂ | innerRadius n ≤ ‖z-center n‖ ∧ ‖z-center n‖ ≤ outerRadius n} :=
    closure_minimal (fun _ h => ⟨h.1.le,h.2.le⟩)
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
  apply smooth_gradient_closure (cell_open n) (domain_bounded.subset (Set.subset_iUnion cell n))
  · intro x hx
    apply radial_smooth
    exact sub_ne_zero.mp (norm_pos_iff.mp ((radii n).1.trans_le (hcl hx).1))
  · exact fun _ hx => profile_positive n hx.1 hx.2
  · intro x hx
    rw [frontier,(cell_open n).interior_eq] at hx
    obtain ⟨h1,h2⟩ := hcl hx.1
    by_cases h : innerRadius n = ‖x-center n‖
    · simpa only [radial,← h] using (boundary_profile n).1
    · have hout : ‖x-center n‖ = outerRadius n := by
        by_contra h'
        exact hx.2 ⟨lt_of_le_of_ne h1 h, lt_of_le_of_ne h2 h'⟩
      simpa only [radial,hout] using (boundary_profile n).2


open InnerProductSpace Laplacian

private theorem norm_laplacian (c z : ℂ) : Δ (fun x : ℂ => ‖x-c‖^2) z = 4 := by
  have hshift := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun x : ℂ => ‖x‖^2) 2 c z
  let L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := 2 • (innerSL ℝ (E := ℂ))
  have hlin : fderiv ℝ (fun x : ℂ => ‖x‖^2) = ⇑L := fderiv_norm_sq
  have hd : fderiv ℝ (⇑L) (z-c) = L := L.fderiv
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [hshift,iteratedFDeriv_two_apply,hlin,hd]
  norm_num [L]
  change 2 * inner ℝ (1:ℂ) 1 + 2 * inner ℝ Complex.I Complex.I = 4
  norm_num [real_inner_self_eq_norm_sq]

private theorem radial_laplacian (n : ℕ) {z : ℂ} (hz : z ≠ center n) : Δ (radial n) z = -1 := by
  let q := fun x : ℂ => ‖x-center n‖^2
  let H := (fun _ : ℂ => outerRadius n ^2/4 - flux n * Real.log (outerRadius n)) +
    (flux n) • (fun x : ℂ => Real.log ‖x-center n‖)
  have hh : HarmonicAt H z :=
    (harmonicAt_const _).add (((by fun_prop : AnalyticAt ℂ (fun x : ℂ => x-center n) z).harmonicAt_log_norm
      (sub_ne_zero.mpr hz)).const_smul)
  have hd : ContDiffAt ℝ 2 (fun x : ℂ => x-center n) z := by fun_prop
  have hq : ContDiffAt ℝ 2 q z := hd.norm_sq ℝ
  have hq' : ContDiffAt ℝ 2 ((1/4:ℝ) • q) z := hq.const_smul (1/4:ℝ)
  have heq : radial n =ᶠ[𝓝 z] H - (1/4:ℝ) • q := by
    filter_upwards [isOpen_ne.mem_nhds hz] with x hx
    simp only [radial,profile,H,q,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) (radii n).2.2.ne']
    ring
  rw [(laplacian_congr_nhds heq).eq_of_nhds,hh.1.laplacian_sub hq',
    laplacian_smul _ hq, hh.2.eq_of_nhds]
  change 0-1/4* (Δ (fun x : ℂ => ‖x-center n‖^2) z) = -1
  rw [norm_laplacian]
  norm_num

private theorem radial_extension (n : ℕ) :
    ∃ U : ℂ → ℝ, ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      ∀ x ∈ cell n, U =ᶠ[𝓝 x] radial n := by
  have ⟨hr,_,hR⟩ := radii n
  let a : ContDiffBump (center n) := ⟨innerRadius n/4,innerRadius n/2,by positivity,by linarith⟩
  let b : ContDiffBump (center n) := ⟨2*outerRadius n,3*outerRadius n,by positivity,by linarith⟩
  let U := (b:ℂ → ℝ) * ((1-(a:ℂ → ℝ))*radial n)
  refine ⟨U, contDiff_iff_contDiffAt.mpr ?_, b.hasCompactSupport.mul_right, ?_⟩
  · intro x
    by_cases hx : x = center n
    · subst x
      apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0:ℝ))
      filter_upwards [a.eventuallyEq_one_of_mem_ball (mem_ball_self a.rIn_pos)] with y hy
      change a y = 1 at hy
      simp [U,hy]
    · exact b.contDiff.contDiffAt.mul ((contDiffAt_const.sub a.contDiff.contDiffAt).mul (radial_smooth n hx))
  · intro x hx
    have hb : x ∈ ball (center n) b.rIn := by
      rw [mem_ball,dist_eq_norm]; change _ < 2*outerRadius n; linarith [hx.2]
    have ha : a.rOut < dist x (center n) := by
      rw [dist_eq_norm]; change innerRadius n/2 < _; linarith [hx.1]
    have haN : ∀ᶠ y in 𝓝 x, a.rOut < dist y (center n) :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds ha
    filter_upwards [b.eventuallyEq_one_of_mem_ball hb,haN] with y hb' ha'
    change b y = 1 at hb'
    simp [U,hb',a.zero_of_le_dist ha'.le]


open scoped SchwartzMap LineDeriv

private theorem green_integral (S V : 𝓢(ℂ, ℝ)) :
    (∫ x, inner ℝ (gradient (S : ℂ → ℝ) x) (gradient (V : ℂ → ℝ) x)) =
      -(∫ x, Δ (S : ℂ → ℝ) x * V x) := by
  let b := Complex.orthonormalBasisOneI
  have hi (P Q : 𝓢(ℂ, ℝ)) : Integrable (fun x => P x * Q x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) P Q).integrable
  have he (x : ℂ) : inner ℝ (gradient (S : ℂ → ℝ) x) (gradient (V : ℂ → ℝ) x) =
      ∑ i, ∂_{b i} S x * ∂_{b i} V x := by
    rw [← b.sum_inner_mul_inner]
    simp only [inner_gradient_left,inner_gradient_right,SchwartzMap.lineDerivOp_apply_eq_fderiv,
      RCLike.conj_to_real]
  have hl (x : ℂ) : Δ (S : ℂ → ℝ) x * V x = ∑ i, (∂_{b i} (∂_{b i} S) x) * V x := by
    rw [← SchwartzMap.laplacian_apply,SchwartzMap.laplacian_eq_sum b]
    simp [add_mul]
  simp_rw [he,hl]
  rw [integral_finsetSum _ (fun i _ => hi _ _), integral_finsetSum _ (fun i _ => hi _ _)]
  simp_rw [SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume)]
  rw [Finset.sum_neg_distrib]

private theorem radial_weak (n : ℕ) : WeakPoisson volume (cell n) (fun _ => 1) (gradient (radial n)) := by
  intro φ hφ
  obtain ⟨U,hU,hc,he⟩ := radial_extension n
  let S := hc.toSchwartzMap hU
  let V := hφ.2.1.toSchwartzMap hφ.1
  have hg : (∫ x, inner ℝ (gradient U x) (gradient φ x)) =
      -(∫ x, Δ U x * φ x) := green_integral S V
  have ht := test_integrals (G := gradient U) (f := fun x => Δ U x) hφ
  calc
    _ = ∫ x in cell n, inner ℝ (gradient U x) (gradient φ x) := by
      apply setIntegral_congr_fun (cell_open n).measurableSet
      exact fun x hx => by rw [(he x hx).gradient_eq]
    _ = -(∫ x in cell n, Δ U x * φ x) := ht.1.trans (hg.trans (congrArg Neg.neg ht.2.symm))
    _ = _ := by
      rw [← integral_neg]
      apply setIntegral_congr_fun (cell_open n).measurableSet
      intro x hx
      have hz : x ≠ center n := sub_ne_zero.mp (norm_pos_iff.mp ((radii n).1.trans hx.1))
      change -(Δ U x * φ x) = 1*φ x
      rw [(laplacian_congr_nhds (he x hx)).eq_of_nhds,radial_laplacian n hz]
      ring

private theorem counterexample : ¬ (type_of% @OMA.S_mo_499711.main) := by
  intro h
  obtain ⟨u,G,hu,hw,p,hp,hm⟩ := h ℂ volume domain domain_open domain_bounded (fun _ => 1)
    (memLp_top_const _)
  apply no_higher_integral (G := G) _ hp hm
  intro n
  apply unique_gradient (restrict_gradient hu n) (radial_closure n)
  intro φ hφ
  exact (restrict_weak hw n φ hφ).trans (radial_weak n φ hφ).symm

end OMA.PoissonAnnuli

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499711.main) := OMA.PoissonAnnuli.counterexample
