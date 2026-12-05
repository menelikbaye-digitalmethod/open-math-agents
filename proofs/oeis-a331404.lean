import OMAStatements.S_oeis_a331404
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall

/-! # A second-derivative obstruction for the proposed inverse in OEIS A331404

The recurrence gives a(0)=a(1)=1 and a(2)=−1. The second derivative of
the proposed inverse would be +1. The argument uses analytic germs on the
complex plane with the principal logarithm near 1.
-/

namespace OMA.S_oeis_a331404
open Finset Filter
open scoped Topology
noncomputable section

theorem first_values : a 0=1 ∧ a 1=1 ∧ a 2= -1 := by
  decide +kernel

private theorem derivative_h {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt h (1 - (-(z^2)⁻¹) - z⁻¹) z :=
  ((hasDerivAt_id z).sub (hasDerivAt_inv (Complex.slitPlane_ne_zero hz))).sub
    (Complex.hasDerivAt_log hz)

private theorem second_h : iteratedDeriv 2 h 1 = -1 := by
  have he : deriv h =ᶠ[𝓝 (1:ℂ)] (fun z : ℂ => 1- (-(z^2)⁻¹) - z⁻¹) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane] with z hz
    exact (derivative_h hz).deriv
  have hd := ((hasDerivAt_const (1:ℂ) (1:ℂ)).sub
    (((hasDerivAt_id (1:ℂ)).pow 2).inv (by norm_num)).neg).sub (hasDerivAt_inv (by norm_num : (1:ℂ)≠0))
  rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  change deriv (fun z : ℂ => 1 - (-(z^2)⁻¹) - z⁻¹) 1 = -1
  exact hd.deriv.trans (by norm_num)

theorem egf_derivatives {F : ℂ → ℂ} (hF : HasFPowerSeriesAt F series 0) (n : ℕ) :
    iteratedDeriv n F 0 = (a n : ℂ) := by
  have h := hF.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hF
  have ht := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) h
  simp only [series,FormalMultilinearSeries.coeff_ofScalars] at ht
  exact (div_left_inj' (by exact_mod_cast n.factorial_ne_zero)).mp ht

/-- The right-inverse identity already fails as an equality of complex germs at zero. -/
theorem no_right_inverse {F : ℂ → ℂ} (hF : HasFPowerSeriesAt F series 0) :
    ¬ h ∘ F =ᶠ[𝓝 0] id := by
  intro hinv
  obtain ⟨ha0,ha1,ha2⟩ := first_values
  have h0 : F 0=1 := by simpa [ha0] using egf_derivatives hF 0
  have h1 : deriv F 0=1 := by simpa [ha1] using egf_derivatives hF 1
  have h2 : iteratedDeriv 2 F 0= -1 := by simpa [ha2] using egf_derivatives hF 2
  have ch : ContDiffAt ℂ 2 h (F 0) := by
    rw [h0]
    exact (contDiffAt_id.sub (contDiffAt_id.inv (by norm_num))).sub
      (Complex.contDiffAt_log Complex.one_mem_slitPlane)
  have eq := (hinv.iteratedDeriv 2).eq_of_nhds
  rw [iteratedDeriv_comp_two ch (hF.analyticAt.contDiffAt),h0,h1,h2,second_h,
      (derivative_h Complex.one_mem_slitPlane).deriv] at eq
  norm_num [iteratedDeriv_id] at eq

/-- The conjectured two-sided inverse and convergence-radius assertion, verbatim
at the level of analytic germs and the radius of the exponential series. -/
def conjecture : Prop :=
    (∃ F : ℂ → ℂ, HasFPowerSeriesAt F series 0 ∧
      h ∘ F =ᶠ[𝓝 0] id ∧ F ∘ h =ᶠ[𝓝 1] id) ∧
    series.radius = ENNReal.ofReal (Real.sqrt 3-Real.pi/3)

theorem disproof : ¬ conjecture := by
  rintro ⟨⟨F,hF,hr,_⟩,_⟩
  exact no_right_inverse hF hr

end
end OMA.S_oeis_a331404

/-! # The schlicht strip for twice the hyperbolic sine minus the identity -/

namespace OMA.S_oeis_a331404
open Set Filter Complex
open scoped Topology
noncomputable section

def theta : ℝ := Real.pi/3
def R : ℝ := Real.sqrt 3-theta
def G (w : ℂ) := 2*Complex.sinh w-w
def H (w : ℂ) := 2*Complex.cosh w-1
def strip : Set ℂ := {w | |w.im|<theta}

theorem theta_pos : 0<theta := by dsimp [theta]; positivity
theorem R_pos : 0<R := by
  have h : (4:ℝ)/3 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  dsimp [R,theta]; linarith [Real.pi_lt_four]
theorem R_lt_two : R<2 := by
  have h : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  dsimp [R]; linarith [theta_pos]

theorem G_strict (w : ℂ) : HasStrictDerivAt G (H w) w :=
  ((Complex.hasStrictDerivAt_sinh w).const_mul 2).sub (hasStrictDerivAt_id w)

theorem G_continuous : Continuous G := continuous_iff_continuousAt.mpr fun x => (G_strict x).hasDerivAt.continuousAt

theorem G_neg (w : ℂ) : G (-w) = -G w := by simp [G];ring

private theorem split_arg (w : ℂ) :
    Complex.sinh w = (Real.sinh w.re*Real.cos w.im : ℝ) +
      (Real.cosh w.re*Real.sin w.im : ℝ)*I ∧
    Complex.cosh w = (Real.cosh w.re*Real.cos w.im : ℝ) +
      (Real.sinh w.re*Real.sin w.im : ℝ)*I := by
  have dec := Complex.re_add_im w
  constructor
  · conv_lhs => rw [← dec,Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I]
    push_cast
    ring
  · conv_lhs => rw [← dec,Complex.cosh_add,Complex.sinh_mul_I,Complex.cosh_mul_I]
    push_cast
    ring

theorem G_re (w : ℂ) : (G w).re=2*Real.sinh w.re*Real.cos w.im-w.re := by
  rw [G,(split_arg w).1]
  simp [Complex.mul_re,Complex.sinh_ofReal_re,Complex.cos_ofReal_re];ring

theorem G_im (w : ℂ) : (G w).im=2*Real.cosh w.re*Real.sin w.im-w.im := by
  rw [G,(split_arg w).1]
  simp [Complex.mul_im,Complex.sin_ofReal_re];ring

theorem H_re (w : ℂ) : (H w).re=2*Real.cosh w.re*Real.cos w.im-1 := by
  rw [H,(split_arg w).2]
  simp [Complex.mul_re,Complex.sinh_ofReal_re,Complex.cos_ofReal_re];ring

theorem cos_bound {y : ℝ} (hy : |y|≤theta) : 1/2 ≤ Real.cos y := by
  rw [← Real.cos_abs,← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hy

theorem positive_real_derivative {w : ℂ} (hw : w ∈ strip) : 0<(H w).re := by
  have h : 1/2<Real.cos w.im := by
    rw [← Real.cos_abs,← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hw
  rw [H_re]
  nlinarith [Real.one_le_cosh w.re,mul_nonneg
    (sub_nonneg.mpr (Real.one_le_cosh w.re)) (show 0≤Real.cos w.im by linarith)]

theorem strip_open : IsOpen strip :=
  isOpen_lt (Complex.continuous_im.abs) continuous_const

theorem strip_convex : Convex ℝ strip := by
  have he : strip = (Complex.imLm : ℂ →ₗ[ℝ] ℝ) ⁻¹' Ioo (-theta) theta := by
    ext w
    change |w.im|<theta ↔ -theta<w.im ∧ w.im<theta
    exact abs_lt
  rw [he]
  exact (convex_Ioo (-theta) theta : Convex ℝ (Ioo (-theta) theta)).linear_preimage _

/-- The real part of the normalized secant has strictly positive derivative
along every nondegenerate line segment in the strip. -/
theorem G_injective : Set.InjOn G strip := by
  intro v hv w hw heq
  by_contra hne
  let d := w-v
  have hd : d≠0 := sub_ne_zero.mpr (Ne.symm hne)
  let P := fun t : ℂ => (G (v+t*d)-G v)/d
  let p := fun t : ℝ => (P t).re
  have diff (t : ℝ) : HasDerivAt p (H (v+(t:ℂ)*d)).re t := by
    have h := (((G_strict (v+(t:ℂ)*d)).hasDerivAt.comp (t:ℂ)
      (((hasDerivAt_id (t:ℂ)).mul_const d).const_add v)).sub_const (G v)).div_const d
    simpa only [p,P,Function.comp_apply,id_eq,one_mul,mul_div_cancel_right₀ _ hd] using h.real_of_complex
  have mono : StrictMonoOn p (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · exact fun t _ => (diff t).continuousAt.continuousWithinAt
    · intro t ht
      rw [(diff t).deriv]
      have ht' := interior_subset ht
      exact positive_real_derivative (strip_convex.add_smul_sub_mem hv hw ht')
  have hh := mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp [p,P,d,heq] at hh

end
end OMA.S_oeis_a331404

/-! # Analytic inverse of twice the hyperbolic sine minus the identity

On the horizontal sides of a rectangle of half-height π/3, the imaginary
part of G has magnitude at least R. Its vertical sides lie beyond the same
disk. Compactness and the local inverse theorem therefore put the entire
disk of radius R inside the image of the open strip.
-/

namespace OMA.S_oeis_a331404
open Set Filter Complex Metric
open scoped Topology
noncomputable section

private def rectangle : Set ℂ := {w | |w.re|≤3 ∧ |w.im|≤theta}
private def inside : Set ℂ := {w | |w.re|<3 ∧ |w.im|<theta}

private theorem compact_rectangle : IsCompact rectangle := by
  apply (isCompact_closedBall 0 (3+theta : ℝ)).of_isClosed_subset
  · exact (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  · intro w hw
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add hw.1 hw.2)

private theorem horizontal {w : ℂ} (hw : w.im=theta) : R≤‖G w‖ := by
  apply le_trans _ (Complex.im_le_norm (G w))
  rw [G_im,hw]
  have hs : Real.sin theta=Real.sqrt 3/2 := Real.sin_pi_div_three
  rw [hs,R]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh w.re)) (Real.sqrt_nonneg 3)]

private theorem vertical {w : ℂ} (hw : w.re=3) (hy : |w.im|≤theta) : R≤‖G w‖ := by
  apply le_trans _ (Complex.re_le_norm (G w))
  rw [G_re,hw]
  have hs : 7≤Real.sinh 3 := by
    have h := Real.sinh_three_mul 1
    rw [mul_one] at h
    have h1 := Real.self_le_sinh_iff.mpr (show (0:ℝ)≤1 by norm_num)
    have hp : (1:ℝ)≤(Real.sinh 1)^3 := one_le_pow₀ h1
    linarith
  have h := mul_le_mul_of_nonneg_left (cos_bound hy) (show 0≤Real.sinh 3 by linarith)
  nlinarith only [R_lt_two,hs,h]

private theorem nonboundary {w : ℂ} (hw : w∈rectangle) (hg : ‖G w‖<R) : w∈inside := by
  have hneg : ‖G (-w)‖<R := by simpa only [G_neg,norm_neg] using hg
  constructor
  · apply lt_of_le_of_ne hw.1
    intro he
    rcases abs_cases w.re with ⟨hp,_⟩ | ⟨hp,_⟩
    · exact (vertical (hp ▸ he) hw.2).not_gt hg
    · have hr : (-w).re=3 := hp.symm.trans he
      exact (vertical hr (by simpa using hw.2)).not_gt hneg
  · apply lt_of_le_of_ne hw.2
    intro he
    rcases abs_cases w.im with ⟨hp,_⟩ | ⟨hp,_⟩
    · exact (horizontal (hp ▸ he)).not_gt hg
    · have hi : (-w).im=theta := hp.symm.trans he
      exact (horizontal hi).not_gt hneg

private theorem rectangle_mem {w : ℂ} (hw : w∈inside) : rectangle ∈ 𝓝 w := by
  have ho : IsOpen inside := (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  exact mem_of_superset (ho.mem_nhds hw) (fun _ h => ⟨h.1.le,h.2.le⟩)

theorem H_ne {w : ℂ} (hw : w∈strip) : H w ≠ 0 := by
  intro he
  have hp := positive_real_derivative hw
  simp [he] at hp

theorem disk_covered {z : ℂ} (hz : ‖z‖<R) : z∈G '' strip := by
  let D := ball (0:ℂ) R
  let S : Set D := Subtype.val ⁻¹' (G '' rectangle)
  let : PreconnectedSpace D := Subtype.preconnectedSpace isPreconnected_ball
  have hclosed : IsClosed S := (compact_rectangle.image G_continuous).isClosed.preimage continuous_subtype_val
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨w,hw,he⟩
    have hnorm : ‖G w‖<R := by rw [he]; exact mem_ball_zero_iff.mp z.property
    have hin := nonboundary hw hnorm
    have himage : G '' rectangle ∈ 𝓝 (G w) := by
      rw [← (G_strict w).map_nhds_eq (H_ne hin.2)]
      exact image_mem_map (rectangle_mem hin)
    rw [he] at himage
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds himage
  have hzero : (0:ℂ)∈D := by simpa [D,mem_ball_zero_iff] using R_pos
  have nonempty : S.Nonempty := ⟨⟨0,hzero⟩,0,by
    change |(0:ℂ).re|≤3 ∧ |(0:ℂ).im|≤theta
    simp [theta_pos.le], by simp [G]⟩
  have hs := (show IsClopen S from ⟨hclosed,hopen⟩).eq_univ nonempty
  let x : D := ⟨z,by simpa [D,mem_ball_zero_iff] using hz⟩
  have hx : x∈S := hs ▸ Set.mem_univ _
  obtain ⟨w,hw,he⟩ := hx
  exact ⟨w,(nonboundary hw (by simpa only [he] using hz)).2,he⟩

def W : ℂ → ℂ := Function.invFunOn G strip

theorem W_left {w : ℂ} (hw : w ∈ strip) : W (G w)=w :=
  G_injective.leftInvOn_invFunOn hw

theorem W_mem {z : ℂ} (hz : ‖z‖<R) : W z∈strip := Function.invFunOn_mem (disk_covered hz)
theorem W_right {z : ℂ} (hz : ‖z‖<R) : G (W z)=z := Function.invFunOn_eq (disk_covered hz)

theorem W_strict {z : ℂ} (hz : ‖z‖<R) : HasStrictDerivAt W (H (W z))⁻¹ z := by
  have h := (G_strict (W z)).to_local_left_inverse (H_ne (W_mem hz))
    (Filter.mem_of_superset (strip_open.mem_nhds (W_mem hz)) fun _ hw => W_left hw)
  rwa [W_right hz] at h

theorem W_neg {z : ℂ} (hz : ‖z‖<R) : W (-z)= -W z := by
  have h : -W z∈strip := by simpa [strip] using W_mem hz
  have ht := W_left h
  rwa [G_neg,W_right hz] at ht

theorem W_zero : W 0=0 := by
  have h : (0:ℂ)∈strip := by simpa [strip] using theta_pos
  simpa [G] using W_left h

end
end OMA.S_oeis_a331404

/-! # The corrected inverse and its exponential generating function

The inverse is U = exp W. Its derivative V satisfies the functional
equation V(z) = 1 + (U(z)−1)V(−z). Differentiating that equation at zero
recovers precisely the signed binomial recurrence in the OEIS entry.
-/

namespace OMA.S_oeis_a331404
open Set Filter Complex Metric Finset
open scoped Topology
noncomputable section

def U (z : ℂ) := Complex.exp (W z)
def V : ℂ → ℂ := deriv U

theorem U_zero : U 0=1 := by simp [U,W_zero]
theorem U_derivative {z : ℂ} (hz : ‖z‖<R) :
    HasDerivAt U (Complex.exp (W z)/H (W z)) z := by
  rw [div_eq_mul_inv]
  exact (W_strict hz).hasDerivAt.cexp

theorem V_value {z : ℂ} (hz : ‖z‖<R) : V z=Complex.exp (W z)/H (W z) := (U_derivative hz).deriv

theorem V_zero : V 0=1 := by
  rw [V_value (by simpa using R_pos),W_zero,H]
  norm_num

theorem U_analytic : AnalyticOnNhd ℂ U (ball 0 R) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  exact fun z hz => (U_derivative (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

theorem V_analytic : AnalyticOnNhd ℂ V (ball 0 R) := U_analytic.deriv

theorem right_corrected {z : ℂ} (hz : ‖z‖<R) : h (U z)=z := by
  have hs := abs_lt.mp (show |(W z).im|<theta from W_mem hz)
  have logeq := Complex.log_exp (x := W z) (by dsimp [theta] at hs;linarith [Real.pi_pos])
    (by dsimp [theta] at hs;linarith [Real.pi_pos])
  rw [U,h,logeq,← Complex.exp_neg]
  calc
    _ = G (W z) := by unfold G Complex.sinh; ring
    _ = z := W_right hz

theorem left_corrected : U ∘ h =ᶠ[𝓝 1] id := by
  have hl : ContinuousAt Complex.log 1 := (Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt
  have hw : Complex.log (1:ℂ) ∈ strip := by simpa [strip] using theta_pos
  filter_upwards [hl.preimage_mem_nhds (strip_open.mem_nhds hw),
    IsOpen.mem_nhds isOpen_ne (one_ne_zero : (1:ℂ)≠0)] with z hz hn
  have hG : h z=G (Complex.log z) := by simp [h,G,Complex.sinh,Complex.exp_neg,Complex.exp_log hn]; ring
  change Complex.exp (W (h z))=z
  rw [hG,W_left hz,Complex.exp_log hn]

theorem functional_equation {z : ℂ} (hz : ‖z‖<R) :
    V z = 1+(U z-1)*V (-z) := by
  rw [V_value hz,V_value (by simpa using hz : ‖-z‖<R),U,W_neg hz]
  have he : H (-W z)=H (W z) := by simp [H]
  rw [he]
  field_simp [H_ne (W_mem hz)]
  rw [H,Complex.cosh,Complex.exp_neg]
  field_simp
  ring

private theorem D_U_sub (n : ℕ) : iteratedDeriv (n+1) (fun z => U z-1) 0 = iteratedDeriv n V 0 := by
  have he : (fun z => U z-1) = (fun z => (-1:ℂ)+U z) := by ext z;ring
  rw [he,iteratedDeriv_const_add (by omega),iteratedDeriv_succ']
  rfl

/-- Every Taylor derivative of the analytic function V is the corresponding
integer from the defining recurrence. -/
theorem V_derivatives (n : ℕ) : iteratedDeriv n V 0 = (a n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [first_values.1] using V_zero
    | succ n =>
      have h0 : (0:ℂ)∈ball 0 R := mem_ball_self R_pos
      have fEq : V =ᶠ[𝓝 (0:ℂ)] (fun z => 1+(U z-1)*V (-z)) :=
        mem_of_superset (isOpen_ball.mem_nhds h0) fun _ hz => functional_equation (mem_ball_zero_iff.mp hz)
      have eq := (fEq.iteratedDeriv (n+1)).eq_of_nhds
      rw [iteratedDeriv_const_add (by omega)] at eq
      have hleft : ContDiffAt ℂ (n+1 : ℕ) (fun z => U z-1) 0 :=
        (U_analytic 0 h0).contDiffAt.sub contDiffAt_const
      have hright : ContDiffAt ℂ (n+1 : ℕ) (fun z => V (-z)) 0 :=
        ((V_analytic (-(0:ℂ)) (by simpa using h0)).contDiffAt (n := (n+1 : ℕ))).comp 0
          (show ContDiffAt ℂ (n+1 : ℕ) (fun z : ℂ => -z) 0 from contDiffAt_id.neg)
      rw [iteratedDeriv_fun_mul hleft hright,sum_range_succ'] at eq
      simp only [iteratedDeriv_zero,U_zero,sub_self,mul_zero,zero_mul,add_zero] at eq
      rw [eq,a]
      push_cast
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro k _
      have hkn : (k:ℕ)<n+1 := k.isLt
      rw [D_U_sub,iteratedDeriv_comp_neg,neg_zero,smul_eq_mul,
        ih k hkn,ih (n-k) (by omega)]
      ring

theorem V_series : HasFPowerSeriesAt V series 0 := by
  have h := (V_analytic 0 (mem_ball_self R_pos)).hasFPowerSeriesAt
  simpa only [V_derivatives,series] using h

end
end OMA.S_oeis_a331404

/-! # The exact convergence radius for OEIS A331404

Cauchy's theorem on each smaller closed disk gives the lower bound. The
identity H(w)V(G(w)) = exp(w) gives the upper bound at w = iπ/3, where
H vanishes and exp does not.
-/

namespace OMA.S_oeis_a331404
open Set Filter Complex Metric
open scoped Topology NNReal ENNReal ENNReal
noncomputable section

private theorem on_smaller {r : ℝ≥0} (hr : 0<r) (hrR : (r:ℝ)<R) :
    HasFPowerSeriesOnBall V series 0 r := by
  have hd := V_analytic.differentiableOn.mono (Metric.closedBall_subset_ball hrR)
  have hp := hd.hasFPowerSeriesOnBall hr
  rwa [hp.hasFPowerSeriesAt.eq_formalMultilinearSeries V_series] at hp

theorem radius_lower : ENNReal.ofReal R≤series.radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  rcases eq_or_lt_of_le (show 0≤r from bot_le) with h | h
  · subst r
    simp
  · apply (on_smaller h _).r_le
    rwa [← ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_lt_ofReal_iff R_pos] at hr

theorem sum_agrees {z : ℂ} (hz : ‖z‖<R) : series.sum z=V z := by
  obtain ⟨t,hzt,ht⟩ := exists_between hz
  let r : ℝ≥0 := ⟨t,(norm_nonneg z).trans hzt.le⟩
  have hr : 0<r := (norm_nonneg z).trans_lt hzt
  have hp := on_smaller hr ht
  have hz' : z∈eball (0:ℂ) (r:ℝ≥0∞) := by
    rw [Metric.eball_coe,mem_ball_zero_iff]
    exact hzt
  simpa only [zero_add] using (hp.sum hz').symm

private def ordinate (t : ℝ) := 2*Real.sin t-t
private def point (t : ℝ) : ℂ := (t:ℂ)*I

private theorem image_point (t : ℝ) : G (point t)=(ordinate t : ℂ)*I := by
  simp only [point,G,ordinate,Complex.sinh_mul_I,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sin]
  ring

private theorem ordinate_end : ordinate theta=R := by
  dsimp only [ordinate,R]
  rw [show Real.sin theta=Real.sqrt 3/2 from Real.sin_pi_div_three]
  ring

private theorem norm_image (t : ℝ) : ‖G (point t)‖=|ordinate t| := by
  rw [image_point,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

private theorem ordinate_strict : StrictMonoOn ordinate (Icc 0 theta) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · exact ((continuous_const.mul Real.continuous_sin).sub continuous_id).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le (show theta≤Real.pi by dsimp [theta];linarith [Real.pi_pos]) ht.2
    rw [show Real.cos theta = 1/2 from Real.cos_pi_div_three] at hc
    have hd : HasDerivAt ordinate (2*Real.cos t-1) t :=
      ((Real.hasDerivAt_sin t).const_mul 2).sub (hasDerivAt_id t)
    rw [hd.deriv]
    linarith

private theorem point_inside {t : ℝ} (ht : t∈Ioo 0 theta) :
    point t ∈ strip ∧ ‖G (point t)‖<R := by
  have hmem := Ioo_subset_Icc_self ht
  have hi := ordinate_strict hmem (right_mem_Icc.mpr theta_pos.le) ht.2
  have lo := ordinate_strict (left_mem_Icc.mpr theta_pos.le) hmem ht.1
  have ht0 : 0<ordinate t := by simpa [ordinate] using lo
  constructor
  · simpa [strip,point,abs_of_pos ht.1] using ht.2
  · simpa only [norm_image,abs_of_pos ht0,ordinate_end] using hi

theorem radius_upper : series.radius≤ENNReal.ofReal R := by
  by_contra! hlarge
  have hcrit : G (point theta) ∈ eball (0:ℂ) series.radius := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right,norm_image,ordinate_end,abs_of_pos R_pos]
    exact hlarge
  have cont := (series.analyticOnNhd _ hcrit).continuousAt
  have pcont : Continuous point := Complex.continuous_ofReal.mul continuous_const
  have Hcont : Continuous H := (continuous_const.mul Complex.continuous_cosh).sub continuous_const
  have hl : ContinuousAt (fun t => H (point t)*series.sum (G (point t))) theta :=
    (Hcont.comp pcont).continuousAt.mul (cont.comp (f := fun t : ℝ => G (point t)) (G_continuous.comp pcont).continuousAt)
  have hr : ContinuousAt (fun t => Complex.exp (point t)) theta := (Complex.continuous_exp.comp pcont).continuousAt
  have heq : (fun t => H (point t)*series.sum (G (point t))) =ᶠ[𝓝[<] theta]
      (fun t => Complex.exp (point t)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds theta_pos)] with t ht hpos
    have ⟨hs,hg⟩ := point_inside (t := t) ⟨hpos,ht⟩
    rw [sum_agrees hg,V_value hg,W_left hs]
    field_simp [H_ne hs]
  have hh := tendsto_nhds_unique (hl.continuousWithinAt.tendsto.congr' heq) hr.continuousWithinAt.tendsto
  have hzero : H (point theta)=0 := by
    rw [H,point,Complex.cosh_mul_I,← Complex.ofReal_cos,show Real.cos theta=1/2 from Real.cos_pi_div_three]
    norm_num
  change H (point theta)*series.sum (G (point theta))=Complex.exp (point theta) at hh
  rw [hzero,zero_mul] at hh
  exact Complex.exp_ne_zero _ hh.symm

theorem exact_radius : series.radius=ENNReal.ofReal (Real.sqrt 3-Real.pi/3) :=
  le_antisymm radius_upper radius_lower

/-- The proposed inverse claim is false, its stated radius is exact, and the
normalized primitive of the exponential generating function gives the actual
local inverse of h. -/
theorem resolution : (¬ conjecture) ∧
    series.radius=ENNReal.ofReal (Real.sqrt 3-Real.pi/3) ∧
    U 0=1 ∧ HasFPowerSeriesAt (deriv U) series 0 ∧
    h ∘ U =ᶠ[𝓝 0] id ∧ U ∘ h =ᶠ[𝓝 1] id := by
  refine ⟨disproof,exact_radius,U_zero,V_series,?_,left_corrected⟩
  exact mem_of_superset (Metric.ball_mem_nhds 0 R_pos)
    (fun _ hz => right_corrected (mem_ball_zero_iff.mp hz))

end
end OMA.S_oeis_a331404

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a331404.main) :=
  OMA.S_oeis_a331404.resolution.1
