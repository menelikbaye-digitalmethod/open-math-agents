import OMAStatements.S_mo_369340
import Mathlib
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_369340.main := by
  constructor
  · intro M _ μ C lap G sq green prod gram s p h hs hp hh hi
    obtain ⟨i1,j1,e1⟩ := green h h hh hh
    obtain ⟨i2,j2,e2⟩ := green _ p (sq h hh) hp
    let q := fun x => h x ^ 2
    change Integrable (G q p) μ at j2
    have eqn : (∫ x, h x * (-s^2 * lap h x + (G p p x - s * lap p x) * h x) ∂μ) = ∫ x, s^2 * G h h x + s * G q p x + h x^2 * G p p x ∂μ := by
      calc
        _ = ∫ x, (-s^2) * (h x * lap h x) + (-s) * (h x ^ 2 * lap p x) + h x^2 * G p p x ∂μ := integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
        _ = _ := by
          rw [integral_add (f := fun x => -s^2 * (h x * lap h x) + -s * (h x^2 * lap p x)) ((i1.const_mul _).add (i2.const_mul _)) hi, integral_add (i1.const_mul _) (i2.const_mul _), integral_add (f := fun x => s^2 * G h h x + s * G q p x) ((j1.const_mul _).add (j2.const_mul _)) hi, integral_add (j1.const_mul _) (j2.const_mul _)]
          simp only [integral_const_mul, e1, e2, q]; ring
    rw [eqn]; apply integral_nonneg; intro x
    dsimp [q]; rw [prod h p x hh hp]; nlinarith only [gram h p x s (h x) hh hp]
  · intro s L l h hs hL hl hh per pd hn ode
    have hd : ContDiff ℝ 1 (deriv h) := ContDiff.deriv' (n := 1) hh
    have dh := hh.differentiable (by norm_num)
    have dd := hd.differentiable (by norm_num)
    obtain ⟨z,hz,hne⟩ := hn
    obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc 0 L).Nonempty from ⟨z,hz⟩) hh.continuous.norm.continuousOn
    obtain ⟨b,hb,eb⟩ := exists_deriv_eq_zero hL hh.continuous.continuousOn per.symm
    obtain ⟨c,hc,ec⟩ := exists_deriv_eq_zero hL hd.continuous.continuousOn pd.symm
    have hc0 : h c = 0 := by have e := ode c ⟨hc.1.le,hc.2.le⟩; rw [ec,mul_zero] at e; exact (mul_eq_zero.mp e.symm).resolve_left hl.ne'
    have bound (f : ℝ → ℝ) (df : Differentiable ℝ f) (K : ℝ) (hK : 0 ≤ K) (B : ∀ x ∈ Icc 0 L, ‖deriv f x‖ ≤ K) (x y : ℝ) (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) : ‖f x - f y‖ ≤ K * L := by
      have H := (convex_Icc 0 L).norm_image_sub_le_of_norm_deriv_le (fun x _ => df x) B hy hx
      have H2 : ‖x-y‖ ≤ L := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
      exact H.trans (mul_le_mul_of_nonneg_left H2 hK)
    let K := l / s^2 * ‖h a‖
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have B (x) (hx : x ∈ Icc 0 L) : ‖deriv (deriv h) x‖ ≤ K := by
      have e : deriv (deriv h) x = -(l/s^2) * h x := by field_simp; nlinarith [ode x hx]
      rw [e,norm_mul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ l/s^2)]
      exact mul_le_mul_of_nonneg_left (hmax hx) (by positivity)
    have H := bound h dh (K*L) (by positivity) (fun x hx => by simpa [eb] using bound (deriv h) dd K hK B x b hx ⟨hb.1.le,hb.2.le⟩) a c ha ⟨hc.1.le,hc.2.le⟩
    rw [hc0,sub_zero] at H
    have pos : 0 < ‖h a‖ := lt_of_lt_of_le (norm_pos_iff.mpr hne) (hmax hz)
    rw [Real.norm_eq_abs] at pos
    dsimp [K] at H; field_simp at H ⊢; by_contra! bad; nlinarith [mul_pos (sub_pos.mpr bad) pos]
