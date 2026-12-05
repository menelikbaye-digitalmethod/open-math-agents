import OMAStatements.S_mo_261457
import Mathlib
open MeasureTheory Set
open scoped ContDiff
 theorem OMA.solution : type_of% @OMA.S_mo_261457.main := by
  let f := fun x : ℝ => Complex.exp (((x^2 : ℝ) : ℂ) * Complex.I)
  have hs : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun x : ℝ => Complex.exp (Complex.ofRealCLM (x^2) * Complex.I))
    fun_prop
  have hn (x : ℝ) : ‖f x‖ = 1 := by simp [f, Complex.norm_exp, -Complex.ofReal_pow]
  refine ⟨f, hs, memLp_top_of_bound hs.continuous.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => (hn x).le), ?_⟩
  intro t ht ha
  let y := (Real.pi - t^2)/(2*t)
  have hy : (y+t)^2 = y^2 + Real.pi := by dsimp [y]; field_simp; ring
  have hf : f (y+t) = -f y := by dsimp only [f]; rw [hy, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hd : ‖f (y+t)-f y‖ = 2 := by rw [hf]; rw [show -f y - f y = -(2 * f y) by ring]; simp [hn]
  let U := {x : ℝ | 1 < ‖f (x+t)-f x‖}
  have ho : IsOpen U := isOpen_lt continuous_const (((hs.continuous.comp (continuous_id.add continuous_const)).sub hs.continuous).norm)
  have hp := ho.measure_pos volume (show U.Nonempty from ⟨y, by change 1 < ‖f (y+t)-f y‖; rw [hd]; norm_num⟩)
  apply hp.ne'
  simpa [U, ae_iff, not_le] using ha
