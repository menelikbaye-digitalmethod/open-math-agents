import OMAStatements.S_mo_449460
import Mathlib
open MeasureTheory OMA.S_mo_449460
 theorem OMA.solution : type_of% @OMA.S_mo_449460.main := by
  intro f g hf hg
  let G := fun z : ℝ => ∫ y in (0 : ℝ)..z, g y
  have hG (z : ℝ) : HasDerivAt G (g z) z := intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _) (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  let A := fun z => f z + G z
  let B := fun z => f z - G z
  let a := fun z => deriv f z + g z
  let b := fun z => deriv f z - g z
  have hA (z) : HasDerivAt A (a z) z := ((hf.differentiable (by norm_num) z).hasDerivAt).add (hG z)
  have hB (z) : HasDerivAt B (b z) z := ((hf.differentiable (by norm_num) z).hasDerivAt).sub (hG z)
  have hdf : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (by simpa only [one_add_one_eq_two] using hf)
  have ha : Differentiable ℝ a := (hdf.differentiable (by norm_num)).add (hg.differentiable (by norm_num))
  have hb : Differentiable ℝ b := (hdf.differentiable (by norm_num)).sub (hg.differentiable (by norm_num))
  have W (t x) : wave f g t x = (A (x+t) + B (x-t))/2 := by
    unfold wave rays
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp [rightRay,leftRay,A,B,G,sub_eq_add_neg]
  have T (t x : ℝ) : deriv (fun r => wave f g r x) t = (a (x+t) - b (x-t))/2 := by
    simp_rw [W]
    convert ((((hA _).comp t ((hasDerivAt_id t).const_add x)).add ((hB _).comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t)))).div_const 2).deriv using 1 <;> simp [Function.comp_def] <;> ring
  have X (t x : ℝ) : deriv (wave f g t) x = (a (x+t) + b (x-t))/2 := by
    change deriv (fun y => wave f g t y) x = _
    simp_rw [W]
    convert ((((hA _).comp x ((hasDerivAt_id x).add_const t)).add ((hB _).comp x ((hasDerivAt_id x).sub_const t))).div_const 2).deriv using 1 <;> simp [Function.comp_def]
  constructor
  · intro x
    rw [W,T]; simp [A,B,a,b]
  · intro t x
    simp_rw [T]
    rw [show deriv (wave f g t) = _ from funext (X t)]
    have h₁ := ((((ha _).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)).sub ((hb _).hasDerivAt.comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t)))).div_const 2).deriv
    have h₂ := ((((ha _).hasDerivAt.comp x ((hasDerivAt_id x).add_const t)).add ((hb _).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t))).div_const 2).deriv
    simp [Function.comp_def] at h₁ h₂
    simpa [sub_eq_add_neg] using h₁.trans h₂.symm
