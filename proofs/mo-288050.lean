import OMAStatements.S_mo_288050
import Mathlib
open MeasureTheory Filter Topology Set OMA.S_mo_288050
private lemma slice (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (y : ℝ) :
    (∫ x : ℝ, deriv (fun t => t*f (t,y) + (1/2)*deriv (fun s => f (s,y)) t) x) = 0 := by
  let g := fun t : ℝ => f (t,y)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_id.prodMk contDiff_const)
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro (hc.image continuous_fst)
    intro x hx
    by_contra hn
    exact hx ⟨(x,y), subset_tsupport f hn, rfl⟩
  let h := fun t : ℝ => t*g t + (1/2)*deriv g t
  have hd : ContDiff ℝ 1 h := (contDiff_id.mul (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).add (contDiff_const.mul (ContDiff.deriv' hg))
  have hh : HasCompactSupport h := HasCompactSupport.add (hgc.mul_left (f := id)) (hgc.deriv.mul_left (f := fun _ => (1/2 : ℝ)))
  change (∫ x, deriv h x) = 0
  rw [← integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic (hd.continuous_deriv (by norm_num) |>.integrable_of_hasCompactSupport hh.deriv), compl_Iic, hh.integral_Iic_deriv_eq hd, hh.integral_Ioi_deriv_eq hd, add_neg_cancel]
theorem OMA.solution : type_of% @OMA.S_mo_288050.main := by
  intro a b f hf hc
  simp only [adj, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_self, zero_add, sub_zero, mul_one, one_pow]
  rw [slice f hf hc, slice f hf hc]
  ring
