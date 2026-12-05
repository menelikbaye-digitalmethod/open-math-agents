import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# MathOverflow 407034: L^2-convergence of a series of translates

Source: https://mathoverflow.net/questions/407034

Let f in L^2(R) be square-integrable and let (a_n)_{n in Z} in l^2(Z) be
square-summable. Does the symmetric series of translates
sum_{n=-infty}^infty a_n f(. - n) always converge in L^2(R)?
-/

namespace OMA.S_mo_407034

noncomputable def translateLp (n : ℤ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  ((MeasureTheory.Lp.memLp f).comp_measurePreserving
    (MeasureTheory.measurePreserving_sub_right MeasureTheory.volume (n : ℝ))).toLp
    (fun x : ℝ => f (x - (n : ℝ)))

theorem main :
    ∀ (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (a : ℤ → ℝ), Summable (fun n : ℤ => (a n) ^ 2) →
      ∃ g : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ),
        Filter.Tendsto
          (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a n • translateLp n f)
          Filter.atTop (nhds g) := by
  sorry

end OMA.S_mo_407034
