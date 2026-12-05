import OMAStatements.S_mo_147183
import Mathlib
open OMA.S_mo_147183 MeasureTheory Set Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_147183.main := by
  intro R ε hR he
  have hc : ContinuousAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) 0 := by fun_prop
  obtain ⟨d, hd, hδ⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  let a := d / (2*R)
  have ha : 0 < a := by dsimp [a]; positivity
  let s := Icc (-a) a
  let c := (2*a)⁻¹
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  let g := s.indicator (fun _ : ℝ => c)
  have hg : Integrable g := (integrableOn_const (s := s) (C := c) (by simp [s])).integrable_indicator measurableSet_Icc
  have hmass : ∫ w : ℝ, g w = 1 := by
    simp [g,s,c,integral_indicator measurableSet_Icc, Real.volume_real_Icc, sub_neg_eq_add, ← two_mul, max_eq_left (by linarith : 0 ≤ 2*a)]; field_simp
  have hmassC : (∫ w : ℝ, (g w : ℂ)) = 1 := by rw [integral_complex_ofReal (f := g), hmass]; rfl
  have hnon : ∀ w, 0 ≤ g w := fun w => indicator_nonneg (fun _ _ => hc0) w
  refine ⟨g,hg,hnon,?_,?_,?_⟩
  · intro w; simp [g,s, indicator, Set.mem_Icc, neg_le, and_comm]
  · simpa [ft] using hmassC
  · intro t ht
    have hi : Integrable (fun w : ℝ => (g w : ℂ) * Complex.exp (Complex.I * w * t)) := by
      apply Integrable.mono' hg
      · exact hg.ofReal.aestronglyMeasurable.mul (by fun_prop)
      · filter_upwards with w; simp [Complex.norm_exp,abs_of_nonneg (hnon w)]
    have hgC : Integrable (fun w => (g w : ℂ)) := hg.ofReal
    rw [ft, ← hmassC, ← integral_sub hi hgC]
    apply lt_of_le_of_lt (norm_integral_le_integral_norm _) _
    calc
      _ ≤ ∫ w : ℝ, g w * (ε/2) := by
        apply integral_mono (hi.sub hgC).norm (hg.mul_const _)
        intro w
        by_cases hw : w ∈ s
        · have hab : |w| ≤ a := abs_le.mpr hw
          have hlt : |w*t| < d := calc
            _ = |w| * |t| := abs_mul _ _
            _ ≤ a*R := mul_le_mul hab ht (abs_nonneg _) ha.le
            _ < d := by dsimp [a]; field_simp; linarith
          have hh := hδ (show dist (w*t) 0 < d by simpa [Real.dist_eq] using hlt)
          have hn : ‖Complex.exp (Complex.I * (w : ℂ) * t) - 1‖ ≤ ε/2 := by
            simpa [dist_eq_norm, Complex.ofReal_mul, mul_assoc] using hh.le
          change ‖(g w : ℂ) * Complex.exp (Complex.I * (w : ℂ) * t) - (g w : ℂ)‖ ≤ g w * (ε/2)
          calc
            _ = ‖(g w : ℂ) * (Complex.exp (Complex.I * (w : ℂ) * t) - 1)‖ := by
              congr 1 <;> ring
            _ = g w * ‖Complex.exp (Complex.I * (w : ℂ) * t) - 1‖ := by rw [norm_mul]; simp [abs_of_nonneg (hnon w)]
            _ ≤ _ := mul_le_mul_of_nonneg_left hn (hnon w)
        · have gw : g w = 0 := by simp [g, hw]
          change ‖(g w : ℂ) * Complex.exp (Complex.I * (w : ℂ) * t) - (g w : ℂ)‖ ≤ g w * (ε/2)
          rw [gw]
          simp
      _ < ε := by rw [integral_mul_const, hmass]; nlinarith
