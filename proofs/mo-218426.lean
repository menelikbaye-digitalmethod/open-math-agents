import OMAStatements.S_mo_218426
import Mathlib
open OMA.S_mo_218426 ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_218426.main := by
  intro m n x y
  constructor
  · intro k f Θ hf hp θ hθ
    have pos (η) (hη : η ∈ Θ) : 0 < likelihood x y f η := Finset.prod_pos (fun i _ => hp η hη i)
    have logs (η) (hη : η ∈ Θ) : Real.log (likelihood x y f η) = score x y f η := Real.log_prod (fun i _ => (hp η hη i).ne')
    refine ⟨fun u => hf (θ u), ?_, ?_, logs θ hθ, ?_⟩
    · intro z
      exact Finset.prod_nonneg (fun i _ => (hf (θ (x i))).2.1 (z i))
    · unfold likelihood
      rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
      simp only [fun i => (hf (θ (x i))).2.2, Finset.prod_const_one]
    · constructor
      · intro h η hη
        rw [← logs η hη, ← logs θ hθ]
        exact Real.log_le_log (pos η hη) (h η hη)
      · intro h η hη
        apply (Real.log_le_log_iff (pos η hη) (pos θ hθ)).mp
        rw [logs η hη, logs θ hθ]
        exact h η hη
  · intro v hv
    have hp : 0 < (v : ℝ) := hv
    constructor
    · intro b u
      exact integral_gaussianPDFReal_eq_one _ hv.ne'
    have h (b : Fin m → ℝ) : ll x y v b = (n : ℝ) * Real.log (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ - rss x y b / (2 * (v : ℝ)) := by
      unfold ll rss density
      simp only [gaussianPDFReal_def, Real.log_mul (show (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 by positivity) (Real.exp_ne_zero _), Real.log_exp, neg_div, ← sub_eq_add_neg, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine ⟨h, ?_⟩
    intro b
    simp only [h, sub_le_sub_iff_left, div_le_div_iff_of_pos_right (show 0 < 2 * (v : ℝ) by positivity)]
