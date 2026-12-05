import OMAStatements.S_mo_154245
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace OMA.P_mo_154245

open OMA.S_mo_154245

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : (n : ℕ) → Fin (n + 1) → Ω → ℝ} {m c : ℝ}

omit [IsProbabilityMeasure P] in
private theorem rowAverage_memLp (hLp : ∀ n j, MemLp (X n j) 2 P) (n : ℕ) :
    MemLp (rowAverage X n) 2 P :=
  (memLp_finsetSum Finset.univ (fun j _ ↦ hLp n j)).const_mul _

private theorem integral_rowAverage (hLp : ∀ n j, MemLp (X n j) 2 P)
    (hmean : ∀ n j, ∫ ω, X n j ω ∂P = m) (n : ℕ) :
    ∫ ω, rowAverage X n ω ∂P = m := by
  unfold rowAverage
  rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦ (hLp n j).integrable (by norm_num))]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (↑(n + 1) : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private theorem variance_rowAverage (hLp : ∀ n j, MemLp (X n j) 2 P)
    (hindep : iIndepFun (fun ij : Σ n : ℕ, Fin (n + 1) ↦ X ij.1 ij.2) P)
    (hident : ∀ n j, IdentDistrib (X n j) (X n 0) P P)
    (hvariance : ∀ n, variance (X n 0) P = (↑(n + 1) : ℝ) ^ c - 1) (n : ℕ) :
    variance (rowAverage X n) P = ((↑(n + 1) : ℝ) ^ c - 1) / (↑(n + 1) : ℝ) := by
  have hrow : iIndepFun (X n) P := by
    refine hindep.precomp (g := fun j : Fin (n + 1) ↦ (⟨n, j⟩ : Σ i : ℕ, Fin (i + 1))) ?_
    intro i j h
    simpa using h
  have hsum :
      variance (∑ j : Fin (n + 1), X n j) P =
        ∑ j : Fin (n + 1), variance (X n j) P := by
    apply IndepFun.variance_sum (fun j _ ↦ hLp n j)
    intro i _ j _ hij
    exact hrow.indepFun hij
  have happly : (fun ω ↦ ∑ j : Fin (n + 1), X n j ω) = ∑ j : Fin (n + 1), X n j := by
    funext ω
    rw [Finset.sum_apply]
  unfold rowAverage
  rw [variance_const_mul, happly, hsum]
  simp only [(hident n _).variance_eq, hvariance, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn : (↑(n + 1) : ℝ) ≠ 0 := by positivity
  field_simp [hn]

theorem averages_converge (hc : c < 1) (hLp : ∀ n j, MemLp (X n j) 2 P)
    (hindep : iIndepFun (fun ij : Σ n : ℕ, Fin (n + 1) ↦ X ij.1 ij.2) P)
    (hident : ∀ n j, IdentDistrib (X n j) (X n 0) P P)
    (hmean : ∀ n j, ∫ ω, X n j ω ∂P = m)
    (hvariance : ∀ n, variance (X n 0) P = (↑(n + 1) : ℝ) ^ c - 1) :
    TendstoInDistribution (rowAverage X) atTop (fun _ : Ω ↦ m) (fun _ ↦ P) P := by
  have hprob : TendstoInMeasure P (rowAverage X) atTop (fun _ ↦ m) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have hsize : Tendsto (fun n : ℕ ↦ (↑(n + 1) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
    have hpow : Tendsto (fun n : ℕ ↦ (↑(n + 1) : ℝ) ^ (c - 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr hc)).comp hsize
    have hboundLim :
        Tendsto (fun n : ℕ ↦ (↑(n + 1) : ℝ) ^ (c - 1) / ε ^ 2) atTop (𝓝 0) := by
      simpa only [zero_div] using hpow.div_const (ε ^ 2)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) ?_ hboundLim
    intro n
    have hcheb := meas_ge_le_variance_div_sq (rowAverage_memLp hLp n) hε
    rw [integral_rowAverage hLp hmean n] at hcheb
    have hnonneg : 0 ≤ variance (rowAverage X n) P / ε ^ 2 :=
      div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal hnonneg] at hreal
    have hn : (↑(n + 1) : ℝ) ≠ 0 := by positivity
    calc
      P.real {ω | ε ≤ ‖rowAverage X n ω - m‖} ≤ variance (rowAverage X n) P / ε ^ 2 := by
        simpa only [measureReal_def, Real.norm_eq_abs] using hreal
      _ = (((↑(n + 1) : ℝ) ^ c - 1) / (↑(n + 1) : ℝ)) / ε ^ 2 := by
        rw [variance_rowAverage hLp hindep hident hvariance n]
      _ ≤ (↑(n + 1) : ℝ) ^ (c - 1) / ε ^ 2 := by
        rw [Real.rpow_sub_one hn c]
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)) (sq_nonneg _)
  exact hprob.tendstoInDistribution (fun n ↦ (rowAverage_memLp hLp n).aemeasurable)

end OMA.P_mo_154245

theorem OMA.solution : type_of% @OMA.S_mo_154245.main := by
  intro Ω _ P _ X m c _ hc hindep hident _ hLp hmean hvariance
  exact OMA.P_mo_154245.averages_converge hc hLp hindep hident hmean hvariance
