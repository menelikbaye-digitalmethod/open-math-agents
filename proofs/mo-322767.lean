import OMAStatements.S_mo_322767
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_322767.main := by
  intro Ω m P inst A p hp hA hind hprob
  let w (n : ℕ) : ℝ≥0 := ⟨((n + 1 : ℕ) : ℝ) ^ (-p), Real.rpow_nonneg (by positivity) _⟩
  have hw (n : ℕ) : P (A n) = (w n : ℝ≥0∞) := by rw [hprob, ENNReal.coe_nnreal_eq]; rfl
  have hc : (∑' n, P (A n)) ≠ ⊤ ↔ 1 < p := by
    simp only [hw, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    refine (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-p)) 1).trans ?_
    rw [Real.summable_nat_rpow]
    constructor <;> intro h <;> linarith
  have he : {ω | ∀ N : ℕ, ∃ n ≥ N, ω ∈ A n} = limsup A atTop := by
    ext ω
    simp [Filter.limsup_eq_iInf_iSup_of_nat]
  rw [he]
  split_ifs with h
  · apply measure_limsup_eq_one hA hind
    by_contra hn
    exact (not_lt_of_ge h) (hc.mp hn)
  · exact measure_limsup_atTop_eq_zero (hc.mpr (lt_of_not_ge h))
