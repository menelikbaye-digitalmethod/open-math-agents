import OMAStatements.S_mo_20727
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

theorem OMA.solution : type_of% @OMA.S_mo_20727.main := by
  intro Ω _ P _ n hn X a b m t hab ht hm hi hb he
  let Y := fun (i : Fin n) (ω : Ω) => X i ω - m
  have hy : iIndepFun Y P := hi.comp (fun _ x => x - m) (fun _ => measurable_id.sub_const m)
  let c : ℝ≥0 := (‖b-a‖₊ / 2)^2
  have hg (i : Fin n) : HasSubgaussianMGF (Y i) c P := by
    simpa [Y, c, he] using hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (hb i)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hba := sub_pos.mpr hab
  let r := Real.sqrt (2*(n:ℝ))
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r^2 = 2*(n:ℝ) := Real.sq_sqrt (by positivity)
  let e := (n:ℝ)*((b-a)*t/r)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ) hy (fun i _ => hg i) (ε := e) (by dsimp only [e]; positivity)
  trans P.real {ω | e ≤ ∑ i, Y i ω}
  · refine measureReal_mono ?_ (measure_ne_top P _)
    intro ω hw
    change m < (∑ i, X i ω) / n - (b-a)*t/r at hw
    change e ≤ ∑ i, (X i ω - m)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hh := (lt_div_iff₀ hn').mp (show m + (b-a)*t/r < (∑ i, X i ω)/n by linarith)
    dsimp only [e]; linarith
  · apply h.trans
    apply Real.exp_le_exp.mpr
    have hc : (c:ℝ) = ((b-a)/2)^2 := by simp [c, Real.norm_eq_abs, abs_of_pos hba]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, hc]
    dsimp only [e]
    have hd : 0 < 2 * ((n:ℝ) * ((b-a)/2)^2) := by positivity
    apply (div_le_iff₀ hd).2
    field_simp
    rw [hr2]
    ring_nf <;> exact le_rfl
