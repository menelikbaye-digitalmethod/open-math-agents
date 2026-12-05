import OMAStatements.S_mo_346020
import Mathlib

open Set MeasureTheory OMA.S_mo_346020

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346020.main) := by
  intro h
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ => x 0 ^ 3 - 3 * x 0
  have hf : AnalyticOnNhd ℝ f univ := fun x _ => analyticAt_pi_iff.mpr fun _ => by
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt x
    exact (h0.pow 3).sub (analyticAt_const.mul h0)
  obtain ⟨U, hU, hcard⟩ := h 1 1 f hf
  have hD : Dense U := Measure.dense_of_ae (μ := volume) (p := fun x => x ∈ U) (by rwa [ae_iff])
  have pick (a : ℝ) : ∃ p ∈ U, a < p 0 ∧ p 0 < a + 1 :=
    hD.exists_mem_open (isOpen_Ioo.preimage (continuous_apply 0)) ⟨fun _ => a + 1 / 2, by constructor <;> linarith⟩
  obtain ⟨p, hpU, hp1, hp2⟩ := pick 0
  obtain ⟨q, hqU, hq1, _⟩ := pick 3
  have hq : (AnalyticFibre f q).Subsingleton := fun x hx y hy => by
    suffices ∀ z ∈ AnalyticFibre f q, z = q by rw [this x hx, this y hy]
    intro z hz; ext i; fin_cases i
    have hz0 : (z 0 - q 0) * (z 0 ^ 2 + q 0 * z 0 + q 0 ^ 2 - 3) = 0 := by
      linear_combination (congrFun hz 0 : z 0 ^ 3 - 3 * z 0 = q 0 ^ 3 - 3 * q 0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_right (by nlinarith [sq_nonneg (z 0 + q 0 / 2)]))
  have hp : (AnalyticFibre f p).Nontrivial := by
    let s := Real.sqrt (12 - 3 * p 0 ^ 2)
    have hsq : s ^ 2 = 12 - 3 * p 0 ^ 2 := Real.sq_sqrt (by nlinarith)
    have hs3 : 3 ≤ s := (Real.le_sqrt' (by norm_num)).mpr (by nlinarith)
    refine ⟨p, rfl, fun _ => (-p 0 + s) / 2, funext fun _ => ?_, fun he => by linarith [congrFun he 0]⟩
    change ((-p 0 + s) / 2) ^ 3 - 3 * ((-p 0 + s) / 2) = p 0 ^ 3 - 3 * p 0
    linear_combination ((-p 0 + s - 2 * p 0) / 8) * hsq
  have h1 := Cardinal.mk_le_one_iff_set_subsingleton.mpr hq
  have h2 := Cardinal.one_lt_iff_nontrivial.mpr (Set.nontrivial_coe_sort.mpr hp)
  exact (hcard p hpU q hqU ▸ h2).not_ge h1
