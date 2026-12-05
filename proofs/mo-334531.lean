import OMAStatements.S_mo_334531
import Mathlib
open OMA.S_mo_334531 MeasureTheory Set
open scoped ENNReal
private noncomputable def line : ℝ ≃L[ℝ] E 1 := ContinuousLinearEquiv.ofFinrankEq (by simp [E])
private def K (i : ℕ) : Set ℝ := Icc (-((2:ℝ)^(i+1))) (2^(i+1))
private def c (r : ℝ) : Rep (Y := ℝ) volume (0:ℝ) 1 := ⟨fun _ => r, measurable_const, by simp⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334531.main) := by
  intro h
  have hK : (⋃ i, K i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt |x| (show (1:ℝ) < 2 by norm_num)
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    have hle : |x| ≤ (2:ℝ)^(i+1) := by rw [pow_succ]; linarith [abs_nonneg x]
    exact abs_le.mp hle
  obtain ⟨m, m', hm, _⟩ := h ℝ ℝ 1 1 (by decide) (by decide) 0 0 line.toHomeomorph line.toHomeomorph.symm line.map_zero line.symm.map_zero volume K (fun _ => isCompact_Icc) hK 1 le_rfl
  have ht : cost volume K 1 (c 0).val (c 1).val = ⊤ := by
    unfold cost
    have term (i : ℕ) : (1/2 : ℝ≥0∞)^(i+1) * (∫⁻ x in K i, edist ((c 0).val x) ((c 1).val x) ^ (1:ℝ) ∂volume) ^ (1/(1:ℝ)) ≥ 1 := by
      simp [c, K, Real.volume_Icc]
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by norm_num), mul_add, ← mul_pow, show ENNReal.ofReal 2 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      norm_num
    apply top_unique
    calc
      ⊤ = ∑' _ : ℕ, (1 : ℝ≥0∞) := by simp
      _ ≤ _ := ENNReal.tsum_le_tsum term
  exact edist_ne_top _ _ ((hm (c 0) (c 1)).trans ht)
