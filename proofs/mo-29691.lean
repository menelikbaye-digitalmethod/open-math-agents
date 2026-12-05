import OMAStatements.S_mo_29691
import Mathlib

/-!
For A inside I, hat A = A × (I \ A), so its measure is a (1 - a) with a = |A| in [0, 1]
(product measure, and |I \ A| = 1 - a). Since a (1 - a) <= 1/4, the supremum is at most 1/4,
and A = [0, 1/2] gives exactly 1/4.
-/

namespace OMA.Q29691

open MeasureTheory OMA.S_mo_29691

theorem key (A : Set ℝ) (hA : MeasurableSet A) (hs : A ⊆ Set.Icc (0 : ℝ) 1) :
    volume (hatA A) = ENNReal.ofReal ((volume A).toReal * (1 - (volume A).toReal)) ∧
      0 ≤ (volume A).toReal ∧ (volume A).toReal ≤ 1 := by
  have hI : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hle : volume A ≤ 1 := hI ▸ measure_mono hs
  have hfin : volume A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hr1 : (volume A).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hle
    simpa using this
  have hr0 : 0 ≤ (volume A).toReal := ENNReal.toReal_nonneg
  have hset : hatA A = A ×ˢ (Set.Icc (0 : ℝ) 1 \ A) := by
    ext ⟨x, y⟩
    simp only [hatA, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_sdiff]
    constructor
    · rintro ⟨_, h2, h3, h4⟩
      exact ⟨h3, h2, h4⟩
    · rintro ⟨h3, h2, h4⟩
      exact ⟨hs h3, h2, h3, h4⟩
  have hdiff : volume (Set.Icc (0 : ℝ) 1 \ A) = 1 - volume A := by
    rw [measure_sdiff hs hA.nullMeasurableSet hfin, hI]
  refine ⟨?_, hr0, hr1⟩
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, hdiff]
  have ha : volume A = ENNReal.ofReal (volume A).toReal := (ENNReal.ofReal_toReal hfin).symm
  rw [ENNReal.ofReal_mul hr0, ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_one, ← ha]

end OMA.Q29691

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_29691.main := by
  have hq : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [hq]
  unfold OMA.S_mo_29691.lambda1
  apply le_antisymm
  · refine iSup_le fun A => iSup_le fun hA => iSup_le fun hs => ?_
    obtain ⟨h1, h2, h3⟩ := OMA.Q29691.key A hA hs
    rw [h1]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg ((volume A).toReal - 1 / 2)]
  · have hA : MeasurableSet (Set.Icc (0 : ℝ) (1 / 2)) := measurableSet_Icc
    have hs : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc le_rfl (by norm_num)
    refine le_iSup_of_le (Set.Icc (0 : ℝ) (1 / 2)) (le_iSup_of_le hA (le_iSup_of_le hs ?_))
    obtain ⟨h1, _, _⟩ := OMA.Q29691.key _ hA hs
    rw [h1]
    have hv : (volume (Set.Icc (0 : ℝ) (1 / 2))).toReal = 1 / 2 := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hv]
    norm_num
