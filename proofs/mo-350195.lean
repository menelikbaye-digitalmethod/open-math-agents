import OMAStatements.S_mo_350195
import Mathlib

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_350195.main := by
  refine ⟨(3 / 2 : NNReal), by norm_num, by norm_num, ?_⟩
  intro X _ _ _ s
  constructor
  · rintro ⟨_, h⟩
    refine ⟨fun _ => s, subset_iUnion (fun _ : ℕ => s) 0, ?_⟩
    intro n
    change Measure.hausdorffMeasure ((3 / 2 : NNReal) : ℝ) s < ⊤
    rw [hausdorffMeasure_of_dimH_lt h]
    exact ENNReal.zero_lt_top
  · rintro ⟨h, _⟩ ⟨t, ht, hf⟩
    apply (not_le_of_gt h)
    calc
      dimH s ≤ dimH (⋃ n, t n) := dimH_mono ht
      _ ≤ ((3 / 2 : NNReal) : ENNReal) := by
        rw [dimH_iUnion]
        apply iSup_le
        intro n
        exact dimH_le_of_hausdorffMeasure_ne_top (hf n).ne
