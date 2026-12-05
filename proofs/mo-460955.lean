import OMAStatements.S_mo_460955
import Mathlib
open Filter
open OMA.S_mo_460955
theorem OMA.solution : type_of% @OMA.S_mo_460955.main := by
  intros
  constructor
  · intro f y T hT
    refine ⟨(fun n => if n = 0 then 1 else 0), (fun _ => f), (fun _ => y), ?_, ?_, ?_, ?_⟩
    · simpa only [apply_ite (fun t : ℝ => ‖t‖), norm_one, norm_zero] using (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable
    · refine ⟨{x | ‖f x‖ < 1}, ?_, ?_⟩
      · exact (isOpen_lt (f.continuous.norm) continuous_const).mem_nhds (by simp)
      · intro n x hx
        exact le_of_lt hx
    · simpa using (Bornology.isVonNBounded_singleton (𝕜 := ℝ) y)
    · intro x
      simpa [hT x, ite_smul] using (hasSum_ite_eq (0 : ℕ) (f x • y))
  · intro T S h
    obtain ⟨a, f, y, ha, hf, hy, hsum⟩ := h
    refine ⟨a, f, (fun n => S (y n)), ha, hf, ?_, ?_⟩
    · rw [show Set.range (fun n => S (y n)) = S '' Set.range y from Set.range_comp S y]
      exact hy.image S
    · intro x
      simpa using S.hasSum (hsum x)
