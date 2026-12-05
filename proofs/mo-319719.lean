import OMAStatements.S_mo_319719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  have hmono : StrictMono (fun k : ℕ => ((k : ℚ) + 1) * harmonic k) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    rw [harmonic_succ]
    have hnn : (0 : ℚ) ≤ harmonic k := by
      unfold harmonic
      exact Finset.sum_nonneg fun i _ => by positivity
    have hpos : (0 : ℚ) < ((k : ℚ) + 1 + 1) * ((k : ℚ) + 1)⁻¹ := by positivity
    have heq : (((k + 1 : ℕ) : ℚ) + 1) * (harmonic k + (((k + 1 : ℕ) : ℚ))⁻¹) =
        ((k : ℚ) + 1) * harmonic k + harmonic k + ((k : ℚ) + 1 + 1) * ((k : ℚ) + 1)⁻¹ := by
      push_cast; ring
    rw [heq]
    linarith
  refine ⟨hmono, fun c n m hn hm => hmono.injective ?_⟩
  have hn' : ((n : ℚ) + 1) * harmonic n = c := by
    rw [hn, mul_div_cancel₀ _ (by positivity)]
  have hm' : ((m : ℚ) + 1) * harmonic m = c := by
    rw [hm, mul_div_cancel₀ _ (by positivity)]
  exact hn'.trans hm'.symm
