import OMAStatements.S_mo_440501
import Mathlib
open OMA.S_mo_440501
theorem OMA.solution : type_of% @OMA.S_mo_440501.main := by
  intro V _ _ _ d A θ hd hθ
  unfold GITStable PhaseStable
  simp only [OMA.S_mo_440501.slope, hθ, Int.cast_zero, zero_div]
  constructor <;> intro h U hU hp hlt
  · exact div_neg_of_neg_of_pos (by exact_mod_cast h U hU hp hlt) (by exact_mod_cast hp)
  · have hh := h U hU hp hlt
    have hp' : (0 : ℝ) < mass (dims U) := by exact_mod_cast hp
    have hn := (div_lt_iff₀ hp').mp hh
    simpa using hn
