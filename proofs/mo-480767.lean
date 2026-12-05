import OMAStatements.S_mo_480767
import Mathlib

open OMA.S_mo_480767

theorem OMA.solution : type_of% @OMA.S_mo_480767.main := by
  intro n a
  obtain ⟨s₀, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun s => |signedSum a s|) ⟨fun _ => false, Finset.mem_univ _⟩
  have hmin' (s : Fin n → Bool) := hmin s (Finset.mem_univ s)
  let g (s : Fin n → Bool) := Real.exp (-|signedSum a s| / 2)
  have hg (s : Fin n → Bool) : 0 < g s := Real.exp_pos _
  have hD : 0 < (2 : ℝ)^n := by positivity
  refine ⟨s₀, hmin', div_pos (hg _) hD, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun s _ => (hg s).le) (Finset.mem_univ s₀)) hD.le
  · apply (div_le_iff₀ hD).mpr
    change ∑ s, g s ≤ g s₀ * (2 : ℝ)^n
    calc
      _ ≤ ∑ _s : Fin n → Bool, g s₀ := Finset.sum_le_sum fun s _ =>
        Real.exp_le_exp.mpr (by linarith [hmin' s])
      _ = _ := by simp [Fintype.card_fun, mul_comm]
  · have hne := (hg s₀).ne'
    change g s₀ / (g s₀ / (2 : ℝ)^n) = _
    field_simp
