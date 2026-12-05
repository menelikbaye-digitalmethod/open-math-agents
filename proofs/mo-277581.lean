import OMAStatements.S_mo_277581
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277581.main := by
  intro K _ H₀ H₂ _ _ _ _ _ c cup hl
  rcases CharP.exists K with ⟨p, hp⟩
  by_cases h : p = 0
  · subst p
    exact CharP.charP_to_charZero K
  have hz : c (p : ℤ) = 0 := by
    calc
      c (p : ℤ) = c (p • (1 : ℤ)) := by simp
      _ = p • c 1 := map_nsmul _ _ _
      _ = (p : K) • c 1 := (Nat.cast_smul_eq_nsmul K p (c 1)).symm
      _ = 0 := by rw [CharP.cast_eq_zero K p, zero_smul]
  have hi := hl (p : ℤ) (by exact_mod_cast Nat.pos_of_ne_zero h)
  rw [hz, map_zero] at hi
  obtain ⟨x, hx⟩ := exists_ne (0 : H₀)
  exact False.elim (hx (hi (a₁ := x) (a₂ := 0) rfl))
