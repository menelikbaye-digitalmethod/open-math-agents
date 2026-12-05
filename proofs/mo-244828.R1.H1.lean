import OMAReductions.R_mo_244828_R1
open OMA.S_mo_244828
open scoped Matrix

private theorem flip_char (x : Bit) : signBit (x+1) = -signBit x := by
  have bits : ∀ y : Bit, y = 0 ∨ y = 1 := by decide
  rcases bits x with rfl | rfl
  · rw [zero_add]
    norm_num [signBit, show (1 : Bit) ≠ 0 by decide]
  · rw [show (1 : Bit) + 1 = 0 by decide]
    norm_num [signBit, show (1 : Bit) ≠ 0 by decide]

private theorem average_character {I : Type} [Fintype I] [DecidableEq I] (v : I → Bit) :
    (if v = 0 then (1 : ℝ) else 0) =
      (∑ b : I → Bit, signBit (dotProduct v b)) / Fintype.card (I → Bit) := by
  classical
  by_cases hv : v = 0
  · simp [hv, signBit]
  · have coordinate : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨j, hj⟩ := coordinate
    have one : v j = 1 := by
      generalize h : v j = a at hj ⊢
      fin_cases a
      · exact False.elim (hj rfl)
      · rfl
    let shift : (I → Bit) ≃ (I → Bit) := Equiv.addRight (Pi.single j 1)
    have flip (b : I → Bit) :
        signBit (dotProduct v (shift b)) = -signBit (dotProduct v b) := by
      change signBit (dotProduct v (b + Pi.single j 1)) = _
      rw [dotProduct_add, dotProduct_single_one, one, flip_char]
    have same := shift.sum_comp (fun b => signBit (dotProduct v b))
    simp_rw [flip] at same
    rw [Finset.sum_neg_distrib] at same
    have total : (∑ b : I → Bit, signBit (dotProduct v b)) = 0 := by linarith
    simp [hv, total]

theorem OMA.solution : OMA.R_mo_244828_R1.H1 := by
  intro t h
  exact average_character (transfer h 0)
