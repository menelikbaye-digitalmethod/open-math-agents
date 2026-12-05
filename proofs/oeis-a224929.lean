import OMAStatements.S_oeis_a224929

open OMA.S_oeis_a224929

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224929.main) := by
  intro h
  have hd : Nat.digits 10 199 = [9,9,1] := by norm_num
  obtain ⟨earlier, hg⟩ := h 199 (by norm_num) (by decide) (by
    rw [hd]
    simp [allowedDigit])
  rcases earlier with _ | ⟨p, rest⟩
  · exact (by decide : (199 : ℕ) ≠ 2) hg
  rcases rest with _ | ⟨r, tail⟩
  · exact (by decide : (199 : ℕ) ≠ 3) hg.1
  have hf : follows p 199 := hg.2.1.2
  have hs := hf.2.2.2.right_of_append
  rw [hd] at hs
  have h99 : Nat.Prime 99 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hs).2).1
  exact (by norm_num : ¬ Nat.Prime 99) h99
