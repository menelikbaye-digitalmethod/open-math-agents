import OMAStatements.S_mo_233844

/-!
# Proof of MO 233844

Proves `OMA.S_mo_233844.main` over `ZMod 2`: the two-bit coordinate map `Fin 4 → (Fin 2 → ZMod 2)`
is injective and surjective, `(1, 2)`, `(1, 3)`, and `(2, 3)` are pairwise independent, and no
four distinct vectors in `Fin 4` can be pairwise independent because one of them must be `0`.
-/

private lemma not_indep_zero_left (x : Fin 4) : ¬ OMA.S_mo_233844.independentPair 0 x := by
  intro hx
  have h1 := (hx 1 0 fun i => by fin_cases i <;> simp [OMA.S_mo_233844.vector]).1
  exact absurd h1 (by decide)

private lemma not_indep_zero_right (x : Fin 4) : ¬ OMA.S_mo_233844.independentPair x 0 := by
  intro hx
  have h1 := (hx 0 1 fun i => by fin_cases i <;> simp [OMA.S_mo_233844.vector]).2
  exact absurd h1 (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_233844.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w h
    have h0 := congrArg ZMod.val (h 0)
    have h1 := congrArg ZMod.val (h 1)
    fin_cases v <;> fin_cases w <;>
      simp [OMA.S_mo_233844.vector, ZMod.val_one] at h0 h1 <;> rfl
  · intro x y
    fin_cases x <;> fin_cases y
    · exact ⟨0, by simp [OMA.S_mo_233844.vector], by simp [OMA.S_mo_233844.vector]⟩
    · exact ⟨1, by simp [OMA.S_mo_233844.vector], by simp [OMA.S_mo_233844.vector]⟩
    · exact ⟨2, by simp [OMA.S_mo_233844.vector], by simp [OMA.S_mo_233844.vector]⟩
    · exact ⟨3, by simp [OMA.S_mo_233844.vector], by simp [OMA.S_mo_233844.vector]⟩
  · intro a b h
    have h0 := congrArg ZMod.val (h 0)
    have h1 := congrArg ZMod.val (h 1)
    (fin_cases a <;> fin_cases b <;>
      simp [OMA.S_mo_233844.vector] at h0 h1); exact ⟨rfl, rfl⟩
  · intro a b h
    have h0 := congrArg ZMod.val (h 0)
    have h1 := congrArg ZMod.val (h 1)
    (fin_cases a <;> fin_cases b <;>
      simp [OMA.S_mo_233844.vector] at h0 h1); exact ⟨rfl, rfl⟩
  · intro a b h
    have h0 := congrArg ZMod.val (h 0)
    have h1 := congrArg ZMod.val (h 1)
    (fin_cases a <;> fin_cases b <;>
      simp [OMA.S_mo_233844.vector, ZMod.val_add] at h0 h1); exact ⟨rfl, rfl⟩
  · intro a b c d hab hac had hbc hbd hcd ⟨hab', hac', had', _, _, _⟩
    have hzero : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
      simp only [Fin.ext_iff, Fin.val_zero] at hab hac had hbc hbd hcd ⊢
      omega
    rcases hzero with rfl | rfl | rfl | rfl
    · exact not_indep_zero_left b hab'
    · exact not_indep_zero_right a hab'
    · exact not_indep_zero_right a hac'
    · exact not_indep_zero_right a had'
