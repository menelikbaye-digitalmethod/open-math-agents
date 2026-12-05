import OMAStatements.S_mo_374689
-- Credit: @rhgndf

noncomputable def OMA.mo374689_chi : DirichletCharacter ℂ 0 :=
  MulChar.ofUnitHom (Units.map ((Int.castRingHom ℂ) : ℤ →* ℂ))

lemma OMA.mo374689_neg_one : OMA.mo374689_chi (-1 : ZMod 0) = -1 := by
  have h := MulChar.ofUnitHom_coe (R := ZMod 0) (R' := ℂ)
    (Units.map ((Int.castRingHom ℂ) : ℤ →* ℂ)) (-1)
  have h2 : ((Units.map ((Int.castRingHom ℂ) : ℤ →* ℂ) (-1) : ℂˣ) : ℂ) = -1 := by simp
  exact h.trans h2

lemma OMA.mo374689_nat (χ : DirichletCharacter ℂ 0) (m : ℕ) :
    χ ((m : ℕ) : ZMod 0) = 0 ∨ χ ((m : ℕ) : ZMod 0) = 1 := by
  by_cases h : IsUnit ((m : ℕ) : ZMod 0)
  · right
    have h' : IsUnit ((m : ℕ) : ℤ) := h
    have hm : m = 1 := by
      rcases Int.isUnit_iff.mp h' with h1 | h1 <;> omega
    subst hm
    simp
  · left
    exact MulChar.map_nonunit χ h

lemma OMA.mo374689_ne_one : OMA.mo374689_chi ≠ 1 := by
  intro he
  have h := OMA.mo374689_neg_one
  rw [he, MulChar.one_apply (isUnit_one.neg)] at h
  norm_num at h

lemma OMA.mo374689_prim : OMA.mo374689_chi.IsPrimitive :=
  (DirichletCharacter.isPrimitive_def _).mpr
    (DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mpr rfl)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374689.main) := by
  intro h
  obtain ⟨n, h0, h1⟩ := h 0 OMA.mo374689_chi OMA.mo374689_prim OMA.mo374689_ne_one
  rcases OMA.mo374689_nat OMA.mo374689_chi (Nat.fib n) with h2 | h2
  · exact h0 h2
  · exact h1 h2
