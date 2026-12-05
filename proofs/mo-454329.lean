import OMAStatements.S_mo_454329

open OMA.S_mo_454329

theorem OMA.solution : type_of% @OMA.S_mo_454329.main := by
  have hneg1 : -(1 : ZMod 2) = 1 := by decide
  have hpar0 : ∀ i : Fin 3, parity 0 i = 0 := by decide
  have hpar_add : ∀ (k l : Label) (i : Fin 3), parity l i + parity k i = parity (k + l) i := by decide
  have hsign_mul : ∀ (k l : Label) (i : Fin 3), signs k i * signs l i = signs (k + l) i := by decide
  have hsign_sq : ∀ (k : Label) (i : Fin 3), signs k i * signs k i = 1 := by decide
  have hsign_pm : ∀ (k : Label) (i : Fin 3), signs k i = 1 ∨ signs k i = -1 := by decide
  have hsign_mod : ∀ (k : Label) (i : Fin 3), (signs k i : ZMod 2) = 1 := fun k i => by
    rcases hsign_pm k i with h | h
    · simp [h]
    · simp [h, hneg1]
  have hsign0 : ∀ i : Fin 3, signs 0 i = 1 := by decide
  have hret : ∀ k : Label, k ≠ 0 → ∃ i : Fin 3, signs k i = 1 ∧ parity k i = 1 := by decide
  refine ⟨fun k => ⟨fun i => ((parity k i).val : ℤ), fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]⟩,
    ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [admissible, hpar0, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
  · intro k l u v hu hv
    refine ⟨fun i => by simp [composeTranslation, hsign_mod, hu i, hv i, hpar_add], ?_⟩
    ext x i
    dsimp only [Function.comp_apply, act, composeTranslation]
    linear_combination x i * hsign_mul k l i
  · intro k u hu
    refine ⟨fun i => by simp [inverseTranslation, hsign_mod, hu i], ?_, ?_⟩
    · ext x i; dsimp only [Function.comp_apply, act, inverseTranslation, id_eq]
      linear_combination (x i - u i) * hsign_sq k i
    · ext x i; dsimp only [Function.comp_apply, act, inverseTranslation, id_eq]
      linear_combination x i * hsign_sq k i
  · have hiter : ∀ k u i, signs k i = 1 → ∀ n : ℕ, (act k u)^[n] 0 i = n * u i := by
      intro k u i hs n
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply']; simp [act, hs, ih]; ring
    intro k u hu hne n hn h0
    have ⟨i, hs, hui⟩ : ∃ i, signs k i = 1 ∧ u i ≠ 0 := by
      by_cases hk : k = 0
      · subst hk
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (hne.resolve_left (not_not.mpr rfl))
        exact ⟨i, hsign0 i, hi⟩
      · obtain ⟨i, hs, hp⟩ := hret k hk
        refine ⟨i, hs, fun h => ?_⟩
        have h' := hu i; rw [h, hp, Int.cast_zero] at h'; exact zero_ne_one h'
    have hi := congrFun h0 i
    rw [hiter k u i hs n, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.elim (Nat.cast_ne_zero.mpr hn.ne') hui
