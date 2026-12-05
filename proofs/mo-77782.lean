import OMAStatements.S_mo_77782

open OMA.S_mo_77782

private lemma whole_heredity (R : Type*) [Ring R] [IsSemisimpleRing R] :
    Heredity (⊤ : Ideal R) := by
  refine ⟨inferInstance, Ideal.top_mul _, ?_, ?_⟩
  · exact Module.Projective.of_equiv' (Submodule.topEquiv (R := R) (M := R)).symm
  · rw [IsSemisimpleRing.jacobson_eq_bot, Ideal.top_mul, Ideal.bot_mul]

private lemma top_layer (R : Type*) [Ring R] [IsSemiprimaryRing R] (I J : Ideal R)
    [J.IsTwoSided] (hi : I = ⊤) (hj : J = Ring.jacobson R) : Layer I J := by
  subst I
  subst J
  left
  rw [Ideal.map_top]
  exact whole_heredity _

theorem OMA.solution : type_of% @OMA.S_mo_77782.main := by
  intro k A _ _ _ _
  classical
  letI : IsArtinianRing A := IsArtinianRing.of_finite k A
  let J := Ring.jacobson A
  have hnil : ∃ n : ℕ, J ^ n = ⊥ := IsSemiprimaryRing.isNilpotent
  let n := Nat.find hnil
  have hn : J ^ n = ⊥ := Nat.find_spec hnil
  refine ⟨n, fun i => J ^ i, fun i => inferInstance, ?_, hn, ?_⟩
  · change J ^ 0 = ⊤
    rw [Submodule.pow_zero, Ideal.one_eq_top]
  intro i hi
  change J ^ (i+1) < J ^ i ∧ Layer (J ^ i) (J ^ (i+1))
  have hl : J ^ (i+1) ≤ J ^ i := Ideal.pow_le_pow_right (by omega)
  refine ⟨lt_of_le_of_ne hl ?_, ?_⟩
  · intro he
    have stable (t : ℕ) : J ^ (i+t) = J ^ i := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.add_succ, Submodule.pow_succ, ih, ← Submodule.pow_succ, he]
    have hz : J ^ i = ⊥ := by
      rw [← stable (n-i), Nat.add_sub_of_le (by omega : i ≤ n), hn]
    exact (Nat.find_min hnil hi) hz
  · cases i with
    | zero =>
      apply top_layer
      · rw [Submodule.pow_zero, Ideal.one_eq_top]
      · exact Submodule.pow_one _
    | succ i =>
      right
      rw [← Ideal.IsTwoSided.pow_add]
      exact Ideal.pow_le_pow_right (by omega)
