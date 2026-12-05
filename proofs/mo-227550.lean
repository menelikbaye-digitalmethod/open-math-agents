import OMAStatements.S_mo_227550

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_227550.main := by
  intro G _ _ K a _ _ hinv σ
  let φ := (aeval (R := ℚ) a).toRingHom
  let P : MvPolynomial (Option G) (MvPolynomial G ℚ) :=
    ∏ g, (X none - ∑ i, C (X (g * i)) * X (some i))
  have hP : (P.map φ).map σ.toRingHom = P.map φ :=
    MvPolynomial.ext _ _ fun m => by
      obtain ⟨q, hq⟩ := hinv (P.coeff m) fun h => by
        rw [← AlgHom.coe_toRingHom, ← coeff_map]; congr 1
        simp [P]; exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => by simp [mul_assoc]
      simp [coeff_map, φ, hq]
  let v := Option.elim' (∑ i, C (a i) * X i) (X (R := K))
  have h1 := congrArg (map σ.toRingHom) (show eval₂ C v (P.map φ) = 0 by
    simp [P, φ, v]; exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp))
  rw [map_eval₂, hP] at h1
  simp [P, φ, v, Finset.prod_eq_zero_iff, sub_eq_zero] at h1
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, fun i => by classical simpa [Pi.single_apply] using congrArg (eval (Pi.single i 1)) hg⟩
