import OMAStatements.S_mo_242870

namespace OMA.S_mo_242870

open Matrix

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

/-- Over each residue field a row with prescribed coefficient 1 at j
can pair nontrivially with the p-th column. -/
private theorem residueRow (A : SpecialLinearGroup ι S) (j p : ι)
    (P : MaximalSpectrum S) :
    ∃ w : ι → S ⧸ P.asIdeal, w j = 1 ∧
      (∑ k, w k * Ideal.Quotient.mk P.asIdeal (A k p)) ≠ 0 := by
  classical
  let q := Ideal.Quotient.mk P.asIdeal
  have hcol : ∃ k, q (A k p) ≠ 0 := by
    by_contra! h
    exact ((SpecialLinearGroup.map q A).transpose.row_ne_zero p) (funext h)
  change ∃ w : ι → S ⧸ P.asIdeal, w j = 1 ∧ (∑ k, w k * q (A k p)) ≠ 0
  by_cases hj : q (A j p) = 0
  · obtain ⟨k, hk⟩ := hcol
    have hkj : k ≠ j := fun h => hk (h ▸ hj)
    refine ⟨Pi.single j 1 + Pi.single k 1, by simp [hkj.symm], ?_⟩
    simpa [Pi.single_apply, add_mul, Finset.sum_add_distrib, ite_mul, hj] using hk
  · refine ⟨Pi.single j 1, by simp, ?_⟩
    simpa [Pi.single_apply, ite_mul] using hj

/-- Chinese remaindering chooses one row operation that works at every maximal ideal. -/
private theorem unitRow (f : R →+* S) (hf : Function.Surjective f)
    [Finite (MaximalSpectrum S)] (A : SpecialLinearGroup ι S) (j p : ι) :
    ∃ c : ι → R, c j = 1 ∧ IsUnit (∑ k, f (c k) * A k p) := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum S)
  choose w hw hw' using residueRow A j p
  have hc (k : ι) : ∃ r : R, ∀ P : MaximalSpectrum S,
      Ideal.Quotient.mk P.asIdeal (f r) = w P k := by
    obtain ⟨s, hs⟩ := Ideal.pi_quotient_surjective
      (I := fun P : MaximalSpectrum S => P.asIdeal)
      (fun _ _ h => MaximalSpectrum.isCoprime_of_ne h) (fun P => w P k)
    obtain ⟨r, rfl⟩ := hf s
    exact ⟨r, hs⟩
  choose c hc using hc
  let d := Function.update c j 1
  have hd (P : MaximalSpectrum S) (k : ι) :
      Ideal.Quotient.mk P.asIdeal (f (d k)) = w P k := by
    by_cases h : k = j
    · subst k
      simp [d, hw]
    · simpa [d, h] using hc k P
  refine ⟨d, by simp [d], ?_⟩
  by_contra hn
  obtain ⟨J, hJ, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
  let P : MaximalSpectrum S := ⟨J, hJ⟩
  have hz := (Ideal.Quotient.eq_zero_iff_mem (I := P.asIdeal)).mpr hmem
  rw [map_sum] at hz
  simp only [map_mul, hd] at hz
  exact hw' P hz

/-- Two determinant-one operations over the source create a pivot equal to 1. -/
private theorem makePivot (f : R →+* S) (hf : Function.Surjective f)
    [Finite (MaximalSpectrum S)] (A : SpecialLinearGroup ι S) (p j : ι) (hpj : p ≠ j) :
    ∃ L : SpecialLinearGroup ι R, (SpecialLinearGroup.map f L * A) p p = 1 := by
  obtain ⟨c, hc, hu⟩ := unitRow f hf A j p
  let B : SpecialLinearGroup ι R := ⟨(1 : Matrix ι ι R).updateRow j c, by
    rw [← cramer_transpose_apply, transpose_one, cramer_one]
    exact hc⟩
  let M := SpecialLinearGroup.map f B * A
  have hentry : M j p = ∑ k, f (c k) * A k p := by
    change ∑ k, f (((1 : Matrix ι ι R).updateRow j c) j k) * A k p = _
    simp
  obtain ⟨u, hu'⟩ : IsUnit (M j p) := hentry ▸ hu
  obtain ⟨t, ht⟩ := hf ((1 - M p p) * (↑u⁻¹ : S))
  let E : SpecialLinearGroup ι R := SpecialLinearGroup.transvection hpj t
  have hE : (SpecialLinearGroup.map f E).1 = Matrix.transvection p j (f t) := by
    change (Matrix.transvection p j t).map f = _
    simp [Matrix.transvection, Matrix.map_add, Matrix.map_one]
  refine ⟨E * B, ?_⟩
  rw [map_mul, mul_assoc]
  change ((SpecialLinearGroup.map f E).1 * M.1) p p = 1
  rw [hE, transvection_mul_apply_same]
  change M p p + f t * M j p = 1
  rw [ht, ← hu', mul_assoc, Units.inv_mul, mul_one]
  abel

/-- With the last diagonal block equal to one, only the Schur complement
needs a determinant-one lift. The two rectangular blocks lift entrywise. -/
private theorem liftBlocks (f : R →+* S) (hf : Function.Surjective f)
    (ih : Function.Surjective (SpecialLinearGroup.map (n := ι) f))
    (U : Matrix ι ι S) (V : Matrix ι (Fin 1) S) (W : Matrix (Fin 1) ι S)
    (h : (fromBlocks U V W 1).det = 1) :
    ∃ L : SpecialLinearGroup (ι ⊕ Fin 1) R,
      (SpecialLinearGroup.map f L).1 = fromBlocks U V W 1 := by
  rw [det_fromBlocks_one₂₂] at h
  obtain ⟨N, hN⟩ := ih ⟨U - V * W, h⟩
  have hN' : N.1.map f = U - V * W := congrArg Subtype.val hN
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  let V' := V.map g
  let W' := W.map g
  have hV : V'.map f = V := Matrix.ext fun i j => hg (V i j)
  have hW : W'.map f = W := Matrix.ext fun i j => hg (W i j)
  let L : SpecialLinearGroup (ι ⊕ Fin 1) R :=
    ⟨fromBlocks (N.1 + V' * W') V' W' 1, by simp [det_fromBlocks_one₂₂]⟩
  refine ⟨L, ?_⟩
  change (fromBlocks (N.1 + V' * W') V' W' 1).map f = _
  rw [fromBlocks_map, Matrix.map_one _ (map_zero f) (map_one f),
    Matrix.map_add _ (map_add f), Matrix.map_mul, hN', hV, hW, sub_add_cancel]

private theorem addIndex (f : R →+* S) (hf : Function.Surjective f)
    [Finite (MaximalSpectrum S)] [Nonempty ι]
    (ih : Function.Surjective (SpecialLinearGroup.map (n := ι) f)) :
    Function.Surjective (SpecialLinearGroup.map (n := ι ⊕ Fin 1) f) := by
  intro A
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨B, hB⟩ := makePivot f hf A (.inr 0) (.inl j) (by simp)
  let M := SpecialLinearGroup.map f B * A
  have hD : M.1.toBlocks₂₂ = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i j
    rw [Matrix.one_apply_eq]
    exact hB
  have hM : fromBlocks M.1.toBlocks₁₁ M.1.toBlocks₁₂ M.1.toBlocks₂₁ 1 = M.1 := by
    rw [← hD, fromBlocks_toBlocks]
  obtain ⟨L, hL⟩ := liftBlocks f hf ih _ _ _ (hM ▸ M.2)
  have hLM : SpecialLinearGroup.map f L = M := Subtype.ext (hL.trans hM)
  refine ⟨B⁻¹ * L, ?_⟩
  rw [map_mul, map_inv, hLM]
  exact inv_mul_cancel_left _ _

private theorem reindexSurjective {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : R →+* S) (e : ι ≃ κ)
    (h : Function.Surjective (SpecialLinearGroup.map (n := ι) f)) :
    Function.Surjective (SpecialLinearGroup.map (n := κ) f) := by
  intro A
  obtain ⟨B, hB⟩ := h ⟨A.1.submatrix e e, (det_submatrix_equiv_self e _).trans A.2⟩
  refine ⟨⟨B.1.submatrix e.symm e.symm, (det_submatrix_equiv_self _ _).trans B.2⟩, ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hij := congrArg (fun X : SpecialLinearGroup ι S => X (e.symm i) (e.symm j)) hB
  change f (B (e.symm i) (e.symm j)) = A (e (e.symm i)) (e (e.symm j)) at hij
  change f (B (e.symm i) (e.symm j)) = A i j
  simpa only [Equiv.apply_symm_apply] using hij

private theorem semilocalSurjective (f : R →+* S) (hf : Function.Surjective f)
    [Finite (MaximalSpectrum S)] (n : ℕ) :
    Function.Surjective (SpecialLinearGroup.map (n := Fin n) f) := by
  induction n with
  | zero => exact fun _ => ⟨1, Subsingleton.elim _ _⟩
  | succ n ih =>
    cases n with
    | zero =>
      change Function.Surjective (SpecialLinearGroup.map (n := Fin 1) f)
      exact fun _ => ⟨1, Subsingleton.elim _ _⟩
    | succ n => exact reindexSurjective f finSumFinEquiv (addIndex f hf ih)

/-- Lying over sends maximal ideals of the quotient injectively, after a choice
of lifts, into the finite set of ideal divisors of the extended ideal. -/
private theorem finiteMaximalQuotient (O : Type*) [CommRing O]
    [IsDedekindDomain O] [Algebra R O] [Algebra.IsIntegral R O]
    (hi : Function.Injective (algebraMap R O)) (I : Ideal R) (hI : I ≠ ⊥) :
    Finite (MaximalSpectrum (R ⧸ I)) := by
  classical
  let f := algebraMap R O
  let q := Ideal.Quotient.mk I
  let J := I.map f
  have hJ : J ≠ 0 := fun h => hI ((Ideal.map_eq_bot_iff_of_injective hi).mp h)
  let := UniqueFactorizationMonoid.fintypeSubtypeDvd J hJ
  have liftIdeal (P : MaximalSpectrum (R ⧸ I)) :
      ∃ D : {Q : Ideal O // Q ∣ J}, D.1.comap f = P.asIdeal.comap q := by
    have hk : RingHom.ker f ≤ P.asIdeal.comap q := by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]
      exact bot_le
    obtain ⟨Q, _, hQ⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (P.asIdeal.comap q) hk
    refine ⟨⟨Q, Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr ?_)⟩, hQ⟩
    rw [hQ]
    exact (Ideal.mk_ker (I := I)).ge.trans (Ideal.ker_le_comap q)
  choose d hd using liftIdeal
  apply Finite.of_injective d
  intro P T he
  apply MaximalSpectrum.ext
  apply Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective
  rw [← hd P, ← hd T, he]

private theorem integralSurjective (O : Type*) [CommRing O]
    [IsDedekindDomain O] [Algebra R O] [Algebra.IsIntegral R O]
    (hi : Function.Injective (algebraMap R O)) (I : Ideal R) (n : ℕ) :
    ReductionSurjective R I n := by
  by_cases hI : I = ⊥
  · subst I
    intro A
    let e := RingEquiv.quotientBot R
    refine ⟨SpecialLinearGroup.map e.toRingHom A, Matrix.SpecialLinearGroup.ext _ _ ?_⟩
    intro i j
    exact e.symm_apply_apply (A i j)
  · have := finiteMaximalQuotient O hi I hI
    exact semilocalSurjective _ Ideal.Quotient.mk_surjective n

end OMA.S_mo_242870

theorem OMA.solution : type_of% @OMA.S_mo_242870.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ I n h
    exact OMA.S_mo_242870.semilocalSurjective _ Ideal.Quotient.mk_surjective n
  · intro R _ _ I n
    exact OMA.S_mo_242870.integralSurjective R Function.injective_id I n
  · intro O _ _ R _ I n
    exact OMA.S_mo_242870.integralSurjective O Subtype.val_injective I n
