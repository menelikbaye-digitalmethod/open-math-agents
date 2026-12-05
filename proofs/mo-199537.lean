import OMAStatements.S_mo_199537

open OMA.S_mo_199537
open Polynomial

theorem free_family : Module.Free Parameter (AdjoinRoot familyPolynomial) := by
  have h : familyPolynomial.Monic := by
    unfold familyPolynomial
    exact monic_X_pow_sub_C _ (by decide)
  let _ := h.free_adjoinRoot
  exact Module.Free.trans (S := MvPolynomial ℕ Parameter)

theorem fiber_eq (a : ℤ) :
    fiberPolynomial a = X ^ 2 - C ((1 - MvPolynomial.C a) * MvPolynomial.X 0) := by
  simp [fiberPolynomial, familyPolynomial]

theorem polynomial_zero_fiber :
    Nonempty (AdjoinRoot (fiberPolynomial 0) ≃+* SymmetricFunctionRing) := by
  rw [fiber_eq, map_zero, sub_zero, one_mul]
  let z : SymmetricFunctionRing := MvPolynomial.X 0
  let f : Polynomial SymmetricFunctionRing := X ^ 2 - C z
  change Nonempty (AdjoinRoot f ≃+* SymmetricFunctionRing)
  let coef : SymmetricFunctionRing →+* SymmetricFunctionRing :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i => if i = 0 then z ^ 2 else MvPolynomial.X i)
  have hz : coef z = z ^ 2 := by simp [coef, z]
  have hf : f.eval₂ coef z = 0 := by simp [f, hz]
  let g : AdjoinRoot f →+* SymmetricFunctionRing := AdjoinRoot.lift coef z hf
  let h : SymmetricFunctionRing →+* AdjoinRoot f :=
    MvPolynomial.eval₂Hom (Int.castRingHom _)
      (fun i => if i = 0 then AdjoinRoot.root f else AdjoinRoot.of f (MvPolynomial.X i))
  have hroot : AdjoinRoot.root f ^ 2 = AdjoinRoot.of f z := by
    have hzero := AdjoinRoot.eval₂_root f
    exact sub_eq_zero.mp (by simpa [f] using hzero)
  have hg : g.comp h = RingHom.id SymmetricFunctionRing := by
    apply MvPolynomial.ringHom_ext
    · intro i
      simp [g, h]
    · intro i
      by_cases hi : i = 0
      · subst i
        simp [g, h, z]
      · simp [g, h, coef, hi]
  have hh : h.comp g = RingHom.id (AdjoinRoot f) := by
    apply AdjoinRoot.ringHom_ext
    · apply MvPolynomial.ringHom_ext
      · intro i
        simp [g, h, coef]
      · intro i
        by_cases hi : i = 0
        · subst i
          simpa [g, h, coef, z] using hroot
        · simp [g, h, coef, hi]
    · simp [g, h, z]
  exact ⟨RingEquiv.ofRingHom g h hg hh⟩

theorem nonreduced_one_fiber :
    ¬ Nonempty (AdjoinRoot (fiberPolynomial 1) ≃+* SymmetricFunctionRing) := by
  rw [fiber_eq, map_one, sub_self, zero_mul, map_zero, sub_zero]
  intro ⟨e⟩
  let f : Polynomial SymmetricFunctionRing := X ^ 2
  have hr : AdjoinRoot.root f ≠ 0 := by
    unfold AdjoinRoot.root
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow 2) X_ne_zero
    simp
  have hs : AdjoinRoot.root f ^ 2 = 0 := by
    simpa [f] using AdjoinRoot.eval₂_root f
  have hmap : e (AdjoinRoot.root f) ^ 2 = 0 := by
    rw [← map_pow, hs, map_zero]
  apply hr
  apply e.injective
  rw [map_zero]
  by_contra h
  exact pow_ne_zero 2 h hmap

theorem OMA.solution : type_of% @OMA.S_mo_199537.main := by
  exact ⟨free_family, polynomial_zero_fiber, nonreduced_one_fiber⟩
