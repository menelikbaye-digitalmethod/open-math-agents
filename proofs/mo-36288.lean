import OMAStatements.S_mo_36288

namespace OMA.S_mo_36288

open Polynomial

private theorem end_conj_iff {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
    (f g : Module.End S V) :
    IsConj f g ↔ Nonempty (Module.AEval' f ≃ₗ[Polynomial S] Module.AEval' g) := by
  constructor
  · rintro ⟨u, hu⟩
    let e := (LinearMap.GeneralLinearGroup.toLinearEquiv u).trans (Module.AEval'.of g)
    refine ⟨LinearEquiv.ofAEval f e ?_⟩
    intro v
    change Module.AEval'.of g (u.val (f v)) = X • Module.AEval'.of g (u.val v)
    rw [Module.AEval'.X_smul_of]
    exact congrArg (Module.AEval'.of g) (LinearMap.congr_fun hu.eq v)
  · rintro ⟨h⟩
    let e := ((Module.AEval'.of f).trans (h.restrictScalars S)).trans (Module.AEval'.of g).symm
    refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, LinearMap.ext fun v ↦ ?_⟩
    change (Module.AEval'.of g).symm (h (Module.AEval'.of f (f v))) =
      g ((Module.AEval'.of g).symm (h (Module.AEval'.of f v)))
    rw [← Module.AEval'.X_smul_of, map_smul, Module.AEval'.of_symm_X_smul]

private theorem matrix_conj_iff {S : Type*} [CommRing S] {m : ℕ} (A B : Mat m S) :
    IsConj A B ↔ Nonempty (MatrixModule A ≃ₗ[Polynomial S] MatrixModule B) := by
  let E : Mat m S ≃ₐ[S] Module.End S (Fin m → S) := Matrix.toLinAlgEquiv'
  change IsConj A B ↔ Nonempty (Module.AEval' (E A) ≃ₗ[Polynomial S] Module.AEval' (E B))
  rw [← end_conj_iff]
  exact ⟨E.toMonoidHom.map_isConj, fun h ↦ by
    have h' : IsConj (E.symm (E A)) (E.symm (E B)) := E.symm.toMonoidHom.map_isConj h
    simpa only [AlgEquiv.symm_apply_apply] using h'⟩

private theorem power_size_eq_zero {n m : ℕ} (A : Mat m (CoeffRing n)) (h : IsNilpotent A) :
    A ^ m = 0 := by
  have hc := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h))
  simpa [hc] using Matrix.aeval_self_charpoly A

private theorem module_range (n m : ℕ) (M : Type*) [AddCommGroup M] [Module (CoeffRing n) M]
    [Module (Polynomial (CoeffRing n)) M] [IsScalarTower (CoeffRing n) (Polynomial (CoeffRing n)) M] :
    (∃ A : Mat m (CoeffRing n), IsNilpotent A ∧
      Nonempty (MatrixModule A ≃ₗ[Polynomial (CoeffRing n)] M)) ↔
    Nonempty ((Fin m → CoeffRing n) ≃ₗ[CoeffRing n] M) ∧
      (X ^ m : Polynomial (CoeffRing n)) ∈ Module.annihilator (Polynomial (CoeffRing n)) M := by
  let R := CoeffRing n
  let E : Mat m R ≃ₐ[R] Module.End R (Fin m → R) := Matrix.toLinAlgEquiv'
  constructor
  · rintro ⟨A, hA, ⟨e⟩⟩
    refine ⟨⟨(Module.AEval'.of (E A)).trans (e.restrictScalars R)⟩, ?_⟩
    apply Module.mem_annihilator.mpr
    intro v
    obtain ⟨w, rfl⟩ := ((Module.AEval'.of (E A)).toEquiv.trans e.toEquiv).surjective v
    change X ^ m • e (Module.AEval'.of (E A) w) = 0
    rw [← map_smul, Module.AEval'.X_pow_smul_of, ← map_pow, power_size_eq_zero A hA]
    simp
  · rintro ⟨⟨e⟩, hann⟩
    let L := Algebra.lsmul R R M (A := Polynomial R)
    let F := (e.symm.conjAlgEquiv R).trans E.symm
    let A := F (L X)
    have hL : L (X ^ m) = 0 := LinearMap.ext (Module.mem_annihilator.mp hann)
    have hA : A ^ m = 0 := by
      rw [show A = F (L X) from rfl, ← map_pow, ← map_pow, hL, map_zero]
    refine ⟨A, ⟨m, hA⟩, ⟨LinearEquiv.ofAEval (E A) e ?_⟩⟩
    intro v
    have hf : E A = e.symm.conjAlgEquiv R (L X) := E.apply_symm_apply _
    change e (E A v) = X • e v
    rw [hf]
    exact e.apply_symm_apply _

noncomputable section Pencil

open MvPolynomial

variable {S : Type*} [CommRing S] {m : ℕ}

private abbrev constants :=
  (MvPolynomial.C (σ := Fin 2) (R := S)).mapMatrix (m := Fin m)

private abbrev atOrigin :=
  (MvPolynomial.constantCoeff (σ := Fin 2) (R := S)).mapMatrix (m := Fin m)

private theorem origin_constants (A : Mat m S) : atOrigin (constants A) = A := by
  ext i j
  exact MvPolynomial.constantCoeff_C _ _

private theorem pencil_nilpotent {A B : Mat m S} (hc : Commute A B)
    (hA : IsNilpotent A) (hB : IsNilpotent B) : IsNilpotent (pencil A B) := by
  exact (((hc.map constants).smul_left (MvPolynomial.X (R := S) (0 : Fin 2))).smul_right
    (MvPolynomial.X (R := S) (1 : Fin 2))).isNilpotent_add
    ((hA.map constants).smul _) ((hB.map constants).smul _)

private def linearCoeff (i : Fin 2) (U : Mat m (MvPolynomial (Fin 2) S)) : Mat m S :=
  U.map (MvPolynomial.coeff (Finsupp.single i 1))

private theorem linearCoeff_pencil (i : Fin 2) (U V : Mat m (MvPolynomial (Fin 2) S)) :
    linearCoeff i (MvPolynomial.X (R := S) (0 : Fin 2) • U +
      MvPolynomial.X (R := S) (1 : Fin 2) • V) =
    if i = 0 then atOrigin U else atOrigin V := by
  fin_cases i <;> ext j k <;>
    simp [linearCoeff, Matrix.smul_apply, MvPolynomial.coeff_X_mul',
      atOrigin, RingHom.mapMatrix_apply,
      MvPolynomial.constantCoeff_eq]

private theorem pencil_conj_iff (A B A' B' : Mat m S) :
    IsConj (pencil A B) (pencil A' B') ↔
      ∃ g : (Mat m S)ˣ, SemiconjBy (↑g) A A' ∧ SemiconjBy (↑g) B B' := by
  constructor
  · rintro ⟨u, hu⟩
    have heq := hu.eq
    simp only [pencil, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul] at heq
    refine ⟨Units.map atOrigin.toMonoidHom u, ?_, ?_⟩
    · have h := congrArg (linearCoeff (0 : Fin 2)) heq
      change atOrigin u.val * A = A' * atOrigin u.val
      simpa only [linearCoeff_pencil, ite_true, map_mul, origin_constants] using h
    · have h := congrArg (linearCoeff (1 : Fin 2)) heq
      change atOrigin u.val * B = B' * atOrigin u.val
      simpa only [linearCoeff_pencil, if_neg (by decide : (1 : Fin 2) ≠ 0),
        map_mul, origin_constants] using h
  · rintro ⟨g, hA, hB⟩
    refine ⟨Units.map constants.toMonoidHom g, ?_⟩
    have h₀ : SemiconjBy (constants g.val) (constants A) (constants A') := hA.map constants
    have h₁ : SemiconjBy (constants g.val) (constants B) (constants B') := hB.map constants
    exact (h₀.smul_right (MvPolynomial.X (R := S) (0 : Fin 2))).add_right
      (h₁.smul_right (MvPolynomial.X (R := S) (1 : Fin 2)))

end Pencil

end OMA.S_mo_36288

open OMA.S_mo_36288 in
theorem OMA.solution : type_of% @OMA.S_mo_36288.main := by
  exact ⟨fun _ _ ↦ matrix_conj_iff, module_range, fun _ _ _ _ _ ↦
    ⟨pencil_nilpotent, pencil_conj_iff _ _⟩⟩
