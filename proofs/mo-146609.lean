import OMAStatements.S_mo_146609

open scoped TensorProduct
open OMA.S_mo_146609

namespace OMA.AzumayaProof

private theorem azumaya_iff_unit_det {R B ι : Type*} [CommRing R] [Nontrivial R]
    [Ring B] [Algebra R B] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Module.Basis ι R B) :
    IsAzumaya R B ↔ IsUnit (multiplicationMatrix b).det := by
  let src := b.tensorProduct b.mulOpposite
  let dst := b.linearMap b
  let f := (AlgHom.mulLeftRight R B).toLinearMap
  have hmatrix : LinearMap.toMatrix src dst f = multiplicationMatrix b := by
    ext ⟨k, l⟩ ⟨i, j⟩
    simp [src, dst, f, multiplicationMatrix, Matrix.stdBasis, Pi.basis_repr,
      LinearMap.toMatrix_apply]
  rw [← hmatrix]
  constructor
  · intro h
    exact (LinearEquiv.ofBijective f h.bij).isUnit_det src dst
  · intro h
    let : Module.Free R B := .of_basis b
    let : Module.Finite R B := .of_basis b
    let : Nontrivial B := b.equivFun.symm.injective.nontrivial
    exact { bij := (LinearEquiv.ofIsUnitDet h).bijective }

private theorem local_criterion (R B : Type*) [CommRing R] [IsLocalRing R]
    [Ring B] [Algebra R B] :
    IsAzumaya R B ↔
      ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) R B),
        IsLocalRing.residue R (multiplicationMatrix b).det ≠ 0 := by
  constructor
  · intro h
    let : IsAzumaya R B := h
    let : Module.Free R B := Module.free_of_flat_of_isLocalRing
    have hB := (FaithfulSMul.algebraMap_injective R B).nontrivial
    have hpos := (Module.finrank_pos_iff_of_free R B).mpr hB
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let b := Module.finBasisOfFinrankEq R B hn
    exact ⟨n, b, (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
      ((azumaya_iff_unit_det b).mp h)⟩
  · rintro ⟨n, b, hb⟩
    exact (azumaya_iff_unit_det b).mpr ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hb)

private theorem det_baseChange {R B ι : Type*} [CommRing R] [Ring B] [Algebra R B]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R B)
    (S : Type*) [CommRing S] [Algebra R S] :
    (multiplicationMatrix (b.baseChange S)).det = algebraMap R S (multiplicationMatrix b).det := by
  rw [RingHom.map_det]
  congr 1
  ext ⟨k, l⟩ ⟨i, j⟩
  simp [multiplicationMatrix, Algebra.smul_def]

end OMA.AzumayaProof

open OMA.AzumayaProof in
theorem OMA.solution : type_of% @OMA.S_mo_146609.main := by
  intro A _ _
  constructor
  · intro p
    exact local_criterion _ _
  · intro n b
    ext p
    let S := Localization.AtPrime p.asIdeal
    change IsAzumaya S (S ⊗[Subring.center A] A) ↔ _
    rw [azumaya_iff_unit_det (b.baseChange S), det_baseChange,
      IsLocalization.AtPrime.isUnit_to_map_iff S p.asIdeal]
    rfl
