import OMAStatements.S_mo_418785
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open IsLocalRing Module OMA.S_mo_418785

private noncomputable def basisIndexEquiv {k : Type*} [Field k] {n : ℕ} {ι : Type*}
    (b : Basis ι k (Fin n → k)) : ι ≃ Fin n := by
  letI : Finite ι := Module.Finite.finite_basis b
  letI := Fintype.ofFinite ι
  apply Fintype.equivOfCardEq
  rw [← Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis (Pi.basisFun k (Fin n))]

theorem OMA.solution : type_of% @OMA.S_mo_418785.main := by
  intro R _ _ _ n L
  classical
  constructor
  · rintro ⟨b, μ, hb⟩
    apply top_unique
    intro w _
    choose v hv using fun j : Fin n => residue_surjective (R := R) (w j)
    have hsum : (∑ i, residue R (b.repr v i) • (fun j => residue R (b i j))) = w := by
      funext j
      rw [← hv j]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] using
        congrArg (fun x : Fin n → R => residue R (x j)) (b.sum_repr v)
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ i, b i, hb i, rfl⟩)
  · intro h
    let k := ResidueField R
    let c := Basis.ofSpan h.ge
    let b : Basis (Fin n) k (Fin n → k) := c.reindex (basisIndexEquiv c)
    have hlift (i : Fin n) : b i ∈ eigenvectorReductions L := by
      apply Basis.ofSpan_subset h.ge
      exact ⟨(basisIndexEquiv c).symm i, (Basis.reindex_apply _ _ _).symm⟩
    choose μ v hv hred using hlift
    let standard := Pi.basisFun R (Fin n)
    let P := standard.toMatrix v
    have hPmap : (residue R).mapMatrix P = (Pi.basisFun k (Fin n)).toMatrix b := by
      ext i j
      simpa [P, standard, Basis.toMatrix_apply] using congrFun (hred j) i
    have hP : IsUnit P.det := by
      apply (residue_ne_zero_iff_isUnit _).mp
      rw [RingHom.map_det, hPmap]
      exact Matrix.det_ne_zero_of_right_inverse (Basis.toMatrix_mul_toMatrix_flip _ _)
    let B := standard.map (P.toLinearEquiv standard hP)
    have hB (i : Fin n) : B i = v i := by
      change Matrix.toLin standard standard P (standard i) = v i
      rw [Matrix.toLin_self]
      exact standard.sum_toMatrix_smul_self v i
    exact ⟨B, μ, fun i => by rw [hB]; exact hv i⟩
