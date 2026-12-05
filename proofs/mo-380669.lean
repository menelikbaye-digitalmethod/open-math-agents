import OMAStatements.S_mo_380669
import Mathlib

-- Credit: @LordMike

namespace OMA.S_mo_380669

open MvPolynomial KaehlerDifferential

theorem inj_of_section (k : Type*) [Field k] {A S : Type*} [CommRing A] [CommRing S] [Algebra k A]
    [Algebra k S] (p : A →ₐ[k] S) (g' : S →ₐ[k] A) (hg' : p.comp g' = AlgHom.id k S) :
    conormalInjective k p := by
  let _ := p.toRingHom.toAlgebra
  let _ : IsScalarTower k A S := IsScalarTower.of_algHom p
  show Function.Injective (kerCotangentToTensor k A S)
  have hf : Function.Surjective (algebraMap A S) := fun y =>
    ⟨g' y, DFunLike.congr_fun hg' y⟩
  let g : S →ₐ[k] A ⧸ (RingHom.ker (algebraMap A S)) ^ 2 := (Ideal.Quotient.mkₐ k _).comp g'
  have hg : (IsScalarTower.toAlgHom k A S).kerSquareLift.comp g = AlgHom.id k S := by
    ext1 x
    exact DFunLike.congr_fun hg' x
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := k) hf).symm ⟨g, hg⟩
  exact Function.LeftInverse.injective (g := l) (fun x => LinearMap.congr_fun hl x)

theorem key (k : Type*) [Field k] {n : ℕ} (r : Coordinates k n) (hr : project k n r = 0) :
    conormalInjective k (hypersurfaceMap k r hr) := by
  refine inj_of_section k _ (aeval fun i => Ideal.Quotient.mk _ (X (.inl i))) ?_
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
  change project k n (X (.inl i)) = X i
  simp [project]

end OMA.S_mo_380669

theorem OMA.solution : type_of% @OMA.S_mo_380669.main :=
  fun k _ => ⟨OMA.S_mo_380669.key k _ _, OMA.S_mo_380669.key k _ _⟩
