import OMAStatements.S_mo_7975

open OMA.S_mo_7975
open scoped TensorProduct BigOperators OMA.S_mo_7975

universe u

section

variable {R M A : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A] [Algebra R A]

private theorem tensorPoint_comp {B C : Type u} [CommRing B] [Algebra R B]
    [CommRing C] [Algebra R C] (e : M ⊗[R] A) (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    tensorPoint e (g.comp f) = TensorProduct.map LinearMap.id g.toLinearMap (tensorPoint e f) := by
  simp only [tensorPoint, AlgHom.comp_toLinearMap, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    LinearMap.id_comp]

private theorem squareZero_split (e : M ⊗[R] A) (h : SquareZeroTest e) :
    Module.Finite R M ∧ Module.Projective R M := by
  classical
  obtain ⟨k, m, a, he⟩ := TensorProduct.exists_sum_tmul_eq e
  choose f hf using fun x : M => (h R).2 (x ⊗ₜ[R] (1 : R))
  let s (x : M) (i : Fin k) : R := TrivSqZeroExt.snd (f x (a i))
  have hadd (x y : M) (i : Fin k) : s (x+y) i = s x i + s y i := by
    obtain ⟨F, hF⟩ := (h (R × R)).2
      (x ⊗ₜ[R] ((1 : R), (0 : R)) + y ⊗ₜ[R] ((0 : R), (1 : R)))
    let p₁ := LinearMap.fst R R R
    let p₂ := LinearMap.snd R R R
    let psum := p₁ + p₂
    have h₁ : (TrivSqZeroExt.map p₁).comp F = f x := by
      apply (h R).1
      rw [tensorPoint_comp, hF, hf x]
      simp [tangentPoint, p₁]
    have h₂ : (TrivSqZeroExt.map p₂).comp F = f y := by
      apply (h R).1
      rw [tensorPoint_comp, hF, hf y]
      simp [tangentPoint, p₂]
    have hsum : (TrivSqZeroExt.map psum).comp F = f (x+y) := by
      apply (h R).1
      rw [tensorPoint_comp, hF, hf (x+y)]
      simp [tangentPoint, psum, p₁, p₂, TensorProduct.add_tmul]
    have hp₁ : (TrivSqZeroExt.snd (F (a i))).1 = s x i := by
      simpa [s, p₁] using congrArg (fun g : A →ₐ[R] TrivSqZeroExt R R =>
        TrivSqZeroExt.snd (g (a i))) h₁
    have hp₂ : (TrivSqZeroExt.snd (F (a i))).2 = s y i := by
      simpa [s, p₂] using congrArg (fun g : A →ₐ[R] TrivSqZeroExt R R =>
        TrivSqZeroExt.snd (g (a i))) h₂
    have hpsum : (TrivSqZeroExt.snd (F (a i))).1 + (TrivSqZeroExt.snd (F (a i))).2 = s (x+y) i := by
      simpa [s, psum, p₁, p₂] using congrArg (fun g : A →ₐ[R] TrivSqZeroExt R R =>
        TrivSqZeroExt.snd (g (a i))) hsum
    rw [← hpsum, hp₁, hp₂]
  have hsmul (t : R) (x : M) (i : Fin k) : s (t • x) i = t * s x i := by
    let g : R →ₗ[R] R := t • LinearMap.id
    have heq : (TrivSqZeroExt.map g).comp (f x) = f (t • x) := by
      apply (h R).1
      rw [tensorPoint_comp, hf x, hf (t • x)]
      simp only [tangentPoint, TensorProduct.map_tmul, LinearMap.id_apply,
        TrivSqZeroExt.inrHom_apply, AlgHom.toLinearMap_apply, TrivSqZeroExt.map_inr]
      rw [show g (1 : R) = t • (1 : R) by rfl, TrivSqZeroExt.inr_smul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    simpa [s, g] using (congrArg (fun p : A →ₐ[R] TrivSqZeroExt R R =>
      TrivSqZeroExt.snd (p (a i))) heq).symm
  let S : M →ₗ[R] (Fin k → R) :=
    { toFun := s
      map_add' := fun x y => funext (hadd x y)
      map_smul' := fun t x => funext (hsmul t x) }
  let P : (Fin k → R) →ₗ[R] M := ∑ i : Fin k, (LinearMap.proj i).smulRight (m i)
  have hsplit : P.comp S = LinearMap.id := by
    ext x
    have H := congrArg (fun t : M ⊗[R] TrivSqZeroExt R R =>
      (TensorProduct.rid R M)
        (TensorProduct.map LinearMap.id (TrivSqZeroExt.sndHom R R) t)) (hf x)
    simpa [tensorPoint, he, tangentPoint, P, S, s] using H
  exact ⟨Module.Finite.of_surjective P (fun x => ⟨S x, DFunLike.congr_fun hsplit x⟩),
    Module.Projective.of_split S P hsplit⟩

end

section

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

private noncomputable def tensorToHom (B : Type u) [AddCommGroup B] [Module R B] :
    M ⊗[R] B ≃ₗ[R] (Module.Dual R M →ₗ[R] B) :=
  (TensorProduct.congr (Module.evalEquiv R M) (LinearEquiv.refl R B)).trans
    (dualTensorHomEquiv R (Module.Dual R M) B)

private theorem tensorToHom_natural {B C : Type u} [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (g : B →ₗ[R] C) (t : M ⊗[R] B) :
    tensorToHom R M C (TensorProduct.map LinearMap.id g t) =
      g.comp (tensorToHom R M B t) := by
  induction t with
  | zero => simp
  | tmul x y =>
    ext φ
    simp [tensorToHom, dualTensorHom_apply, map_smul]
  | add x y hx hy =>
    simp [hx, hy, LinearMap.comp_add]

private theorem symmetricAlgebra_represents :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (e : M ⊗[R] A), AffineTest e := by
  let N := Module.Dual R M
  let A := SymmetricAlgebra R N
  let e : M ⊗[R] A := (tensorToHom R M A).symm (SymmetricAlgebra.ι R N)
  have he : tensorToHom R M A e = SymmetricAlgebra.ι R N :=
    (tensorToHom R M A).apply_symm_apply _
  refine ⟨A, inferInstance, inferInstance, e, ?_⟩
  intro B _ _
  let L : (N →ₗ[R] B) ≃ (A →ₐ[R] B) := SymmetricAlgebra.lift
  have hL (f : A →ₐ[R] B) : f.toLinearMap.comp (SymmetricAlgebra.ι R N) = L.symm f := by
    have hcomp := SymmetricAlgebra.lift_comp_ι (L.symm f)
    change (L (L.symm f)).toLinearMap.comp (SymmetricAlgebra.ι R N) = L.symm f at hcomp
    rwa [L.apply_symm_apply] at hcomp
  have hh (f : A →ₐ[R] B) : tensorPoint e f = (tensorToHom R M B).symm (L.symm f) := by
    apply (tensorToHom R M B).injective
    rw [LinearEquiv.apply_symm_apply, tensorPoint, tensorToHom_natural, he, hL]
  convert (tensorToHom R M B).symm.bijective.comp L.symm.bijective using 1
  funext f
  exact hh f

end

theorem OMA.solution : type_of% @OMA.S_mo_7975.main := by
  intro R M _ _ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ⟨hF, hP⟩
    exact symmetricAlgebra_represents R M
  · rintro ⟨A, _, _, e, he⟩
    apply squareZero_split e
    intro X _ _
    have h := he (TrivSqZeroExt R X)
    exact ⟨h.1, fun t => h.2 (tangentPoint t)⟩
  · intro A _ _ e h
    exact squareZero_split e h
