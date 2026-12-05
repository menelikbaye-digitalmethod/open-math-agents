import OMAStatements.S_mo_252263
import Mathlib

namespace OMA.P_mo_252263

open scoped TensorProduct
universe u v w

/-- A module over a finite-dimensional simple algebra with the same dimension as the algebra is
free of rank one. -/
lemma exists_equiv {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [IsSimpleRing A] (V : Type w) [AddCommGroup V] [Module A V]
    [Module k V] [IsScalarTower k A V] [FiniteDimensional k V]
    (h : Module.finrank k V = Module.finrank k A) : Nonempty (V ≃ₗ[A] A) := by
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  haveI : Module.Finite A V := Module.Finite.of_restrictScalars_finite k A V
  have hiso := IsSimpleRing.isIsotypic A (A × V)
  obtain ⟨T, hT⟩ := IsAtomic.exists_atom (Submodule A (A × V))
  haveI := isSimpleModule_iff_isAtom.2 hT
  have hT' : IsIsotypicOfType A (A × V) T := hiso T
  have hA := hT'.of_injective (LinearMap.inl A A V) LinearMap.inl_injective
  have hV := hT'.of_injective (LinearMap.inr A A V) LinearMap.inr_injective
  obtain ⟨a, ⟨eA⟩⟩ := hA.linearEquiv_fun
  obtain ⟨b, ⟨eV⟩⟩ := hV.linearEquiv_fun
  haveI : Module.Finite k T :=
    Module.Finite.of_injective (T.subtype.restrictScalars k) T.subtype_injective
  haveI : Nontrivial T := IsSimpleModule.nontrivial A T
  have hpos : 0 < Module.finrank k T := Module.finrank_pos
  have h1 : Module.finrank k A = a * Module.finrank k T := by
    rw [(eA.restrictScalars k).finrank_eq, Module.finrank_pi_fintype]; simp
  have h2 : Module.finrank k V = b * Module.finrank k T := by
    rw [(eV.restrictScalars k).finrank_eq, Module.finrank_pi_fintype]; simp
  have hab : a = b := by
    rw [h1, h2] at h
    exact (Nat.eq_of_mul_eq_mul_right hpos h).symm
  subst hab
  exact ⟨eV.trans eA.symm⟩

lemma key {k : Type u} {A : Type v} {K : Type w} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [IsSimpleRing A] [Field K] [Algebra k K]
    (V : Type w) [AddCommGroup V] [Module A V]
    [Module k V] [IsScalarTower k A V] [Module K V] [IsScalarTower k K V] [SMulCommClass A K V]
    [FiniteDimensional k V]
    (h : Module.finrank k V = Module.finrank k A) : Nonempty (K →ₐ[k] A) := by
  obtain ⟨e⟩ := exists_equiv (k := k) (A := A) V h
  set w : V := e.symm 1 with hw
  have hmul : ∀ (c : K) (x : A), e (c • e.symm x) = x * e (c • w) := by
    intro c x
    have : e.symm x = x • w := by
      rw [hw, ← map_smul, smul_eq_mul, mul_one]
    rw [this, (smul_comm x c w).symm, map_smul, smul_eq_mul]
  have hg : ∀ c d : K, e ((c * d) • w) = e (d • w) * e (c • w) := by
    intro c d
    rw [← hmul c (e (d • w)), e.symm_apply_apply, mul_smul]
  refine ⟨{ toFun := fun c => e (c • w)
            map_one' := by simp [hw]
            map_mul' := fun c d => by rw [mul_comm c d]; exact hg d c
            map_zero' := by simp
            map_add' := fun c d => by simp [add_smul]
            commutes' := fun r => ?_ }⟩
  show e (algebraMap k K r • w) = algebraMap k A r
  rw [algebraMap_smul, Algebra.algebraMap_eq_smul_one, ← e.apply_symm_apply 1, ← hw,
    ← algebraMap_smul A r w, map_smul, algebraMap_smul]

end OMA.P_mo_252263

theorem OMA.solution : type_of% @OMA.S_mo_252263.main := by
  intro k A K _ _ _ _ _ _ _ _ _ _ _ n hA hK hsplit
  refine ⟨K, inferInstance, inferInstance, inferInstance, hK, inferInstance, inferInstance, ?_,
    hsplit⟩
  obtain ⟨φ⟩ := hsplit
  let ρ : A →+* Module.End K (Fin n → K) :=
    ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _) : _ →+* _).comp
      ((φ : TensorProduct k K A →+* Matrix (Fin n) (Fin n) K).comp
        ((Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k K A) : A →+* TensorProduct k K A))
  letI : Module A (Fin n → K) := Module.compHom (Fin n → K) ρ
  have hsm : ∀ (a : A) (x : Fin n → K), a • x = ρ a x := fun _ _ => rfl
  haveI : SMulCommClass A K (Fin n → K) := ⟨fun a c x => by
    rw [hsm, hsm, map_smul]⟩
  haveI : IsScalarTower k A (Fin n → K) := ⟨fun r a x => by
    rw [hsm, hsm]
    have : ρ (r • a) = algebraMap k K r • ρ a := by
      simp only [ρ, RingHom.comp_apply, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
      rw [TensorProduct.tmul_smul, ← algebraMap_smul K r (TensorProduct.tmul k (1 : K) a), map_smul, map_smul]
    rw [this, LinearMap.smul_apply, algebraMap_smul]⟩
  have hfin : Module.finrank k (Fin n → K) = Module.finrank k A := by
    rw [Module.finrank_pi_fintype, hA]; simp [hK, sq]
  exact OMA.P_mo_252263.key (k := k) (A := A) (K := K) (Fin n → K) hfin
