import OMAStatements.S_mo_397071
import Mathlib

namespace OMA.P397071

lemma artQuot {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (e : ℕ) :
    IsArtinianRing (A ⧸ (IsLocalRing.maximalIdeal A) ^ e) := by
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]
  intro P hP
  have hs : Function.Surjective (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A) ^ e)) :=
    Ideal.Quotient.mk_surjective
  have hcp : (P.comap (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A) ^ e))).IsPrime :=
    Ideal.comap_isPrime _ P
  have h1 : (IsLocalRing.maximalIdeal A) ^ e ≤
      P.comap (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A) ^ e)) := by
    intro x hx
    rw [Ideal.mem_comap]
    have h0 : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A) ^ e) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 hx
    rw [h0]
    exact P.zero_mem
  have h2 : IsLocalRing.maximalIdeal A ≤
      P.comap (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A) ^ e)) := hcp.le_of_pow_le h1
  have h3 : P.comap (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A) ^ e)) =
      IsLocalRing.maximalIdeal A :=
    le_antisymm (IsLocalRing.le_maximalIdeal hcp.ne_top) h2
  have hmax : (P.comap (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A) ^ e))).IsMaximal := by
    rw [h3]
    infer_instance
  have hk : RingHom.ker (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A) ^ e)) ≤
      P.comap (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A) ^ e)) := by
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker.1 hx]
    exact P.zero_mem
  have h4 := Ideal.IsMaximal.map_of_surjective_of_ker_le hs hk
  rwa [Ideal.map_comap_of_surjective _ hs] at h4

lemma artMod {A M : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (e : ℕ)
    (he : ∀ r ∈ (IsLocalRing.maximalIdeal A) ^ e, ∀ m : M, r • m = 0) : IsArtinian A M := by
  have hT : Module.IsTorsionBySet A M ((IsLocalRing.maximalIdeal A) ^ e : Ideal A) := by
    intro x a
    exact he a.1 a.2 x
  letI := hT.module
  haveI : IsArtinianRing (A ⧸ (IsLocalRing.maximalIdeal A) ^ e) := artQuot e
  haveI : IsScalarTower A (A ⧸ (IsLocalRing.maximalIdeal A) ^ e) M := hT.isScalarTower
  haveI : Module.Finite (A ⧸ (IsLocalRing.maximalIdeal A) ^ e) M :=
    Module.Finite.of_restrictScalars_finite A _ M
  haveI : IsArtinian (A ⧸ (IsLocalRing.maximalIdeal A) ^ e) M := inferInstance
  exact isArtinian_of_surjective_algebraMap (R := A ⧸ (IsLocalRing.maximalIdeal A) ^ e)
    Ideal.Quotient.mk_surjective

end OMA.P397071

theorem OMA.solution : type_of% @OMA.S_mo_397071.main := by
  intro S A R M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnil
  obtain ⟨e, he⟩ := hnil
  have hNoeth : IsNoetherian A M := inferInstance
  have hArt : IsArtinian A M := OMA.P397071.artMod e he
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra S R).FG)
  let f : Derivation S R M →ₗ[A] (s → M) :=
    { toFun := fun D i => D i.1
      map_add' := by
        intros
        rfl
      map_smul' := by
        intros
        rfl }
  have hf : Function.Injective f := by
    intro D1 D2 h
    apply Derivation.ext_of_adjoin_eq_top (s : Set R) hs
    intro x hx
    exact congrFun h ⟨x, hx⟩
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨isNoetherian_of_injective f hf, isArtinian_of_injective f hf⟩
