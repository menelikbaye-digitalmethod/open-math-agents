import OMAStatements.S_mo_214710
import Mathlib

-- Problem: MathOverflow 214710 (bijection between S-modules and Schur functors)
-- Credit: @scott-cmd11

namespace OMA.P_mo_214710

open OMA.S_mo_214710

/-- Linear map on `Word n →₀ M` extracting the `Sₙ`-equivariant multilinear component:
`single w a ↦ ρ (Equiv.ofBijective w hw) a` if `w` is bijective, and `0` otherwise. -/
noncomputable def extractMap {n : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M)) : (Word n →₀ M) →ₗ[K] M := by
  classical
  exact Finsupp.lsum K fun w : Word n =>
    if hw : Function.Bijective w then (ρ (Equiv.ofBijective w hw)).toLinearMap else 0

private lemma extractMap_single_of_bijective {n : ℕ} {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M))
    (w : Word n) (hw : Function.Bijective w) (a : M) :
    extractMap ρ (Finsupp.single w a) = ρ (Equiv.ofBijective w hw) a := by
  classical
  unfold extractMap
  rw [Finsupp.lsum_single, dif_pos hw]
  rfl

private lemma extractMap_single_of_not_bijective {n : ℕ} {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M))
    (w : Word n) (hw : ¬ Function.Bijective w) (a : M) :
    extractMap ρ (Finsupp.single w a) = 0 := by
  classical
  unfold extractMap
  rw [Finsupp.lsum_single, dif_neg hw]
  rfl

private lemma relations_le_ker_extractMap {n : ℕ} {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (ρ : Equiv.Perm (Fin n) →* (M ≃ₗ[K] M)) :
    relations ρ ≤ LinearMap.ker (extractMap ρ) := by
  unfold relations
  rw [Submodule.span_le]
  rintro z ⟨w, g, a, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
  by_cases hw : Function.Bijective w
  · have hwg : Function.Bijective (w ∘ (g : Fin n → Fin n)) := hw.comp g.bijective
    rw [extractMap_single_of_bijective ρ (w ∘ g) hwg a,
        extractMap_single_of_bijective ρ w hw (ρ g a)]
    have heq : Equiv.ofBijective (w ∘ (g : Fin n → Fin n)) hwg =
        (Equiv.ofBijective w hw) * g := by
      ext i
      rfl
    rw [heq, map_mul]
    rfl
  · have hwg : ¬ Function.Bijective (w ∘ (g : Fin n → Fin n)) := by
      intro h
      apply hw
      have h' : Function.Bijective ((w ∘ (g : Fin n → Fin n)) ∘ (g.symm : Fin n → Fin n)) :=
        h.comp g.symm.bijective
      have hfun : (w ∘ (g : Fin n → Fin n)) ∘ (g.symm : Fin n → Fin n) = w := by
        ext i
        simp
      rwa [hfun] at h'
    rw [extractMap_single_of_not_bijective ρ (w ∘ g) hwg a,
        extractMap_single_of_not_bijective ρ w hw (ρ g a)]

end OMA.P_mo_214710

theorem OMA.solution : type_of% @OMA.S_mo_214710.main := by
  open OMA.S_mo_214710 OMA.P_mo_214710 in
  intro n K M _ _ _ ρ
  let e : M →ₗ[K] SchurDegree ρ := term ρ (1 : Equiv.Perm (Fin n))
  have hterm : ∀ (g : Equiv.Perm (Fin n)) (a : M), e (ρ g a) = term ρ g a := by
    intro g a
    change (relations ρ).mkQ (Finsupp.single (id : Word n) (ρ g a)) =
      (relations ρ).mkQ (Finsupp.single (g : Word n) a)
    symm
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hmem : Finsupp.single ((id : Word n) ∘ g) a - Finsupp.single (id : Word n) (ρ g a) ∈
        relations ρ :=
      Submodule.subset_span ⟨id, g, a, rfl⟩
    exact hmem
  have hπ_left : Function.LeftInverse
      ((relations ρ).liftQ (extractMap ρ) (relations_le_ker_extractMap ρ)) e := by
    intro a
    change extractMap ρ (Finsupp.single (id : Word n) a) = a
    have hid : Function.Bijective (id : Word n) := Function.bijective_id
    rw [extractMap_single_of_bijective ρ id hid a]
    have heq : Equiv.ofBijective (id : Word n) hid = 1 := by
      ext i
      rfl
    rw [heq, map_one]
    rfl
  refine ⟨e, hπ_left.injective, ?_, hterm⟩
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    have ha : e a = term ρ (1 : Equiv.Perm (Fin n)) a := rfl
    rw [ha]
    exact Submodule.subset_span ⟨1, a, rfl⟩
  · unfold multilinearPart
    rw [Submodule.span_le]
    rintro _ ⟨g, a, rfl⟩
    exact ⟨ρ g a, hterm g a⟩
