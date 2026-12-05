import OMAStatements.S_mo_205879
import Mathlib

namespace OMA.P_mo_205879

open OMA.S_mo_205879
open scoped TensorProduct

variable {A B C S : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing S]
variable [Algebra A B] [Algebra A C]

private theorem eq_bot_of_smul_eq {M : Type*} [AddCommGroup M] [Module A M]
    {I : Ideal A} (hI : IsNilpotent I) (N : Submodule A M) (hN : I • N = N) :
    N = ⊥ := by
  have hpow (n : ℕ) : I ^ n • N = N := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Submodule.mul_smul, ih, hN]
  obtain ⟨n, hn⟩ := hI
  simpa [hn] using (hpow n).symm

private theorem surjective_of_range_sup {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {I : Ideal A} (hI : IsNilpotent I) (f : M →ₗ[A] N)
    (hrange : LinearMap.range f ⊔ I • (⊤ : Submodule A N) = ⊤) :
    Function.Surjective f := by
  have hpow (n : ℕ) : LinearMap.range f ⊔ I ^ n • (⊤ : Submodule A N) = ⊤ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have habsorb : LinearMap.range f ⊔ I • LinearMap.range f = LinearMap.range f :=
        sup_eq_left.mpr Submodule.smul_le_right
      have h := congrArg (fun T : Submodule A N => LinearMap.range f ⊔ I • T) ih
      rw [Submodule.smul_sup, ← sup_assoc, habsorb,
        ← Submodule.mul_smul, ← pow_succ', hrange] at h
      exact h
  obtain ⟨n, hn⟩ := hI
  exact LinearMap.range_eq_top.mp (by simpa [hn] using hpow n)

-- An isomorphism on the special fiber gives a surjection by nilpotence. Flatness of the
-- target preserves injectivity of the kernel inclusion after tensoring with the residue ring.
private theorem bijective_of_specialFiber {I : Ideal A} (hI : IsNilpotent I)
    [Module.Flat A C] (f : B →ₐ[A] C)
    (e : (B ⧸ I.map (algebraMap A B)) ≃ₐ[A] (C ⧸ I.map (algebraMap A C)))
    (hf : ∀ x, Ideal.Quotient.mk (I.map (algebraMap A C)) (f x) =
      e (Ideal.Quotient.mk (I.map (algebraMap A B)) x)) : Function.Bijective f := by
  let L := f.toLinearMap
  let qB := Ideal.Quotient.mk (I.map (algebraMap A B))
  let qC := Ideal.Quotient.mk (I.map (algebraMap A C))
  have hsurj : Function.Surjective L := by
    apply surjective_of_range_sup hI
    apply top_unique
    intro x _
    obtain ⟨y, hy⟩ := (e.surjective.comp Ideal.Quotient.mk_surjective) (qC x)
    change e (qB y) = qC x at hy
    have hd : x - f y ∈ I • (⊤ : Submodule A C) := by
      rw [Ideal.smul_top_eq_map]
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      change qC (x - f y) = 0
      rw [map_sub, hf y, hy, sub_self]
    exact Submodule.mem_sup.mpr ⟨f y, ⟨y, rfl⟩, x - f y, hd, by abel⟩
  refine ⟨?_, hsurj⟩
  have htensor := LinearMap.lTensor_injective_of_exact_of_flat L hsurj
    (LinearMap.ker L).subtype (LinearMap.ker L).subtype_injective
    (LinearMap.exact_subtype_ker_map L) (A ⧸ I)
  have hker : I • LinearMap.ker L = LinearMap.ker L := by
    refine le_antisymm Submodule.smul_le_right ?_
    intro x hx
    have hxzero : f x = 0 := hx
    have hqx : qB x = 0 := e.injective <| by
      rw [← hf x, hxzero, map_zero, map_zero]
    have hxM : x ∈ I • (⊤ : Submodule A B) := by
      rw [Ideal.smul_top_eq_map]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hqx
    let y : LinearMap.ker L := ⟨x, hx⟩
    have hTx : (1 : A ⧸ I) ⊗ₜ[A] x = 0 := by
      apply (TensorProduct.quotTensorEquivQuotSMul B I).injective
      rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
        Submodule.Quotient.mk_eq_zero]
      exact hxM
    have hTy : (1 : A ⧸ I) ⊗ₜ[A] y = 0 := by
      apply htensor
      rw [LinearMap.lTensor_tmul, map_zero, Submodule.coe_subtype]
      exact hTx
    have hy : y ∈ I • (⊤ : Submodule A (LinearMap.ker L)) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      simpa using congrArg (TensorProduct.quotTensorEquivQuotSMul (LinearMap.ker L) I) hTy
    have hm := Submodule.mem_map_of_mem (f := (LinearMap.ker L).subtype) hy
    rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at hm
  exact LinearMap.ker_eq_bot.mp (eq_bot_of_smul_eq hI _ hker)

private theorem flatLiftEquiv {I : Ideal A} (hI : IsNilpotent I)
    [Algebra (A ⧸ I) S] [Algebra.FormallyEtale A B]
    (hB : IsFlatLift (B := B) (S := S) I) (hC : IsFlatLift (B := C) (S := S) I) :
    Nonempty (B ≃ₐ[A] C) := by
  unfold IsFlatLift at hB hC
  obtain ⟨_, ⟨eB⟩⟩ := hB
  obtain ⟨hflat, ⟨eC⟩⟩ := hC
  let _ : Module.Flat A C := hflat
  let J := I.map (algebraMap A C)
  have hJ : IsNilpotent J := by
    obtain ⟨n, hn⟩ := hI
    exact ⟨n, by rw [show J = I.map (algebraMap A C) from rfl, ← Ideal.map_pow, hn,
      Ideal.zero_eq_bot, Ideal.map_bot]; rfl⟩
  let e : (B ⧸ I.map (algebraMap A B)) ≃ₐ[A] (C ⧸ J) :=
    { (eB.trans eC.symm).toRingEquiv with
      commutes' := fun a => (eB.trans eC.symm).commutes (Ideal.Quotient.mk I a) }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_lift J hJ
    (e.toAlgHom.comp (Ideal.Quotient.mkₐ A (I.map (algebraMap A B))))
  exact ⟨AlgEquiv.ofBijective f (bijective_of_specialFiber hI f e
    (fun x => DFunLike.congr_fun hf x))⟩

end OMA.P_mo_205879

open OMA.S_mo_205879 OMA.P_mo_205879

theorem OMA.solution : type_of% @OMA.S_mo_205879.main := by
  constructor
  · intro A B C S _ _ _ _ _ _ _ _ _ hEtale hB hC
    let _ : Algebra.FormallyEtale A B := hEtale
    exact flatLiftEquiv ((isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance) hB hC
  · intro A B C S _ _ _ _ _ _ I _ p _ _ hI _ _ hEtale hB hC
    let _ : Algebra.FormallyEtale A B := hEtale
    exact flatLiftEquiv hI hB hC
