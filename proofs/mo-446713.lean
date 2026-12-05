import OMAStatements.S_mo_446713
import Mathlib

/-
Proof that `α` is multiplicative.

Idea: every automorphism `θ_M` is conjugation by an isomorphism after tensoring with `M`.

1. For an `R`-module `M` and a linear isomorphism `Φ : M ⊗ R^n ≃ R^n`, let
   `Theta Φ : End(R^n) → End(R^n)` be the `R`-linear map `a ↦ Φ ∘ (1_M ⊗ a) ∘ Φ⁻¹`.

2. Under the canonical isomorphism `M ⊗ R^n ≃ M^n` (`TensorProduct.piScalarRight`), the map
   `1_M ⊗ e_ij` becomes `ι_i ∘ π_j` (`piScalarRight_lTensor_elem`, checked on pure tensors).
   Hence, for `Φ_M` the composite `M ⊗ R^n ≃ M^n ≃ R^n` (the second map being `φ`),
   `Theta Φ_M (e_ij) = φ ∘ ι_i ∘ π_j ∘ φ⁻¹` (`Theta_elem`).

3. Every endomorphism of `R^n` is an `R`-linear combination of the `e_ij` (`end_eq_sum`).
   An automorphism `θ` with the defining property of `θ_M` is `R`-linear and agrees with
   `Theta Φ_M` on the `e_ij`, so `θ = Theta Φ_M` (`theta_eq`).

4. Composition (`Theta_comp`): `Theta Φ (Theta Ψ a) = Theta Φ' a`, where for
   `Φ : M ⊗ R^n ≃ R^n` and `Ψ : N ⊗ R^n ≃ R^n` the isomorphism `Φ'` is the composite
   `(M ⊗ N) ⊗ R^n ≃ M ⊗ (N ⊗ R^n) ≃ M ⊗ R^n ≃ R^n` (associator, then `1_M ⊗ Ψ`, then `Φ`).
   This is checked on pure tensors `(m ⊗ k) ⊗ r`.

5. So `θM ∘ θN = Theta Φ1` and `θMN = Theta Φ2` for two isomorphisms
   `Φ1, Φ2 : (M ⊗ N) ⊗ R^n ≃ R^n`. With the unit `u = Φ2 ∘ Φ1⁻¹` of `End(R^n)` one gets
   `Theta Φ2 a = u ∘ Theta Φ1 a ∘ u⁻¹`, which is the claim.

The hypothesis `1 ≤ n` is not needed.
-/

namespace OMA.P_mo_446713

open TensorProduct OMA.S_mo_446713

universe u v w

/-- Every endomorphism of `R^n` is a combination of the elementary ones. -/
lemma end_eq_sum (R : Type u) [CommRing R] (n : ℕ) (a : Module.End R (Fin n → R)) :
    a = ∑ i : Fin n, ∑ j : Fin n, (a (Pi.single j 1) i) • elem R n i j := by
  apply LinearMap.pi_ext
  intro j x
  funext k
  have h1 : (Pi.single j x : Fin n → R) = x • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h2 : ∀ i j' : Fin n, (elem R n i j') (Pi.single j x) k
      = if k = i then (if j' = j then x else 0) else 0 := by
    intro i j'
    simp [elem, Pi.single_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, h2]
  rw [h1, map_smul]
  simp [mul_comm]

/-- The linear map `a ↦ Φ ∘ (1_M ⊗ a) ∘ Φ⁻¹` on `End(R^n)`. -/
noncomputable def Theta (R : Type u) [CommRing R] (n : ℕ) (M : Type v) [AddCommGroup M]
    [Module R M] (Φ : M ⊗[R] (Fin n → R) ≃ₗ[R] (Fin n → R)) :
    Module.End R (Fin n → R) →ₗ[R] Module.End R (Fin n → R) :=
  (Φ.conj : Module.End R (M ⊗[R] (Fin n → R)) ≃ₗ[R] Module.End R (Fin n → R)).toLinearMap ∘ₗ
    LinearMap.lTensorHom M

lemma Theta_apply (R : Type u) [CommRing R] (n : ℕ) (M : Type v) [AddCommGroup M]
    [Module R M] (Φ : M ⊗[R] (Fin n → R) ≃ₗ[R] (Fin n → R)) (a : Module.End R (Fin n → R))
    (x : Fin n → R) :
    Theta R n M Φ a x = Φ (LinearMap.lTensor M a (Φ.symm x)) := rfl

lemma piScalarRight_lTensor_elem (R : Type u) [CommRing R] (n : ℕ) (M : Type v)
    [AddCommGroup M] [Module R M] (i j : Fin n) (z : M ⊗[R] (Fin n → R)) :
    piScalarRight R R M (Fin n) (LinearMap.lTensor M (elem R n i j) z)
      = elemOn R n M i j (piScalarRight R R M (Fin n) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m r =>
    funext k
    simp only [LinearMap.lTensor_tmul, piScalarRight_apply, piScalarRightHom_tmul, elem, elemOn,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, Pi.single_apply]
    split_ifs <;> simp
  | add x y hx hy => simp only [map_add, hx, hy]

lemma Theta_elem (R : Type u) [CommRing R] (n : ℕ) (M : Type v) [AddCommGroup M]
    [Module R M] (φ : (Fin n → M) ≃ₗ[R] (Fin n → R)) (i j : Fin n) :
    Theta R n M ((piScalarRight R R M (Fin n)).trans φ) (elem R n i j)
      = φ.toLinearMap ∘ₗ elemOn R n M i j ∘ₗ φ.symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  rw [Theta_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  rw [piScalarRight_lTensor_elem, LinearEquiv.apply_symm_apply]

lemma theta_eq (R : Type u) [CommRing R] (n : ℕ) (M : Type v) [AddCommGroup M]
    [Module R M] (φ : (Fin n → M) ≃ₗ[R] (Fin n → R))
    (θ : Module.End R (Fin n → R) ≃ₐ[R] Module.End R (Fin n → R))
    (h : IsTheta R n M φ θ) (a : Module.End R (Fin n → R)) :
    θ a = Theta R n M ((piScalarRight R R M (Fin n)).trans φ) a := by
  obtain ⟨c, hc⟩ : ∃ c : Fin n → Fin n → R, a = ∑ i, ∑ j, c i j • elem R n i j :=
    ⟨_, end_eq_sum R n a⟩
  subst hc
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [h i j, Theta_elem]

lemma Theta_comp (R : Type u) [CommRing R] (n : ℕ) (M : Type v) [AddCommGroup M]
    [Module R M] (N : Type w) [AddCommGroup N] [Module R N]
    (Φ : M ⊗[R] (Fin n → R) ≃ₗ[R] (Fin n → R)) (Ψ : N ⊗[R] (Fin n → R) ≃ₗ[R] (Fin n → R))
    (a : Module.End R (Fin n → R)) :
    Theta R n M Φ (Theta R n N Ψ a)
      = Theta R n (M ⊗[R] N)
          ((TensorProduct.assoc R M N (Fin n → R)).trans ((LinearEquiv.lTensor M Ψ).trans Φ))
          a := by
  have key : ∀ z : (M ⊗[R] N) ⊗[R] (Fin n → R),
      LinearMap.lTensor M (Theta R n N Ψ a)
          (LinearEquiv.lTensor M Ψ (TensorProduct.assoc R M N (Fin n → R) z))
        = LinearEquiv.lTensor M Ψ (TensorProduct.assoc R M N (Fin n → R)
            (LinearMap.lTensor (M ⊗[R] N) a z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul mk r =>
      induction mk using TensorProduct.induction_on with
      | zero => simp
      | tmul m k =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul,
          Theta_apply, LinearEquiv.symm_apply_apply]
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  apply LinearMap.ext
  intro x
  rw [Theta_apply, Theta_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
  rw [← key, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end OMA.P_mo_446713

open TensorProduct OMA.S_mo_446713 OMA.P_mo_446713 in
theorem OMA.solution : type_of% @OMA.S_mo_446713.main := by
  intro R _ n _ M _ _ N _ _ φ ψ χ θM θN θMN hM hN hMN
  obtain ⟨Φ1, hΦ1⟩ : ∃ Φ1 : (M ⊗[R] N) ⊗[R] (Fin n → R) ≃ₗ[R] (Fin n → R),
      Φ1 = (TensorProduct.assoc R M N (Fin n → R)).trans
        ((LinearEquiv.lTensor M ((piScalarRight R R N (Fin n)).trans ψ)).trans
          ((piScalarRight R R M (Fin n)).trans φ)) := ⟨_, rfl⟩
  obtain ⟨Φ2, hΦ2⟩ : ∃ Φ2 : (M ⊗[R] N) ⊗[R] (Fin n → R) ≃ₗ[R] (Fin n → R),
      Φ2 = (piScalarRight R R (M ⊗[R] N) (Fin n)).trans χ := ⟨_, rfl⟩
  have h1 : ∀ a, θM (θN a) = Theta R n (M ⊗[R] N) Φ1 a := by
    intro a
    rw [theta_eq R n N ψ θN hN a, theta_eq R n M φ θM hM, Theta_comp, hΦ1]
  have h2 : ∀ a, θMN a = Theta R n (M ⊗[R] N) Φ2 a := by
    intro a
    rw [theta_eq R n (M ⊗[R] N) χ θMN hMN a, hΦ2]
  refine ⟨⟨(Φ1.symm.trans Φ2).toLinearMap, (Φ2.symm.trans Φ1).toLinearMap, ?_, ?_⟩, fun a => ?_⟩
  · apply LinearMap.ext
    intro x
    simp
  · apply LinearMap.ext
    intro x
    simp
  · rw [h1, h2]
    apply LinearMap.ext
    intro x
    simp [Theta_apply]
