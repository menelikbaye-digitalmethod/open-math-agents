import OMAStatements.S_mo_250426
import Mathlib

/-!
# Disproof of MathOverflow #250426 (Question 2)

We disprove Question 2 of MathOverflow #250426 using the finite cyclic abelian group
`A = ZMod 3` and exponent `h = 3`.

## Proof outline

For `A = ZMod 3`, an element `u` of `I = augKer (ZMod 3) ⊆ ℤ[ZMod 3]` is determined by its three
coefficients `u(0), u(1), u(2) ∈ ℤ` satisfying `u(0) + u(1) + u(2) = 0` and
`u(1) + 2 u(2) ≡ 0 (mod 3)`.

Consider the three `ℤ`-linear functionals `L₀(u) = u(0) - u(1)`, `L₁(u) = u(1) - u(2)`, and
`L₂(u) = u(2) - u(0)` valued in `ℚ`, and form the symmetric trilinear map
`symForm (f) = ∑ σ : Perm (Fin 3), L₀(f(σ 0)) * L₁(f(σ 1)) * L₂(f(σ 2))`.

1. By symmetry of `symForm` under `Perm (Fin 3)`, `symForm` descends through `PiTensorProduct`
   and `SymmetricPower` to a `ℤ`-linear map `symLift : Sym[ℤ]^3 I →ₗ[ℤ] ℚ`, and hence via
   `TensorProduct.lift` to a `ℚ`-linear functional `phi : (ℚ ⊗[ℤ] Sym[ℤ]^3 I) →ₗ[ℚ] ℚ` satisfying
   `phi (1 ⊗ₜ (⨂ₛ _ : Fin 3, u)) = 6 * L₀(u) * L₁(u) * L₂(u)`.
2. For every quadruple `a, b, c, d : ZMod 3` with `a + b = c + d`, the element
   `u = [a] + [b] - [c] - [d]` has at least two equal coefficients among `u(0), u(1), u(2)`, so
   `L₀(u) * L₁(u) * L₂(u) = 0`. Thus `phi` vanishes identically on `quadPowerSet (ZMod 3) 3`, and
   hence on its `ℚ`-linear span.
3. On the other hand, `w = 3[1] - 3[0]` belongs to `I = augKer (ZMod 3)` and satisfies
   `L₀(w) = -6`, `L₁(w) = 3`, `L₂(w) = 3`, so `phi (1 ⊗ₜ (⨂ₛ _ : Fin 3, w)) = -324 ≠ 0`.
   Therefore `Submodule.span ℚ (quadPowerSet (ZMod 3) 3) ≠ ⊤`.
-/

namespace OMA.P_mo_250426

open OMA.S_mo_250426
open scoped TensorProduct

private noncomputable def coord (i : ZMod 3) : augKer (ZMod 3) →ₗ[ℤ] ℚ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun u => (u.1.coeff i : ℚ)
      map_zero' := by simp
      map_add' := fun u v => by simp }

private noncomputable def L : Fin 3 → (augKer (ZMod 3) →ₗ[ℤ] ℚ)
  | 0 => coord 0 - coord 1
  | 1 => coord 1 - coord 2
  | 2 => coord 2 - coord 0

private noncomputable def prodPerm (σ : Equiv.Perm (Fin 3)) :
    MultilinearMap ℤ (fun _ : Fin 3 => augKer (ZMod 3)) ℚ where
  toFun f := L 0 (f (σ 0)) * L 1 (f (σ 1)) * L 2 (f (σ 2))
  map_update_add' f i x y := by
    rcases σ.surjective i with ⟨j, rfl⟩
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (fun h => by have := congrArg Fin.val h; omega)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (fun h => by have := congrArg Fin.val h; omega)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (fun h => by have := congrArg Fin.val h; omega)
    match j with
    | 0 =>
      simp only [Function.update_self, Function.update_of_ne h01.symm,
        Function.update_of_ne h02.symm, map_add]
      ring
    | 1 =>
      simp only [Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h12.symm, map_add]
      ring
    | 2 =>
      simp only [Function.update_self, Function.update_of_ne h02,
        Function.update_of_ne h12, map_add]
      ring
  map_update_smul' f i r x := by
    rcases σ.surjective i with ⟨j, rfl⟩
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (fun h => by have := congrArg Fin.val h; omega)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (fun h => by have := congrArg Fin.val h; omega)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (fun h => by have := congrArg Fin.val h; omega)
    match j with
    | 0 =>
      simp only [Function.update_self, Function.update_of_ne h01.symm,
        Function.update_of_ne h02.symm, map_smul, zsmul_eq_mul]
      ring
    | 1 =>
      simp only [Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h12.symm, map_smul, zsmul_eq_mul]
      ring
    | 2 =>
      simp only [Function.update_self, Function.update_of_ne h02,
        Function.update_of_ne h12, map_smul, zsmul_eq_mul]
      ring

private noncomputable def symForm : MultilinearMap ℤ (fun _ : Fin 3 => augKer (ZMod 3)) ℚ :=
  ∑ σ : Equiv.Perm (Fin 3), prodPerm σ

private lemma symForm_apply (f : Fin 3 → augKer (ZMod 3)) :
    symForm f = ∑ σ : Equiv.Perm (Fin 3), L 0 (f (σ 0)) * L 1 (f (σ 1)) * L 2 (f (σ 2)) := by
  simp [symForm, prodPerm]

private lemma symForm_comp_perm (e : Equiv.Perm (Fin 3)) (f : Fin 3 → augKer (ZMod 3)) :
    symForm (fun i => f (e i)) = symForm f := by
  rw [symForm_apply, symForm_apply]
  exact Equiv.sum_comp (Equiv.mulLeft e)
    (fun σ : Equiv.Perm (Fin 3) => L 0 (f (σ 0)) * L 1 (f (σ 1)) * L 2 (f (σ 2)))

private lemma symForm_const (u : augKer (ZMod 3)) :
    symForm (fun _ => u) = 6 * (L 0 u * L 1 u * L 2 u) := by
  rw [symForm_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

private lemma symLift_le :
    addConGen (SymmetricPower.Rel ℤ (Fin 3) (augKer (ZMod 3))) ≤
      AddCon.ker (PiTensorProduct.lift symForm).toAddMonoidHom :=
  AddCon.addConGen_le.mpr fun _ _ hxy => by
    cases hxy with
    | perm e f =>
      change PiTensorProduct.lift symForm (⨂ₜ[ℤ] i, f i) =
        PiTensorProduct.lift symForm (⨂ₜ[ℤ] i, f (e i))
      rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
      exact (symForm_comp_perm e f).symm

private noncomputable def symLift : Sym[ℤ]^3 (augKer (ZMod 3)) →ₗ[ℤ] ℚ :=
  AddMonoidHom.toIntLinearMap <|
    AddCon.lift (addConGen (SymmetricPower.Rel ℤ (Fin 3) (augKer (ZMod 3))))
      (PiTensorProduct.lift symForm).toAddMonoidHom symLift_le

private lemma symLift_tprod (f : Fin 3 → augKer (ZMod 3)) :
    symLift (⨂ₛ[ℤ] i, f i) = symForm f := by
  let c := addConGen (SymmetricPower.Rel ℤ (Fin 3) (augKer (ZMod 3)))
  change c.lift (PiTensorProduct.lift symForm).toAddMonoidHom symLift_le
    (c.mk' (PiTensorProduct.tprod ℤ f)) = symForm f
  rw [AddCon.lift_mk']
  exact PiTensorProduct.lift.tprod f

private noncomputable def bilForm : ℚ →ₗ[ℤ] Sym[ℤ]^3 (augKer (ZMod 3)) →ₗ[ℤ] ℚ where
  toFun q :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun s => q * symLift s
        map_zero' := by simp
        map_add' := fun s₁ s₂ => by simp [mul_add] }
  map_add' q₁ q₂ := by
    ext s
    simp [add_mul]
  map_smul' r q := by
    ext s
    simp [zsmul_eq_mul, mul_assoc]

private noncomputable def phi : (ℚ ⊗[ℤ] Sym[ℤ]^3 (augKer (ZMod 3))) →ₗ[ℚ] ℚ where
  toFun x := TensorProduct.lift bilForm x
  map_add' x y := map_add (TensorProduct.lift bilForm) x y
  map_smul' r x := map_rat_smul (TensorProduct.lift bilForm).toAddMonoidHom r x

private lemma phi_tmul_const (u : augKer (ZMod 3)) :
    phi ((1 : ℚ) ⊗ₜ[ℤ] (⨂ₛ[ℤ] (_ : Fin 3), u)) = 6 * (L 0 u * L 1 u * L 2 u) := by
  change TensorProduct.lift bilForm ((1 : ℚ) ⊗ₜ[ℤ] (⨂ₛ[ℤ] (_ : Fin 3), u)) = _
  rw [TensorProduct.lift.tmul]
  change (1 : ℚ) * symLift (⨂ₛ[ℤ] (_ : Fin 3), u) = _
  rw [one_mul, symLift_tprod, symForm_const]

private def quadVal (a b c d i : ZMod 3) : ℤ :=
  (if a = i then 1 else 0) + (if b = i then 1 else 0) -
    (if c = i then 1 else 0) - (if d = i then 1 else 0)

private lemma quadVal_cubic_zero :
    ∀ a b c d : ZMod 3, a + b = c + d →
      (quadVal a b c d 0 - quadVal a b c d 1) *
        (quadVal a b c d 1 - quadVal a b c d 2) *
        (quadVal a b c d 2 - quadVal a b c d 0) = 0 := by
  decide

private lemma coeff_quadElem (a b c d : ZMod 3) (habcd : a + b = c + d) (i : ZMod 3) :
    (quadElem (ZMod 3) a b c d habcd).1.coeff i = quadVal a b c d i := by
  simp [quadElem, quadVal, Finsupp.single_apply]

private lemma phi_quadElem_zero (a b c d : ZMod 3) (habcd : a + b = c + d) :
    phi ((1 : ℚ) ⊗ₜ[ℤ] (⨂ₛ[ℤ] (_ : Fin 3), quadElem (ZMod 3) a b c d habcd)) = 0 := by
  rw [phi_tmul_const]
  have hL : L 0 (quadElem (ZMod 3) a b c d habcd) *
      L 1 (quadElem (ZMod 3) a b c d habcd) *
      L 2 (quadElem (ZMod 3) a b c d habcd) = 0 := by
    simp only [L, LinearMap.sub_apply, coord, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_quadElem]
    exact_mod_cast quadVal_cubic_zero a b c d habcd
  rw [hL, mul_zero]

private noncomputable def witness : augKer (ZMod 3) :=
  ⟨AddMonoidAlgebra.single (1 : ZMod 3) (3 : ℤ) - AddMonoidAlgebra.single (0 : ZMod 3) (3 : ℤ), by
    change augMap (ZMod 3) _ = 0
    simp only [map_sub, augMap, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, AddMonoidAlgebra.coeffAddEquiv_apply,
      AddMonoidAlgebra.coeff_single, LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_single]
    exact Prod.ext (by simp) (by decide)⟩

private lemma phi_witness_ne_zero :
    phi ((1 : ℚ) ⊗ₜ[ℤ] (⨂ₛ[ℤ] (_ : Fin 3), witness)) ≠ 0 := by
  rw [phi_tmul_const]
  have h0 : coord 0 witness = -3 := by
    simp [coord, witness]
  have h1 : coord 1 witness = 3 := by
    simp [coord, witness]
  have h2 : coord 2 witness = 0 := by
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    simp [coord, witness, h12, h02]
  simp only [L, LinearMap.sub_apply, h0, h1, h2]
  norm_num

private lemma span_ne_top : Submodule.span ℚ (quadPowerSet (ZMod 3) 3) ≠ ⊤ := by
  intro htop
  have hle : Submodule.span ℚ (quadPowerSet (ZMod 3) 3) ≤ LinearMap.ker phi := by
    rw [Submodule.span_le]
    rintro x ⟨a, b, c, d, habcd, rfl⟩
    exact LinearMap.mem_ker.mpr (phi_quadElem_zero a b c d habcd)
  have hmem : ((1 : ℚ) ⊗ₜ[ℤ] (⨂ₛ[ℤ] (_ : Fin 3), witness)) ∈ LinearMap.ker phi :=
    hle (htop ▸ Submodule.mem_top)
  exact phi_witness_ne_zero (LinearMap.mem_ker.mp hmem)

end OMA.P_mo_250426

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250426.main) := by
  intro h
  exact OMA.P_mo_250426.span_ne_top (h (ZMod 3) 3 (by decide))
