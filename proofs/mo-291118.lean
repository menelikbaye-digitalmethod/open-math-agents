import OMAStatements.S_mo_291118
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped TensorProduct

namespace OMA.S_mo_291118

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private abbrev R := ℤ_[2]
private abbrev V := R × R

/-- A generator of \(C_4\) acts on the two cosets of its subgroup of order two. -/
private def swapAction : Module.End R V :=
  (LinearEquiv.prodComm R R R).toLinearMap

private lemma swap_sq : swapAction ^ 2 = 1 := by
  rw [pow_two]
  apply LinearMap.ext
  intro x
  rfl

private lemma swap_fourth : swapAction ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, swap_sq, one_pow]

private abbrev difference : Module.End R V := swapAction - 1
private abbrev norm : Module.End R V := cyclicNorm 4 swapAction

private lemma difference_apply (x : V) :
    difference x = (x.2 - x.1, x.1 - x.2) := rfl

private lemma norm_apply (x : V) :
    norm x = (2 * (x.1 + x.2), 2 * (x.1 + x.2)) := by
  have cube : swapAction ^ 3 = swapAction := by
    rw [pow_succ, swap_sq, one_mul]
  simp only [cyclicNorm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, swap_sq, cube, LinearMap.add_apply]
  change (x.1 + x.2 + x.1 + x.2, x.2 + x.1 + x.2 + x.1) = _
  congr 1 <;> ring

private lemma diagonal_of_cycle (x : LinearMap.ker difference) : x.val.2 = x.val.1 := by
  have h := LinearMap.mem_ker.mp x.property
  rw [difference_apply] at h
  exact sub_eq_zero.mp (congrArg Prod.fst h)

private def twoIdeal : Ideal R := Ideal.span {2}

/-- The first coordinate of a fixed vector gives its class in the residue field. -/
private def evenProjection : LinearMap.ker difference →ₗ[R] (R ⧸ twoIdeal) :=
  twoIdeal.mkQ.comp ((LinearMap.fst R R R).comp (LinearMap.ker difference).subtype)

private lemma evenProjection_surjective : Function.Surjective evenProjection := by
  intro z
  obtain ⟨a, rfl⟩ := twoIdeal.mkQ_surjective z
  refine ⟨⟨(a, a), ?_⟩, rfl⟩
  rw [LinearMap.mem_ker, difference_apply]
  simp

private lemma evenProjection_ker :
    LinearMap.ker evenProjection =
      (LinearMap.range norm).comap (LinearMap.ker difference).subtype := by
  ext x
  change (Submodule.Quotient.mk x.val.1 : R ⧸ twoIdeal) = 0 ↔ x.val ∈ LinearMap.range norm
  rw [Submodule.Quotient.mk_eq_zero]
  change x.val.1 ∈ Ideal.span ({2} : Set R) ↔ _
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(a, 0), ?_⟩
    rw [norm_apply, add_zero]
    exact Prod.ext ha.symm ((diagonal_of_cycle x).trans ha).symm
  · rintro ⟨a, ha⟩
    rw [norm_apply] at ha
    exact ⟨a.1 + a.2, (congrArg Prod.fst ha).symm⟩

private def evenIso : middleCohomology norm difference ≃+ ZMod 2 := by
  have hker : RingHom.ker (PadicInt.toZModPow (p := 2) 1) = twoIdeal := by
    simpa [twoIdeal] using PadicInt.ker_toZModPow (p := 2) 1
  exact ((Submodule.quotEquivOfEq _ _ evenProjection_ker.symm).trans
    (evenProjection.quotKerEquivOfSurjective evenProjection_surjective)).toAddEquiv.trans
    (((Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective
        (ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) 1)))).toAddEquiv)

private lemma even_factors : elementaryFactors 2 (middleCohomology norm difference) = 1 := by
  have killed (x : middleCohomology norm difference) : (2 : ℕ) • x = 0 := by
    apply evenIso.injective
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [map_nsmul, map_zero, nsmul_eq_mul, h2, zero_mul]
  let torsionIso := (Equiv.subtypeUnivEquiv killed).trans evenIso.toEquiv
  rw [elementaryFactors, Nat.card_congr torsionIso, Nat.card_eq_fintype_card, ZMod.card]
  decide

private lemma odd_factors : elementaryFactors 2 (middleCohomology difference norm) = 0 := by
  have htop : (LinearMap.range difference).comap (LinearMap.ker norm).subtype = ⊤ := by
    apply top_unique
    intro x _
    have h := LinearMap.mem_ker.mp x.property
    rw [norm_apply] at h
    have hsum : x.val.1 + x.val.2 = 0 :=
      (mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left (by norm_num)
    change x.val ∈ LinearMap.range difference
    refine ⟨(0, x.val.1), ?_⟩
    rw [difference_apply, sub_zero, zero_sub]
    exact Prod.ext rfl (neg_eq_of_add_eq_zero_right hsum)
  let _ : Unique (middleCohomology difference norm) :=
    (Submodule.unique_quotient_iff_eq_top.mpr htop).some
  rw [elementaryFactors, Nat.card_of_subsingleton ⟨0, nsmul_zero _⟩]
  decide

private lemma swap_dimension (total : Bool) : tateDimension 2 4 total swapAction = 1 := by
  unfold tateDimension
  rw [show elementaryFactors 2 (middleCohomology (cyclicNorm 4 swapAction) (swapAction - 1)) = 1
    from even_factors,
    show elementaryFactors 2 (middleCohomology (swapAction - 1) (cyclicNorm 4 swapAction)) = 0
    from odd_factors]
  cases total <;> decide

/-- Group the four ordered pairs into the two orbits of the diagonal action. -/
private def groupOrbits : (V × V) ≃ₗ[R] V × V where
  toFun x := ((x.1.1, x.2.2), (x.2.1, x.1.2))
  invFun x := ((x.1.1, x.2.2), (x.2.1, x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def tensorEquiv : (V ⊗[R] V) ≃ₗ[R] V × V :=
  (TensorProduct.prodLeft R R R R V).trans
    (((TensorProduct.lid R V).prodCongr (TensorProduct.lid R V)).trans groupOrbits)

private lemma tensorEquiv_commutes :
    tensorEquiv.toLinearMap.comp (TensorProduct.map swapAction swapAction) =
      (swapAction.prodMap swapAction).comp tensorEquiv.toLinearMap := by
  apply TensorProduct.ext'
  intro x y
  rfl

private lemma tensor_sq : (TensorProduct.map swapAction swapAction) ^ 2 = 1 := by
  rw [pow_two]
  apply TensorProduct.ext'
  intro x y
  rfl

private lemma product_sq : (swapAction.prodMap swapAction) ^ 2 = 1 := by
  rw [pow_two]
  apply LinearMap.ext
  intro x
  rfl

private lemma not_greenRingLaws (total : Bool) : ¬ greenRingLaws 2 4 total := by
  intro h
  obtain ⟨_, hadd, hmul⟩ := h.2 swapAction swapAction swap_fourth swap_fourth
  have ht : (TensorProduct.map swapAction swapAction) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, tensor_sq, one_pow]
  have hp : (swapAction.prodMap swapAction) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, product_sq, one_pow]
  let _ : Module.Finite R (V ⊗[R] V) :=
    Module.Finite.of_surjective tensorEquiv.symm.toLinearMap tensorEquiv.symm.surjective
  have hiso := (h.2 _ _ ht hp).1 tensorEquiv tensorEquiv_commutes
  simp only [hmul, hadd, swap_dimension] at hiso
  norm_num at hiso

end

end OMA.S_mo_291118

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291118.main) := by
  intro h
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact OMA.S_mo_291118.not_greenRingLaws true (h 2 2 (by decide)).1
