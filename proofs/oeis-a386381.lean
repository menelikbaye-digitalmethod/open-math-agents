import OMAStatements.S_oeis_a386381
import Mathlib

/-!
# A386381: divisors of a(k) divide a(k + m d) (Conjecture 1)

Source of the Lean proof: the-omega-institute/trureturing (https://github.com/the-omega-institute/trureturing),
commit 2f6852af52bff80c0ef75470fe248a9cc2b8e2b6, files:
  D5/S3/VertexAlgebra/FieldNormalProduct.lean
  D5/S3/VertexAlgebra/FieldNormalProductLocality.lean
  D5/S3/VertexAlgebra/Analysis/IntegerNewton.lean
  D5/S3/Arith/Congruence/ReflectedRows/KurkovWeightedEntringerDivisibility.lean
Copyright the trureturing contributors (the-omega-institute).
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Used and adapted under that licence. Changes: the modules are flattened into one file, their
imports, module headers and axiom printouts are removed, and a final bridge to the statement's
definitions is added.
-/

noncomputable section
/-
Copyright (c) 2025 Scott Carnahan. All rights reserved.
Released under Apache 2.0 license as described in the repository root LICENSE.
Authors: Scott Carnahan
Modified source: Hasse lifting and finite-support arguments adapted from
ScottCarnahan/vertexAlg revision 4453e34ec390e82a0c789c731ada8f9a6e86bdea,
VertexAlg/VertexBasic/VertexOperator.lean. Only the minus-one product is retained;
its bounded-pole proof uses finitely many actual intermediate states.
proof_shape: normalMinusOne_translation: content
escape_witness: The two finite mode sums telescope across the zero-mode boundary;
the resulting coefficient covariance is used by the unrestricted Fock state fields.
admission_basis: escape-witness
-/

namespace D5.S3.VertexAlgebra.FieldNormalProduct

open scoped VertexOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def dividedDerivative (order : ℕ)
    (operator : VertexOperator ℂ V) : VertexOperator ℂ V where
  toFun vector := HahnModule.of ℂ
    (LaurentSeries.hasseDeriv ℂ order ((HahnModule.of ℂ).symm (operator vector)))
  map_add' first second := by simp
  map_smul' scalar vector := by
    first
    | (simp; done)
    | (simp only [map_smul, RingHom.id_apply]
       change HahnModule.of ℂ (LaurentSeries.hasseDeriv ℂ order
         (scalar • (HahnModule.of ℂ).symm (operator vector))) = _
       rw [LinearMap.map_smul]
       rfl)

noncomputable def normalMinusOne (left right : VertexOperator ℂ V) :
    {operator : VertexOperator ℂ V // ∀ index vector,
      (operator [[index]]) vector =
        (∑ᶠ offset : ℕ, (left [[-(offset : ℤ) - 1]]) ((right [[index + offset]]) vector)) +
        (∑ᶠ offset : ℕ, (right [[index - offset - 1]]) ((left [[offset]]) vector))} := by
  classical
  have leftFinite (index : ℤ) (vector : V) : Function.HasFiniteSupport
      (fun offset : ℕ => (left [[-(offset : ℤ) - 1]]) ((right [[index + offset]]) vector)) := by
    refine BddAbove.finite (bddAbove_def.mpr ?_)
    refine ⟨(-((HahnModule.of ℂ).symm (right vector)).order - index).toNat, ?_⟩
    intro offset member
    contrapose! member
    have vanish : (right [[index + offset]]) vector = 0 := by
      apply VertexOperator.ncoeff_eq_zero_of_lt_order
      omega
    simp [vanish]
  have rightFinite (index : ℤ) (vector : V) : Function.HasFiniteSupport
      (fun offset : ℕ => (right [[index - offset - 1]]) ((left [[offset]]) vector)) := by
    refine BddAbove.finite (bddAbove_def.mpr ?_)
    refine ⟨(-((HahnModule.of ℂ).symm (left vector)).order - 1).toNat, ?_⟩
    intro offset member
    contrapose! member
    have vanish : (left [[offset]]) vector = 0 := by
      apply VertexOperator.ncoeff_eq_zero_of_lt_order
      omega
    simp [vanish]
  let coefficient (index : ℤ) : Module.End ℂ V := {
    toFun vector :=
      (∑ᶠ offset : ℕ, (left [[-(offset : ℤ) - 1]]) ((right [[index + offset]]) vector)) +
      (∑ᶠ offset : ℕ, (right [[index - offset - 1]]) ((left [[offset]]) vector))
    map_add' first second := by
      simp only [map_add]
      rw [finsum_add_distrib (leftFinite index first) (leftFinite index second),
        finsum_add_distrib (rightFinite index first) (rightFinite index second)]
      abel
    map_smul' scalar vector := by
      simp only [map_smul]
      rw [← smul_finsum' scalar (leftFinite index vector),
        ← smul_finsum' scalar (rightFinite index vector)]
      simp [smul_add] }
  have bounded (vector : V) :
      BddBelow (Function.support (fun power : ℤ => coefficient (-power - 1) vector)) := by
    let cutoff : ℕ := (-((HahnModule.of ℂ).symm (left vector)).order - 1).toNat
    let orders : Finset ℤ := (Finset.range (cutoff + 1)).image
      (fun offset : ℕ => ((HahnModule.of ℂ).symm
        (right ((left [[(offset : ℤ)]]) vector))).order - (offset : ℤ) - 1)
    let lower : ℤ := min ((HahnModule.of ℂ).symm (right vector)).order
      (orders.min' (by
        apply Finset.image_nonempty.mpr
        exact ⟨0, Finset.mem_range.mpr (by omega)⟩))
    refine ⟨lower, ?_⟩
    intro power member
    by_contra notLower
    have small : power < lower := lt_of_not_ge notLower
    have firstZero : ∀ offset : ℕ,
        (left [[-(offset : ℤ) - 1]]) ((right [[-power - 1 + offset]]) vector) = 0 := by
      intro offset
      have vanish : (right [[-power - 1 + offset]]) vector = 0 := by
        apply VertexOperator.ncoeff_eq_zero_of_lt_order
        dsimp [lower] at small
        omega
      simp [vanish]
    have secondZero : ∀ offset : ℕ,
        (right [[-power - 1 - offset - 1]]) ((left [[offset]]) vector) = 0 := by
      intro offset
      by_cases within : offset ≤ cutoff
      · have inOrders : ((HahnModule.of ℂ).symm
            (right ((left [[offset]]) vector))).order - offset - 1 ∈ orders := by
          exact Finset.mem_image.mpr ⟨offset, Finset.mem_range.mpr (by omega), rfl⟩
        have bound := Finset.min'_le orders _ inOrders
        apply VertexOperator.ncoeff_eq_zero_of_lt_order
        dsimp [lower] at small
        omega
      · have vanish : (left [[offset]]) vector = 0 := by
          apply VertexOperator.ncoeff_eq_zero_of_lt_order
          dsimp [cutoff] at within
          omega
        simp [vanish]
    exact member (by simp [coefficient, firstZero, secondZero])
  refine ⟨VertexOperator.of_coeff (fun power => coefficient (-power - 1)) bounded, ?_⟩
  intro index vector
  rw [VertexOperator.ncoeff_of_coeff]
  rw [show -(-index - 1) - 1 = index by omega]
  rfl

end D5.S3.VertexAlgebra.FieldNormalProduct

end

noncomputable section
/-
proof_shape: normalMinusOne_locality: content; dividedDerivative_locality: content
escape_witness: The geometric residue boundary converts the high polynomial
shift powers to the killed three-field discrepancy. Binomial cancellation
uses the sum of the three input locality orders independently of every vector.
Divided-derivative covariance of the annihilating polynomial increases its
order through a nontrivial finite-difference Leibniz calculation.
admission_basis: escape-witness
Classical source: Matsuo–Nagatomo, Proposition 1.5.5 and Theorem 5.4.1.
The statements concern formal operator fields, not physical spacetime.
-/

namespace D5.S3.VertexAlgebra.FieldNormalProductLocality

open D5.S3.VertexAlgebra.FieldNormalProduct
open scoped VertexOperator

universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

abbrev Triple (V : Type*) := ℤ → ℤ → ℤ → V

def shiftXY (distribution : Triple V) : Triple V :=
  fun first second third => distribution (first + 1) second third -
    distribution first (second + 1) third

def shiftYZ (distribution : Triple V) : Triple V :=
  fun first second third => distribution first (second + 1) third -
    distribution first second (third + 1)

def NegativeFinite (distribution : Triple V) : Prop :=
  ∀ first second third : ℤ,
    Function.HasFiniteSupport (fun offset : ℕ =>
      distribution (first - offset) (second + offset) third)

def PositiveFinite (distribution : Triple V) : Prop :=
  ∀ first second third : ℤ,
    Function.HasFiniteSupport (fun offset : ℕ =>
      distribution (first + offset) (second - offset) third)

noncomputable def residue (negative positive : Triple V) : ℤ → ℤ → V :=
  fun second third =>
    (∑ᶠ offset : ℕ, negative (-(offset : ℤ) - 1) (second + offset) third) +
    (∑ᶠ offset : ℕ, positive offset (second - offset - 1) third)

def pairSpace : Submodule ℂ (Triple V × Triple V) where
  carrier := {pair | NegativeFinite pair.1 ∧ PositiveFinite pair.2}
  zero_mem' := by constructor <;> intro first second third <;> simp [Function.HasFiniteSupport]
  add_mem' := by
    intro first second firstFinite secondFinite
    constructor
    · intro left middle right
      exact (firstFinite.1 left middle right).add (secondFinite.1 left middle right)
    · intro left middle right
      exact (firstFinite.2 left middle right).add (secondFinite.2 left middle right)
  smul_mem' := by
    intro scalar pair finite
    constructor
    · intro left middle right
      exact (finite.1 left middle right).smul_right (fun _ => scalar)
    · intro left middle right
      exact (finite.2 left middle right).smul_right (fun _ => scalar)

abbrev PairSpace (V : Type*) [AddCommGroup V] [Module ℂ V] := ↥(pairSpace (V := V))

noncomputable def deltaXY : Module.End ℂ (PairSpace V) where
  toFun pair := ⟨(shiftXY pair.val.1, shiftXY pair.val.2), by
    constructor
    · intro first second third
      simpa only [shiftXY, Pi.sub_def, add_sub_right_comm, add_assoc, add_left_comm, add_comm] using
        (pair.property.1 (first + 1) second third).sub
          (pair.property.1 first (second + 1) third)
    · intro first second third
      simpa only [shiftXY, Pi.sub_def, sub_add_eq_add_sub, add_assoc, add_left_comm, add_comm] using
        (pair.property.2 (first + 1) second third).sub
          (pair.property.2 first (second + 1) third)⟩
  map_add' first second := by
    apply Subtype.ext
    ext <;> simp [shiftXY] <;> abel
  map_smul' scalar pair := by
    apply Subtype.ext
    ext <;> simp [shiftXY, smul_sub]

noncomputable def deltaYZ : Module.End ℂ (PairSpace V) where
  toFun pair := ⟨(shiftYZ pair.val.1, shiftYZ pair.val.2), by
    constructor
    · intro first second third
      simpa only [shiftYZ, Pi.sub_def, sub_add_eq_add_sub, add_assoc, add_left_comm, add_comm] using
        (pair.property.1 first (second + 1) third).sub
          (pair.property.1 first second (third + 1))
    · intro first second third
      simpa only [shiftYZ, Pi.sub_def, sub_add_eq_add_sub, add_assoc, add_left_comm, add_comm] using
        (pair.property.2 first (second + 1) third).sub
          (pair.property.2 first second (third + 1))⟩
  map_add' first second := by
    apply Subtype.ext
    ext <;> simp [shiftYZ] <;> abel
  map_smul' scalar pair := by
    apply Subtype.ext
    ext <;> simp [shiftYZ, smul_sub]

noncomputable def res : PairSpace V →ₗ[ℂ] (ℤ → ℤ → V) where
  toFun pair := residue pair.val.1 pair.val.2
  map_add' first second := by
    funext left right
    dsimp [residue]
    have negativeFinite (pair : PairSpace V) : Function.HasFiniteSupport
        (fun offset : ℕ => pair.val.1 (-(offset : ℤ) - 1) (left + offset) right) := by
      simpa only [show ∀ offset : ℕ, (-1 : ℤ) - offset = -(offset : ℤ) - 1 by
        intro offset; omega] using pair.property.1 (-1) left right
    have positiveFinite (pair : PairSpace V) : Function.HasFiniteSupport
        (fun offset : ℕ => pair.val.2 offset (left - offset - 1) right) := by
      simpa only [zero_add, sub_right_comm] using pair.property.2 0 (left - 1) right
    rw [finsum_add_distrib (negativeFinite first) (negativeFinite second),
      finsum_add_distrib (positiveFinite first) (positiveFinite second)]
    abel
  map_smul' scalar pair := by
    funext left right
    dsimp [residue]
    have negativeFinite : Function.HasFiniteSupport
        (fun offset : ℕ => pair.val.1 (-(offset : ℤ) - 1) (left + offset) right) := by
      simpa only [show ∀ offset : ℕ, (-1 : ℤ) - offset = -(offset : ℤ) - 1 by
        intro offset; omega] using pair.property.1 (-1) left right
    have positiveFinite : Function.HasFiniteSupport
        (fun offset : ℕ => pair.val.2 offset (left - offset - 1) right) := by
      simpa only [zero_add, sub_right_comm] using pair.property.2 0 (left - 1) right
    rw [← smul_finsum' scalar negativeFinite, ← smul_finsum' scalar positiveFinite, smul_add]

def delta (distribution : ℤ → ℤ → V) : ℤ → ℤ → V :=
  fun first second => distribution (first + 1) second - distribution first (second + 1)

def plainXY : Module.End ℂ (Triple V) where
  toFun := shiftXY
  map_add' first second := by funext left middle right; simp [shiftXY]; abel
  map_smul' scalar value := by funext left middle right; simp [shiftXY, smul_sub]

def plainYZ : Module.End ℂ (Triple V) where
  toFun := shiftYZ
  map_add' first second := by funext left middle right; simp [shiftYZ]; abel
  map_smul' scalar value := by funext left middle right; simp [shiftYZ, smul_sub]

def discrepancy : PairSpace V →ₗ[ℂ] Triple V where
  toFun pair := pair.val.1 - pair.val.2
  map_add' first second := by funext left middle right; simp; abel
  map_smul' scalar value := by funext left middle right; simp [smul_sub]

def commutator (first second : VertexOperator ℂ V) : ℤ → ℤ → Module.End ℂ V :=
  fun left right => (first [[left]]) * (second [[right]]) -
    (second [[right]]) * (first [[left]])

noncomputable def pairAC (first second third : VertexOperator ℂ V) (vector : V) : PairSpace V := by
  have increasingFinite (operator : VertexOperator ℂ V) (start : ℤ) (vector : V) :
      Function.HasFiniteSupport (fun offset : ℕ => (operator [[start + offset]]) vector) := by
    refine BddAbove.finite (bddAbove_def.mpr ?_)
    refine ⟨(-((HahnModule.of ℂ).symm (operator vector)).order - start).toNat, ?_⟩
    intro offset member
    contrapose! member
    rw [Function.notMem_support]
    apply VertexOperator.ncoeff_eq_zero_of_lt_order
    omega
  exact ⟨(fun left middle right => commutator first third left right ((second [[middle]]) vector),
    fun left middle right => (second [[middle]]) (commutator first third left right vector)), by
    constructor
    · intro left middle right
      refine (increasingFinite second middle vector).subset ?_
      intro offset member vanish
      change (second [[middle + offset]]) vector = 0 at vanish
      apply member
      change commutator first third (left - offset) right
        ((second [[middle + offset]]) vector) = 0
      rw [vanish, map_zero]
    · intro left middle right
      have firstFinite := increasingFinite first left ((third [[right]]) vector)
      have secondFinite := (increasingFinite first left vector).comp
        ((third [[right]]).map_zero)
      have finite := firstFinite.sub secondFinite
      refine finite.subset ?_
      intro offset member vanish
      apply member
      have zero : commutator first third (left + offset) right vector = 0 := vanish
      change (second [[middle - offset]]) (commutator first third (left + offset) right vector) = 0
      rw [zero, map_zero]⟩

noncomputable def pairBC (first second third : VertexOperator ℂ V) (vector : V) : PairSpace V := by
  have increasingFinite (operator : VertexOperator ℂ V) (start : ℤ) (vector : V) :
      Function.HasFiniteSupport (fun offset : ℕ => (operator [[start + offset]]) vector) := by
    refine BddAbove.finite (bddAbove_def.mpr ?_)
    refine ⟨(-((HahnModule.of ℂ).symm (operator vector)).order - start).toNat, ?_⟩
    intro offset member
    contrapose! member
    rw [Function.notMem_support]
    apply VertexOperator.ncoeff_eq_zero_of_lt_order
    omega
  exact ⟨(fun left middle right => (first [[left]]) (commutator second third middle right vector),
    fun left middle right => commutator second third middle right ((first [[left]]) vector)), by
    constructor
    · intro left middle right
      have firstFinite := increasingFinite second middle ((third [[right]]) vector)
      have secondFinite := (increasingFinite second middle vector).comp
        ((third [[right]]).map_zero)
      have finite := firstFinite.sub secondFinite
      refine finite.subset ?_
      intro offset member vanish
      apply member
      have zero : commutator second third (middle + offset) right vector = 0 := vanish
      change (first [[left - offset]]) (commutator second third (middle + offset) right vector) = 0
      rw [zero, map_zero]
    · intro left middle right
      refine (increasingFinite first left vector).subset ?_
      intro offset member vanish
      change (first [[left + offset]]) vector = 0 at vanish
      apply member
      change commutator second third (middle - offset) right
        ((first [[left + offset]]) vector) = 0
      rw [vanish, map_zero]⟩

noncomputable def triplePair (first second third : VertexOperator ℂ V) (vector : V) : PairSpace V :=
  pairAC first second third vector + pairBC first second third vector

def projectionFirst : PairSpace V →ₗ[ℂ] Triple V where
  toFun pair := pair.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projectionSecond : PairSpace V →ₗ[ℂ] Triple V where
  toFun pair := pair.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def deltaEnd : Module.End ℂ (ℤ → ℤ → Module.End ℂ V) where
  toFun := delta
  map_add' first second := by funext left right; simp [delta]; abel
  map_smul' scalar value := by funext left right; simp [delta, smul_sub]

def liftAC (second : VertexOperator ℂ V) (vector : V) (leftFactor : Bool) :
    (ℤ → ℤ → Module.End ℂ V) →ₗ[ℂ] Triple V where
  toFun distribution := fun left middle right =>
    if leftFactor then distribution left right ((second [[middle]]) vector)
    else (second [[middle]]) (distribution left right vector)
  map_add' _ _ := by funext left middle right; split <;> simp
  map_smul' _ _ := by funext left middle right; split <;> simp

def liftBC (first : VertexOperator ℂ V) (vector : V) (leftFactor : Bool) :
    (ℤ → ℤ → Module.End ℂ V) →ₗ[ℂ] Triple V where
  toFun distribution := fun left middle right =>
    if leftFactor then (first [[left]]) (distribution middle right vector)
    else distribution middle right ((first [[left]]) vector)
  map_add' _ _ := by funext left middle right; split <;> simp
  map_smul' _ _ := by funext left middle right; split <;> simp

def liftAB (third : VertexOperator ℂ V) (vector : V) (leftFactor : Bool) :
    (ℤ → ℤ → Module.End ℂ V) →ₗ[ℂ] Triple V where
  toFun distribution := fun left middle right =>
    if leftFactor then distribution left middle ((third [[right]]) vector)
    else (third [[right]]) (distribution left middle vector)
  map_add' _ _ := by funext left middle right; split <;> simp
  map_smul' _ _ := by funext left middle right; split <;> simp

def evaluate (vector : V) : (ℤ → ℤ → Module.End ℂ V) →ₗ[ℂ] (ℤ → ℤ → V) where
  toFun distribution := fun first second => distribution first second vector
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def plainDelta : Module.End ℂ (ℤ → ℤ → V) where
  toFun := delta
  map_add' first second := by funext left right; simp [delta]; abel
  map_smul' scalar value := by funext left right; simp [delta, smul_sub]

def weighted (distribution : ℤ → ℤ → Module.End ℂ V) : ℤ → ℤ → Module.End ℂ V :=
  fun first second => -(first : ℂ) • distribution (first - 1) second

private theorem residueXY (negative positive : Triple V)
    (negativeFinite : NegativeFinite negative) (positiveFinite : PositiveFinite positive)
    (second third : ℤ) :
    residue (shiftXY negative) (shiftXY positive) second third =
      negative 0 second third - positive 0 second third := by
  classical
  let zeroSucc : Option ℕ ≃ ℕ := {
    toFun value := match value with | none => 0 | some offset => offset + 1
    invFun value := match value with | 0 => none | offset + 1 => some offset
    left_inv value := by cases value <;> rfl
    right_inv value := by cases value <;> rfl }
  have splitSum (term : ℕ → V) (finite : Function.HasFiniteSupport term) :
      ∑ᶠ offset : ℕ, term offset = term 0 + ∑ᶠ offset : ℕ, term (offset + 1) := by
    rw [← finsum_comp_equiv zeroSucc, finsum_option]
    · rfl
    · exact finite.fun_comp_of_injective (g := fun offset : ℕ => offset + 1)
        (fun first second equality => Nat.add_right_cancel equality)
  have negativeFirst : Function.HasFiniteSupport
      (fun offset : ℕ => negative (-(offset : ℤ)) (second + offset) third) := by
    simpa using negativeFinite 0 second third
  have negativeSecond : Function.HasFiniteSupport
      (fun offset : ℕ => negative (-(offset : ℤ) - 1) (second + offset + 1) third) := by
    simpa only [show ∀ offset : ℕ, (-1 : ℤ) - offset = -(offset : ℤ) - 1 by
      intro offset; omega, add_assoc, add_left_comm, add_comm] using negativeFinite (-1)
        (second + 1) third
  have positiveFirst : Function.HasFiniteSupport
      (fun offset : ℕ => positive ((offset : ℤ) + 1) (second - offset - 1) third) := by
    simpa only [add_comm, sub_right_comm] using positiveFinite 1 (second - 1) third
  have positiveSecond : Function.HasFiniteSupport
      (fun offset : ℕ => positive offset (second - offset) third) := by
    simpa using positiveFinite 0 second third
  unfold residue shiftXY
  simp_rw [show ∀ offset : ℕ, -(offset : ℤ) - 1 + 1 = -(offset : ℤ) by intro offset; omega,
    show ∀ offset : ℕ, second - offset - 1 + 1 = second - offset by intro offset; omega]
  rw [finsum_sub_distrib negativeFirst negativeSecond,
    finsum_sub_distrib positiveFirst positiveSecond,
    splitSum _ negativeFirst, splitSum _ positiveSecond]
  have negativeShift : (fun offset : ℕ => negative (-((offset + 1 : ℕ) : ℤ))
      (second + (offset + 1 : ℕ)) third) =
      (fun offset : ℕ => negative (-(offset : ℤ) - 1) (second + offset + 1) third) := by
    funext offset
    push_cast
    congr 1 <;> omega
  have positiveShift : (fun offset : ℕ => positive ((offset + 1 : ℕ) : ℤ)
      (second - (offset + 1 : ℕ)) third) =
      (fun offset : ℕ => positive ((offset : ℤ) + 1) (second - offset - 1) third) := by
    funext offset
    push_cast
    congr 1; omega
  rw [negativeShift, positiveShift]
  simp only [Nat.cast_zero, neg_zero, add_zero, sub_zero]
  abel
private theorem shiftsCommute : Commute (deltaXY (V := V)) deltaYZ := by
  apply LinearMap.ext
  intro pair
  apply Subtype.ext
  ext <;> simp [deltaXY, deltaYZ, shiftXY, shiftYZ] <;> abel
private theorem residueYZ (pair : PairSpace V) : res (deltaYZ pair) = delta (res pair) := by
  funext left right
  dsimp [res, residue, deltaYZ, shiftYZ, delta]
  have negativeFinite (left right : ℤ) : Function.HasFiniteSupport
      (fun offset : ℕ => pair.val.1 (-(offset : ℤ) - 1) (left + offset) right) := by
    simpa only [show ∀ offset : ℕ, (-1 : ℤ) - offset = -(offset : ℤ) - 1 by
      intro offset; omega] using pair.property.1 (-1) left right
  have positiveFinite (left right : ℤ) : Function.HasFiniteSupport
      (fun offset : ℕ => pair.val.2 offset (left - offset - 1) right) := by
    simpa only [zero_add, sub_right_comm] using pair.property.2 0 (left - 1) right
  have forwardIndex (offset : ℕ) : left + (offset : ℤ) + 1 = (left + 1) + offset := by omega
  have reverseIndex (offset : ℕ) :
      left - (offset : ℤ) - 1 + 1 = (left + 1) - offset - 1 := by omega
  simp_rw [forwardIndex, reverseIndex]
  rw [finsum_sub_distrib (negativeFinite (left + 1) right) (negativeFinite left (right + 1)),
    finsum_sub_distrib (positiveFinite (left + 1) right) (positiveFinite left (right + 1))]
  abel
private theorem discrepancyXY (pair : PairSpace V) :
    discrepancy (deltaXY pair) = plainXY (discrepancy pair) := by
  funext left middle right
  dsimp [discrepancy, deltaXY, plainXY, shiftXY]
  abel
private theorem discrepancyYZ (pair : PairSpace V) :
    discrepancy (deltaYZ pair) = plainYZ (discrepancy pair) := by
  funext left middle right
  dsimp [discrepancy, deltaYZ, plainYZ, shiftYZ]
  abel
private theorem intertwiningPowers {M W : Type u} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup W] [Module ℂ W] (first : Module.End ℂ M) (second : Module.End ℂ W)
    (linear : M →ₗ[ℂ] W) (law : ∀ vector, linear (first vector) = second (linear vector))
    (order : ℕ) (vector : M) : linear ((first ^ order) vector) =
      (second ^ order) (linear vector) := by
  simpa only [Module.End.pow_apply] using
    (Function.Semiconj.iterate_right law order vector)

private theorem cancellationBound (pair : PairSpace V) (firstOrder secondOrder thirdOrder : ℕ)
    (annihilated : ((((deltaXY : Module.End ℂ (PairSpace V)) + deltaYZ) ^ firstOrder *
      deltaYZ ^ secondOrder : Module.End ℂ (PairSpace V))) pair = 0)
    (discrepancyKilled : discrepancy ((deltaXY ^ thirdOrder) pair) = 0) :
    delta^[firstOrder + secondOrder + thirdOrder] (res pair) = 0 := by
  let first : Module.End ℂ (PairSpace V) := deltaXY
  let second : Module.End ℂ (PairSpace V) := deltaYZ
  let combined := first + second
  have commuting : Commute first second := shiftsCommute
  have combinedCommute : Commute combined first := (Commute.refl first).add_left commuting.symm
  have firstCombined : Commute first combined := combinedCommute.symm
  have low (degree : ℕ) (large : firstOrder ≤ degree) :
      (combined ^ degree * second ^ secondOrder) pair = 0 := by
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le large
    rw [pow_add, (Commute.refl combined).pow_pow _ _ |>.eq]
    rw [mul_assoc, Module.End.mul_apply, annihilated, map_zero]
  have high (degree power : ℕ) (large : thirdOrder + 1 ≤ power) :
      res ((combined ^ degree * first ^ power * second ^ secondOrder) pair) = 0 := by
    obtain ⟨extra, powerEquality⟩ := Nat.exists_eq_add_of_le large
    have reorder : combined ^ degree * first ^ power * second ^ secondOrder =
        first * (combined ^ degree * first ^ extra * second ^ secondOrder) * first ^
          thirdOrder := by
      rw [powerEquality]
      rw [show thirdOrder + 1 + extra = 1 + extra + thirdOrder by omega, pow_add,
        pow_add, pow_one]
      calc
        _ = first * (combined ^ degree * first ^ extra * first ^ thirdOrder) *
            second ^ secondOrder := by
              rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
                (combinedCommute.pow_left degree).eq]
              simp only [mul_assoc]
        _ = (first * (combined ^ degree * first ^ extra)) *
            (first ^ thirdOrder * second ^ secondOrder) := by simp only [mul_assoc]
        _ = _ := by
          rw [(commuting.pow_pow thirdOrder secondOrder).eq]
          simp only [mul_assoc]
    rw [reorder]
    let value := (combined ^ degree * first ^ extra * second ^ secondOrder)
      ((first ^ thirdOrder) pair)
    change residue (shiftXY value.val.1) (shiftXY value.val.2) = _
    funext left right
    rw [residueXY]
    · have vanished : discrepancy
          ((combined ^ degree * first ^ extra * second ^ secondOrder)
            ((first ^ thirdOrder) pair)) = 0 := by
        simp only [Module.End.mul_apply]
        have combinedLaw (value : PairSpace V) : discrepancy (combined value) =
            ((plainXY + plainYZ : Module.End ℂ (Triple V))) (discrepancy value) := by
          change discrepancy (deltaXY value + deltaYZ value) =
            plainXY (discrepancy value) + plainYZ (discrepancy value)
          rw [map_add, discrepancyXY, discrepancyYZ]
        rw [intertwiningPowers combined (plainXY + plainYZ) discrepancy combinedLaw,
          intertwiningPowers first plainXY discrepancy discrepancyXY,
          intertwiningPowers second plainYZ discrepancy discrepancyYZ,
          discrepancyKilled, map_zero, map_zero, map_zero]
      have atCoefficient := congrFun (congrFun (congrFun vanished 0) left) right
      exact atCoefficient
    · exact ((combined ^ degree * first ^ extra * second ^ secondOrder)
        ((first ^ thirdOrder) pair)).property.1
    · exact ((combined ^ degree * first ^ extra * second ^ secondOrder)
        ((first ^ thirdOrder) pair)).property.2
  have cancellation : res ((second ^ (firstOrder + thirdOrder) * second ^ secondOrder) pair)
    = 0 := by
    have minusCommute : Commute combined (-first) := by
      apply LinearMap.ext
      intro value
      have law := congrArg (fun operator : Module.End ℂ (PairSpace V) => operator value)
        combinedCommute.eq
      simpa only [Module.End.mul_apply, LinearMap.neg_apply, map_neg] using congrArg Neg.neg law
    have expansion := minusCommute.add_pow (firstOrder + thirdOrder)
    have sumEquality : second ^ (firstOrder + thirdOrder) =
        ∑ degree ∈ Finset.range (firstOrder + thirdOrder + 1),
          combined ^ degree * (-first) ^ (firstOrder + thirdOrder - degree) *
            (firstOrder + thirdOrder).choose degree := by
      have difference : combined + -first = second := by dsimp [combined]; abel
      rw [difference] at expansion
      exact expansion
    rw [sumEquality, Finset.sum_mul, LinearMap.sum_apply, map_sum]
    apply Finset.sum_eq_zero
    intro degree member
    have bound : degree ≤ firstOrder + thirdOrder := by simpa using Finset.mem_range.mp member
    have sign (order : ℕ) : (-first) ^ order = ((-1 : ℂ) ^ order) • first ^ order := by
      induction order with
      | zero => simp
      | succ order inductionHypothesis =>
        rw [pow_succ', inductionHypothesis, pow_succ']
        apply LinearMap.ext
        intro value
        simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.smul_apply,
          mul_smul, neg_one_smul, map_smul]
        simp only [pow_succ', Module.End.mul_apply, smul_neg]
    rw [sign, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      LinearMap.smul_apply, map_smul]
    simp only [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul]
    by_cases large : firstOrder ≤ degree
    · have vanish : (combined ^ degree * first ^ (firstOrder + thirdOrder - degree) *
          second ^ secondOrder) pair = 0 := by
        rw [(combinedCommute.pow_pow _ _).eq, mul_assoc, Module.End.mul_apply]
        rw [low degree large, map_zero]
      have atCoefficient := congrArg (fun value => res value) vanish
      simp only [map_zero] at atCoefficient
      simp only [Module.End.mul_apply] at atCoefficient
      simp only [atCoefficient, smul_zero]
    · have vanish := high degree (firstOrder + thirdOrder - degree) (by omega)
      simp only [Module.End.mul_apply] at vanish
      simp only [vanish, smul_zero]
  have residuePowers (order : ℕ) (value : PairSpace V) :
      res ((second ^ order) value) = delta^[order] (res value) := by
    induction order with
    | zero => simp
    | succ order inductionHypothesis =>
      rw [pow_succ', Module.End.mul_apply, residueYZ, inductionHypothesis,
        Function.iterate_succ_apply']
  rw [← residuePowers]
  rw [show firstOrder + secondOrder + thirdOrder = firstOrder + thirdOrder + secondOrder by omega,
    pow_add]
  exact cancellation

end D5.S3.VertexAlgebra.FieldNormalProductLocality

end

noncomputable section
/-!
The forward difference and its finite shift expansion are Mathlib suppliers
(Apache 2.0; the authors are recorded in Algebra/Group/ForwardDiff).
Ring.choose is Mathlib's binomial-ring coefficient, including negative inputs.
The extra argument here extends finite Newton reconstruction to all integers.
The diagonal recurrence is the one used by the Banach-valued contact proof;
it is not a statement about operator closures.

proof_shape: int_newton_of_fwdDiff_iter_eq_zero: content; delta_newton: content
admission_basis: escape-witness
escape_witness: Pascal's integer recursion and two-sided induction reconstruct
every diagonal; the contact consumer uses these values and their norm bound.
-/

noncomputable section
open scoped BigOperators
open Finset Function

namespace D5.S3.VertexAlgebra.Analysis.IntegerNewton
open D5.S3.VertexAlgebra.FieldNormalProductLocality (delta)

section Additive
variable {V : Type*} [AddCommGroup V]

/-- A sequence killed by its N-th difference is its finite Newton polynomial,
also at negative integers. For N = 0 both sides are zero. -/
theorem int_newton_of_fwdDiff_iter_eq_zero (q : ℤ → V) (N : ℕ)
    (hq : (fwdDiff (1 : ℤ))^[N] q = 0) (m : ℤ) :
    q m = ∑ j ∈ range N,
      (Ring.choose m j : ℤ) • ((fwdDiff (1 : ℤ))^[j] q) 0 := by
  induction N generalizing q m with
  | zero =>
    have hz : q = 0 := by simpa using hq
    simp [hz]
  | succ N ih =>
    let d : ℤ → V := fwdDiff (1 : ℤ) q
    have hd : (fwdDiff (1 : ℤ))^[N] d = 0 := by
      simpa only [d, Function.iterate_succ_apply] using hq
    let p : ℤ → V := fun x => q 0 + ∑ j ∈ range N,
      (Ring.choose x (j+1) : ℤ) • ((fwdDiff (1 : ℤ))^[j] d) 0
    have hp0 : p 0 = q 0 := by simp [p]
    have hpstep (x : ℤ) : p (x+1) = p x + d x := by
      rw [ih d hd x]
      dsimp only [p]
      simp_rw [Ring.choose_succ_succ, add_smul]
      rw [sum_add_distrib]
      abel
    have hqstep (x : ℤ) : q (x+1) = q x + d x := by
      dsimp [d, fwdDiff]
      abel
    have hqp (x : ℤ) : q x = p x := by
      refine Int.induction_on x hp0.symm ?_ ?_
      · intro i hi
        rw [hqstep, hpstep, hi]
      · intro i hi
        have hi' : q ((-(i : ℤ)-1)+1) = p ((-(i : ℤ)-1)+1) := by
          simpa using hi
        rw [hqstep, hpstep] at hi'
        exact add_right_cancel hi'
    calc
      q m = p m := hqp m
      _ = (∑ j ∈ range N,
          (Ring.choose m (j+1) : ℤ) • ((fwdDiff (1 : ℤ))^[j] d) 0) + q 0 := by
        dsimp only [p]
        abel
      _ = ∑ j ∈ range (N+1),
          (Ring.choose m j : ℤ) • ((fwdDiff (1 : ℤ))^[j] q) 0 := by
        rw [sum_range_succ']
        simp only [Ring.choose_zero_right, one_smul, Function.iterate_zero, id_eq]
        congr 1

private theorem diagonal_difference (C : ℤ → ℤ → V) (t m : ℤ) (j : ℕ) :
    ((fwdDiff (1 : ℤ))^[j] (fun x => C x (t-x))) m =
      (delta^[j] C) m (t-m-j) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change
      ((fwdDiff (1 : ℤ))^[j] (fun x => C x (t-x))) (m+1) -
          ((fwdDiff (1 : ℤ))^[j] (fun x => C x (t-x))) m =
        (delta^[j] C) (m+1) (t-m-(j+1 : ℕ)) -
          (delta^[j] C) m (t-m-(j+1 : ℕ)+1)
    rw [ih, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    congr 1 <;> congr 1 <;> ring

/-- Finite contact coefficients, expressed using the original C values. -/
def contactCoefficient (C : ℤ → ℤ → V) (j : ℕ) (t : ℤ) : V :=
  ∑ i ∈ range (j+1),
    ((-1 : ℤ)^(j-i) * (j.choose i : ℤ)) • C i (t-i)

private theorem contactCoefficient_eq_difference (C : ℤ → ℤ → V)
    (j : ℕ) (t : ℤ) :
    contactCoefficient C j t =
      ((fwdDiff (1 : ℤ))^[j] (fun x => C x (t-x))) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp [contactCoefficient]

end Additive

section ChooseBound

/-- The descending-factorial recursion, shared by the norm and Fourier proofs. -/
theorem choose_succ_mul {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (x : 𝕜) (j : ℕ) :
    (j+1 : 𝕜) * Ring.choose x (j+1) = (x-j) * Ring.choose x j := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose x (j+1)
  rw [descPochhammer_succ_right, Polynomial.smeval_mul,
    Ring.descPochhammer_eq_factorial_smul_choose] at h
  simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_one, pow_zero, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_one, one_mul, Int.cast_natCast] at h
  have hj : (j.factorial : 𝕜) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  apply mul_left_cancel₀ hj
  calc
    _ = ((j+1 : 𝕜) * j.factorial) * Ring.choose x (j+1) := by ring
    _ = (j.factorial * Ring.choose x j) * (x-j) := h.symm
    _ = _ := by ring

end ChooseBound
end D5.S3.VertexAlgebra.Analysis.IntegerNewton
end

end

noncomputable section
/-!
Reflected row extensions, with denominator cancellation before modular reduction.

admission_basis: open-problem-resolution (#31218).
proof_shape: triangle: content (the source recursion); a: bind-only (consumed by result);
result: content. The live new inference constructs integral row extensions, identifies
source interior values, and proves the pointwise all-modulus row transfer E_shift.
No helper is an independent open-problem result or a separate admission witness.
The sole direct frozen theorem supplier is
D5/S3/VertexAlgebra/Analysis/IntegerNewton.int_newton_of_fwdDiff_iter_eq_zero,
module statement_id sha256:9b6a04e2c8ddf2b06b173b77c64a5f485394d4901052055670b2f498ffd73027.
It is applied directly in S_difference and factorial_integral. The remaining
external suppliers are the pinned Mathlib imports. No third-party code is transplanted.
-/

noncomputable section
open Finset Polynomial Function

namespace D5.S3.Arith.Congruence.ReflectedRows.KurkovWeightedEntringerDivisibility

/-- The literal source triangle; values beyond the row are auxiliary. -/
def triangle : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _n + 1, 0 => 0
  | n + 1, 1 => triangle n n
  | n + 1, k + 2 => triangle (n + 1) (k + 1) + (n - 1) * triangle n (n - (k + 1))
termination_by n k => (n, k)

/-- A386381, with its index-zero term equal to one. -/
def a (n : ℕ) : ℕ := triangle n n

private def B (j : ℕ) : ℚ[X] := (j.factorial : ℚ)⁻¹ • descPochhammer ℚ j

private theorem B_eval (j : ℕ) (x : ℤ) :
    (B j).eval (x : ℚ) = (Ring.choose x j : ℤ) := by
  rw [B, eval_smul, ← descPochhammer_eval_cast]
  rw [Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose]
  simp only [nsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  field_simp

private theorem B_degree (j : ℕ) : (B j).natDegree ≤ j := by
  exact (natDegree_smul_le _ _).trans (by rw [descPochhammer_natDegree])

private theorem ext_int {p q : ℚ[X]} (h : ∀ z : ℤ, p.eval (z : ℚ) = q.eval (z : ℚ)) : p = q := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Int.cast_injective (α := ℚ))).mono
  rintro _ ⟨z, rfl⟩
  exact h z

private theorem diff_vanish (p : ℚ[X]) (r : ℕ) (hr : p.natDegree < r) :
    (fwdDiff (1 : ℤ))^[r] (fun z : ℤ => p.eval (z : ℚ)) = 0 := by
  funext z
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hr) (z : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at h ⊢
  simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, nsmul_eq_mul, mul_one,
    Pi.zero_apply] using h

private def S (N : ℤ) (p : ℚ[X]) : ℚ[X] :=
  let g := p.comp (C (N : ℚ) - X)
  ∑ j ∈ range (g.natDegree + 1),
    C (((fwdDiff (1 : ℤ))^[j] (fun z : ℤ => g.eval (z : ℚ))) 0) *
      ((B (j + 1)).comp (X + 1) - C ((B (j + 1)).eval 2))

private theorem S_anchor (N : ℤ) (p : ℚ[X]) : (S N p).eval 1 = 0 := by
  simp [S, eval_finsetSum, show (1 : ℚ) + 1 = 2 by norm_num]

private theorem S_difference (N x : ℤ) (p : ℚ[X]) :
    (S N p).eval (x : ℚ) - (S N p).eval ((x - 1 : ℤ) : ℚ) =
      p.eval ((N - x : ℤ) : ℚ) := by
  let g := p.comp (C (N : ℚ) - X)
  have hn := D5.S3.VertexAlgebra.Analysis.IntegerNewton.int_newton_of_fwdDiff_iter_eq_zero
    (fun z : ℤ => g.eval (z : ℚ)) (g.natDegree + 1)
    (diff_vanish g _ (Nat.lt_succ_self _)) x
  have hb (j : ℕ) :
      ((B (j + 1)).comp (X + 1) - C ((B (j + 1)).eval 2)).eval (x : ℚ) -
      ((B (j + 1)).comp (X + 1) - C ((B (j + 1)).eval 2)).eval ((x - 1 : ℤ) : ℚ) =
        (Ring.choose x j : ℤ) := by
    simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C]
    rw [show (x : ℚ) + 1 = ((x + 1 : ℤ) : ℚ) by push_cast; rfl,
      show ((x - 1 : ℤ) : ℚ) + 1 = (x : ℚ) by push_cast; ring,
      B_eval, B_eval, Ring.choose_succ_succ]
    push_cast
    ring
  dsimp only [S]
  simp only [eval_finsetSum, eval_mul, eval_C, ← sum_sub_distrib, ← mul_sub, hb]
  simpa [g, zsmul_eq_mul, mul_comm] using hn.symm

private theorem S_degree (N : ℤ) (p : ℚ[X]) : (S N p).natDegree ≤ p.natDegree + 1 := by
  dsimp only [S]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hg : (p.comp (C (N : ℚ) - X)).natDegree ≤ p.natDegree := by
    have hl : (C (N : ℚ) - X).natDegree ≤ 1 := by
      simpa using (natDegree_sub_le (C (N : ℚ)) X)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hl).trans (by simp))
  have hj' : j + 1 ≤ p.natDegree + 1 := by have := mem_range.mp hj; omega
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_comp_le.trans (by first | simpa using B_degree (j + 1) | (rw [show ((X : ℚ[X]) + 1).natDegree = 1 by simpa using Polynomial.natDegree_X_add_C (1 : ℚ), mul_one]; exact B_degree (j + 1)))).trans hj'
  · simp

private def IntegerValued (p : ℚ[X]) : Prop :=
  ∃ f : ℤ → ℤ, ∀ z : ℤ, p.eval (z : ℚ) = (f z : ℚ)

private theorem diff_cast (f : ℤ → ℤ) (j : ℕ) (x : ℤ) :
    ((fwdDiff (1 : ℤ))^[j] (fun z : ℤ => (f z : ℚ))) x =
      (((fwdDiff (1 : ℤ))^[j] f) x : ℚ) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [iterate_succ_apply', fwdDiff, ih, Int.cast_sub]

private theorem S_integerValued (N : ℤ) {p : ℚ[X]} (hp : IntegerValued p) :
    IntegerValued (S N p) := by
  obtain ⟨f, hf⟩ := hp
  let g := p.comp (C (N : ℚ) - X)
  let F : ℤ → ℤ := fun z => f (N - z)
  have hF : (fun z : ℤ => g.eval (z : ℚ)) = fun z : ℤ => (F z : ℚ) := by
    funext z
    simpa [g, F] using hf (N - z)
  refine ⟨fun x => ∑ j ∈ range (g.natDegree + 1),
    ((fwdDiff (1 : ℤ))^[j] F) 0 *
      (Ring.choose (x + 1) (j + 1) - Ring.choose (2 : ℤ) (j + 1)), ?_⟩
  intro x
  dsimp only [S]
  change (∑ j ∈ range (g.natDegree + 1),
    C (((fwdDiff (1 : ℤ))^[j] (fun z : ℤ => g.eval (z : ℚ))) 0) *
      ((B (j + 1)).comp (X + 1) - C ((B (j + 1)).eval 2))).eval (x : ℚ) = _
  simp only [eval_finsetSum, eval_mul, eval_C, eval_sub, eval_comp, eval_add,
    eval_X, eval_one, hF, diff_cast, Int.cast_sum, Int.cast_mul, Int.cast_sub]
  apply sum_congr rfl
  intro j hj
  rw [show (x : ℚ) + 1 = ((x + 1 : ℤ) : ℚ) by push_cast; rfl, B_eval]
  have h2 := B_eval (j + 1) 2
  norm_num only [Int.cast_ofNat] at h2
  rw [h2]

private def Integral (p : ℚ[X]) : Prop :=
  ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = p

private theorem factorial_integral (j : ℕ) {p : ℚ[X]}
    (hd : p.natDegree ≤ j) (hp : IntegerValued p) :
    Integral ((j.factorial : ℚ) • p) := by
  obtain ⟨f, hf⟩ := hp
  have hfun : (fun z : ℤ => p.eval (z : ℚ)) = fun z : ℤ => (f z : ℚ) := funext hf
  refine ⟨∑ i ∈ range (j + 1),
    C ((((fwdDiff (1 : ℤ))^[i] f) 0) * (j.factorial / i.factorial : ℕ)) *
      descPochhammer ℤ i, ?_⟩
  apply ext_int
  intro z
  have hn := D5.S3.VertexAlgebra.Analysis.IntegerNewton.int_newton_of_fwdDiff_iter_eq_zero
    (fun z : ℤ => p.eval (z : ℚ)) (j + 1)
    (diff_vanish p _ (by omega)) z
  rw [hfun] at hn
  simp only [diff_cast, zsmul_eq_mul] at hn
  simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, descPochhammer_map,
    eval_finsetSum, eval_mul, eval_C, Int.coe_castRingHom, Int.cast_mul,
    Int.cast_natCast, eval_smul, smul_eq_mul]
  rw [hn, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ j := by have := mem_range.mp hi; omega
  have he : (j.factorial / i.factorial : ℕ) * i.factorial = j.factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi')
  have hc : ((j.factorial / i.factorial : ℕ) : ℚ) * i.factorial = j.factorial := by
    exact_mod_cast he
  rw [← descPochhammer_eval_cast, Polynomial.eval_eq_smeval,
    Ring.descPochhammer_eq_factorial_smul_choose]
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  calc
    _ = (((fwdDiff (1 : ℤ))^[i] f) 0 : ℚ) *
      (((j.factorial / i.factorial : ℕ) : ℚ) * i.factorial) * (Ring.choose z i : ℤ) := by ring
    _ = _ := by rw [hc]; ring

private def Q (N : ℤ) : ℕ → ℚ[X]
  | 0 => 1
  | j + 1 => S N (Q (N - 1) j)

private theorem Q_degree (N : ℤ) (j : ℕ) : (Q N j).natDegree ≤ j := by
  induction j generalizing N with
  | zero => simp [Q]
  | succ j ih => exact (S_degree N _).trans (Nat.succ_le_succ (ih (N - 1)))

private theorem Q_integerValued (N : ℤ) (j : ℕ) : IntegerValued (Q N j) := by
  induction j generalizing N with
  | zero => exact ⟨fun _ => 1, by simp [Q]⟩
  | succ j ih => exact S_integerValued N (ih (N - 1))

private theorem Q_integral (N : ℤ) (j : ℕ) :
    Integral ((j.factorial : ℚ) • Q N j) :=
  factorial_integral j (Q_degree N j) (Q_integerValued N j)

private def P (r : ℕ) : ℚ[X] :=
  ∑ j ∈ range (r + 1),
    ((r.descFactorial j * a (r + 1 - j) : ℕ) : ℚ) • Q (r + 2) j

private theorem P_integral (r : ℕ) : Integral (P r) := by
  let q := fun j => Classical.choose (Q_integral (r + 2) j)
  have hq (j : ℕ) : (q j).map (Int.castRingHom ℚ) = (j.factorial : ℚ) • Q (r + 2) j :=
    Classical.choose_spec (Q_integral (r + 2) j)
  refine ⟨∑ j ∈ range (r + 1), C ((r.choose j * a (r + 1 - j) : ℕ) : ℤ) * q j, ?_⟩
  simp only [P, Polynomial.map_sum]
  apply sum_congr rfl
  intro j hj
  rw [Polynomial.map_mul, map_C, hq, ← smul_eq_C_mul, smul_smul]
  congr 1
  simp only [Int.coe_castRingHom]
  push_cast
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

private theorem P_anchor (r : ℕ) : (P r).eval 1 = (a (r + 1) : ℚ) := by
  rw [P, sum_range_succ']
  simp [Q, eval_finsetSum, S_anchor]

private theorem P_difference (r : ℕ) (x : ℤ) :
    (P (r + 1)).eval (x : ℚ) - (P (r + 1)).eval ((x - 1 : ℤ) : ℚ) =
      (r + 1 : ℚ) * (P r).eval (((r : ℤ) + 3 - x : ℤ) : ℚ) := by
  rw [P, sum_range_succ']
  simp only [eval_add, eval_smul, smul_eq_mul, Q, eval_one,
    Nat.descFactorial_zero, one_mul, Nat.sub_zero, mul_one]
  rw [show ∀ u v c : ℚ, (u + c) - (v + c) = u - v by intros; ring]
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, ← sum_sub_distrib, ← mul_sub, S_difference]
  simp only [P, eval_finsetSum, eval_smul, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [Nat.succ_descFactorial_succ]
  have hn : r + 1 + 1 - (j + 1) = r + 1 - j := by omega
  simp only [hn, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hN : (r : ℤ) + 1 + 2 - 1 = (r : ℤ) + 2 := by ring
  have hX : ((r : ℤ) + 1 + 2 - x : ℤ) = (r : ℤ) + 3 - x := by ring
  rw [hN, hX]
  ring

private def rowPoly (r : ℕ) : ℤ[X] := Classical.choose (P_integral r)

private theorem rowPoly_cast_eval (r : ℕ) (x : ℤ) :
    (((rowPoly r).eval x : ℤ) : ℚ) = (P r).eval (x : ℚ) := by
  have h := Classical.choose_spec (P_integral r)
  rw [← h, eval_intCast_map]
  rfl

private theorem rowPoly_anchor (r : ℕ) : (rowPoly r).eval 1 = (a (r + 1) : ℤ) := by
  have h := P_anchor r
  have hc := rowPoly_cast_eval r 1
  norm_num only [Int.cast_one] at hc
  rw [← hc] at h
  exact_mod_cast h

private theorem rowPoly_difference (r : ℕ) (x : ℤ) :
    (rowPoly (r + 1)).eval x - (rowPoly (r + 1)).eval (x - 1) =
      (r + 1 : ℤ) * (rowPoly r).eval ((r : ℤ) + 3 - x) := by
  have h := P_difference r x
  simp only [← rowPoly_cast_eval] at h
  exact_mod_cast h

private theorem rowPoly_zero (x : ℤ) : (rowPoly 0).eval x = 1 := by
  have h := rowPoly_cast_eval 0 x
  norm_num [P, Q, a, triangle] at h
  exact_mod_cast h

private theorem triangle_last (r : ℕ) : a (r + 2) = triangle (r + 2) (r + 1) := by
  simp [a, triangle]

private theorem rowPoly_interior (r k : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r + 1) :
    (rowPoly r).eval (k : ℤ) = (triangle (r + 2) k : ℤ) := by
  induction r generalizing k with
  | zero =>
    have : k = 1 := by omega
    subst k
    norm_num [rowPoly_zero, triangle]
  | succ r ih =>
    induction k using Nat.strong_induction_on with
    | h k ik =>
      by_cases h1 : k = 1
      · subst k
        simpa [a, triangle] using rowPoly_anchor (r + 1)
      have hk2 : 2 ≤ k := by omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
      have he := rowPoly_difference r (2 + j)
      have hp := ik (1 + j) (by omega) (by omega) (by omega)
      have hq := ih (r + 1 - j) (by omega) (by omega)
      have hx : (r : ℤ) + 3 - (2 + j) = ((r + 1 - j : ℕ) : ℤ) := by
        have hj : j ≤ r + 1 := by omega
        rw [Nat.cast_sub hj]
        push_cast
        ring
      rw [hx, show (2 : ℤ) + j - 1 = ((1 + j : ℕ) : ℤ) by push_cast; ring,
        hp, hq] at he
      have hs : triangle (r + 1 + 2) (2 + j) =
          triangle (r + 1 + 2) (1 + j) + (r + 1) * triangle (r + 2) (r + 1 - j) := by
        have h1 : r + 2 - 1 = r + 1 := by omega
        have h2 : r + 2 - (j + 1) = r + 1 - j := by omega
        simpa only [h1, h2, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using triangle.eq_4 (r + 2) j
      rw [hs]
      push_cast
      linear_combination he

private theorem rowPoly_diagonal (r : ℕ) :
    (rowPoly r).eval (r + 1 : ℤ) = (a (r + 2) : ℤ) := by
  rw [triangle_last]
  exact_mod_cast rowPoly_interior r (r + 1) (by omega) le_rfl

private def E (d r : ℕ) (x : ℤ) : ZMod d :=
  (rowPoly r).eval₂ (Int.castRingHom (ZMod d)) (x : ZMod d)

private theorem E_period (d r : ℕ) (x : ℤ) : E d r (x + d) = E d r x := by
  simp only [E, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

private theorem E_cast (d r : ℕ) (x : ℤ) :
    E d r x = (((rowPoly r).eval x : ℤ) : ZMod d) :=
  eval₂_at_apply (Int.castRingHom (ZMod d)) x

private theorem E_anchor (d r : ℕ) : E d r 1 = (a (r + 1) : ZMod d) := by
  rw [E_cast, rowPoly_anchor]
  simp only [Int.cast_natCast]

private theorem E_diagonal (d r : ℕ) : E d r (r + 1) = (a (r + 2) : ZMod d) := by
  rw [E_cast, rowPoly_diagonal]
  simp only [Int.cast_natCast]

private theorem E_difference (d r : ℕ) (x : ℤ) :
    E d (r + 1) x - E d (r + 1) (x - 1) =
      (r + 1 : ZMod d) * E d r ((r : ℤ) + 3 - x) := by
  have h := congrArg (Int.castRingHom (ZMod d)) (rowPoly_difference r x)
  simp only [E_cast]
  simpa using h

private theorem integer_difference_ext {V : Type*} [AddCommGroup V] (f g : ℤ → V)
    (ha : f 1 = g 1)
    (hd : ∀ x, f x - f (x - 1) = g x - g (x - 1)) : ∀ x, f x = g x := by
  have h0 : f 0 = g 0 := by
    have h := hd 1
    norm_num only [sub_self] at h
    rw [ha] at h
    exact sub_right_inj.mp h
  intro x
  refine Int.induction_on x h0 ?_ ?_
  · intro i hi
    have h := hd (i + 1)
    rw [show (i : ℤ) + 1 - 1 = i by ring, hi] at h
    exact sub_left_inj.mp h
  · intro i hi
    have h := hd (-(i : ℤ))
    rw [hi] at h
    exact sub_right_inj.mp h

private theorem E_shift (d : ℕ) (hd : 0 < d) (r : ℕ) (x : ℤ) :
    E d (r + d) x = (a (d + 1) : ZMod d) * E d r x := by
  induction r generalizing x with
  | zero =>
    have he (y : ℤ) : E d d y - E d d (y - 1) = 0 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      simpa [ZMod.natCast_self] using E_difference (t + 1) t y
    have hz (y : ℤ) : E d 0 y = 1 := by simp [E, rowPoly_zero]
    simp only [Nat.zero_add]
    rw [hz, mul_one]
    apply integer_difference_ext (fun y => E d d y) (fun _ => (a (d + 1) : ZMod d))
    · exact E_anchor d d
    · intro y
      rw [he, sub_self]
  | succ r ih =>
    have ha : E d (r + 1 + d) 1 = (a (d + 1) : ZMod d) * E d (r + 1) 1 := by
      calc
        _ = (a (r + d + 2) : ZMod d) := by rw [E_anchor]; congr 2 <;> omega
        _ = E d (r + d) ((r : ℤ) + 1 + d) := by
          convert (E_diagonal d (r + d)).symm using 1 <;> push_cast <;> congr 1 <;> ring
        _ = (a (d + 1) : ZMod d) * E d r ((r : ℤ) + 1 + d) := ih _
        _ = (a (d + 1) : ZMod d) * E d r ((r : ℤ) + 1) := by rw [E_period]
        _ = _ := by rw [E_diagonal, E_anchor]
    apply integer_difference_ext (fun y => E d (r + 1 + d) y)
      (fun y => (a (d + 1) : ZMod d) * E d (r + 1) y) ha
    intro y
    have hs : r + 1 + d = (r + d) + 1 := by omega
    rw [hs, E_difference, ih, ← mul_sub, E_difference]
    push_cast
    rw [ZMod.natCast_self, add_zero]
    have hx : (r : ℤ) + d + 3 - y = ((r : ℤ) + 3 - y) + d := by ring
    rw [hx, E_period]
    ring

private theorem sequence_shift (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    (a (n + d) : ZMod d) = (a (d + 1) : ZMod d) * (a n : ZMod d) := by
  by_cases h1 : n = 1
  · subst n
    simp [a, triangle, Nat.add_comm]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
  have h := E_shift d hd r ((r : ℤ) + 1 + d)
  rw [E_period d r] at h
  have hl : E d (r + d) ((r : ℤ) + 1 + d) = (a (2 + r + d) : ZMod d) := by
    have hx : (r : ℤ) + 1 + d = ((r + d : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [hx, E_diagonal]
    congr 2 <;> omega
  rw [hl, E_diagonal] at h
  simpa only [Nat.add_comm 2 r] using h

private theorem divisor_propagation (k m d : ℕ) (hd : 0 < d) (h : d ∣ a k) :
    d ∣ a (k + m * d) := by
  by_cases hk : k = 0
  · subst k
    have hd1 : d = 1 := Nat.dvd_one.mp (by simpa [a, triangle] using h)
    simp [hd1]
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply (ZMod.natCast_eq_zero_iff _ d).mp
    have hs := sequence_shift d (k + m * d) hd (by omega)
    have hz := (ZMod.natCast_eq_zero_iff _ d).mpr ih
    rw [hz, mul_zero] at hs
    simpa only [Nat.succ_mul, Nat.add_assoc] using hs

private theorem triangle_ge_first (n k : ℕ) (hk : 1 ≤ k) :
    triangle (n + 1) 1 ≤ triangle (n + 1) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [triangle.eq_4]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)

private theorem a_positive (n : ℕ) : 0 < a n := by
  induction n with
  | zero => norm_num [a, triangle]
  | succ n ih =>
    have h := triangle_ge_first n (n + 1) (by omega)
    have h' : a n ≤ a (n + 1) := by simpa only [a, triangle.eq_3] using h
    exact ih.trans_le h'

/-- Conjecture 1, including its stated particular consequence. The positive
integer modulus is converted to a natural only in the nonnegative index. -/
theorem result :
    (∀ (k m : ℕ) (d : ℤ), 0 < d → d ∣ (a k : ℤ) →
      d ∣ (a (k + m * d.toNat) : ℤ)) ∧
    (∀ k m : ℕ, a k ∣ a (k + m * a k)) := by
  constructor
  · intro k m d hd h
    have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
    have hn : d.toNat ∣ a k := by exact_mod_cast (hd' ▸ h)
    have hp := divisor_propagation k m d.toNat (by omega) hn
    rw [← hd']
    exact_mod_cast hp
  · intro k m
    exact divisor_propagation k m (a k) (a_positive k) (dvd_refl _)

end D5.S3.Arith.Congruence.ReflectedRows.KurkovWeightedEntringerDivisibility
end

end

namespace OMA.P_oeis_a386381

open D5.S3.Arith.Congruence.ReflectedRows.KurkovWeightedEntringerDivisibility (triangle a)

theorem triangle_eq : ∀ n k : ℕ, OMA.S_oeis_a386381.triangle n k = triangle n k
  | 0, k => by rw [OMA.S_oeis_a386381.triangle, triangle]
  | n + 1, 0 => by rw [OMA.S_oeis_a386381.triangle, triangle]
  | n + 1, 1 => by rw [OMA.S_oeis_a386381.triangle, triangle, triangle_eq n n]
  | n + 1, k + 2 => by
      rw [OMA.S_oeis_a386381.triangle, triangle, triangle_eq (n + 1) (k + 1),
        triangle_eq n (n - (k + 1))]
termination_by n k => (n, k)

theorem a_eq (n : ℕ) : OMA.S_oeis_a386381.a n = a n := triangle_eq n n

end OMA.P_oeis_a386381

theorem OMA.solution : type_of% @OMA.S_oeis_a386381.main := by
  obtain ⟨h1, h2⟩ := D5.S3.Arith.Congruence.ReflectedRows.KurkovWeightedEntringerDivisibility.result
  simp only [OMA.P_oeis_a386381.a_eq]
  refine ⟨fun k m d hd hdk => ?_, fun k m => ?_⟩
  · have h := h1 k m (d : ℤ) (by exact_mod_cast hd) (by exact_mod_cast hdk)
    rw [Int.toNat_natCast] at h
    rw [add_comm]
    exact_mod_cast h
  · rw [add_comm]
    exact h2 k m
