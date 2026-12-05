import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Defs

/-!
# Finite linear groups with integer entries

Source: https://mathoverflow.net/questions/414134

For every rank, the maximal finite subgroups of the integral general linear group can be
classified by a finite family of rational lattice presentations. Put
(D = ((n+1)^n)!). The candidate lattices in (mathbb Q^n) are generated over
(mathbb Z) by (mathbb Z^n) and subsets of the residue grid
({0,1/D,ldots,(D-1)/D}^n). On each such lattice take the groups of lattice
automorphisms whose matrix entries all lie in ({-D,ldots,D}/D).

A candidate survives if it cannot be conjugated into a candidate of strictly greater order
by a rational change of coordinates transporting the associated lattices. The theorem
says exactly that the surviving presentations give the maximal finite subgroups of
(mathrm{GL}_n(mathbb Z)), up to integral conjugacy after identifying their lattices with
(mathbb Z^n). It includes reducible groups and uses maximality under inclusion.
-/

namespace OMA.S_mo_414134

abbrev Vec (n : ℕ) (R : Type) := Fin n → R
abbrev GLZ (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℤ
abbrev GLQ (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℚ

def denominator (n : ℕ) : ℕ := ((n + 1) ^ n).factorial

def castVec {n : ℕ} : Vec n ℤ →ₗ[ℤ] Vec n ℚ where
  toFun x i := x i
  map_add' x y := funext fun i => Int.cast_add (x i) (y i)
  map_smul' k x := funext fun i => Int.cast_mul k (x i)

def standardLattice (n : ℕ) : Submodule ℤ (Vec n ℚ) :=
  LinearMap.range castVec

def rationalize (n : ℕ) : GLZ n →* GLQ n :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)

abbrev act {n : ℕ} (a : GLQ n) : Vec n ℚ ≃ₗ[ℚ] Vec n ℚ :=
  (Matrix.GeneralLinearGroup.toLin a).toLinearEquiv

def candidateLattice {n : ℕ} (U : Finset (Vec n ℤ)) : Submodule ℤ (Vec n ℚ) :=
  standardLattice n ⊔
    Submodule.span ℤ ((fun u => (denominator n : ℚ)⁻¹ • castVec u) '' (U : Set (Vec n ℤ)))

def Candidate {n : ℕ} (U : Finset (Vec n ℤ)) (A : Subgroup (GLQ n)) : Prop :=
  (∀ u ∈ U, ∀ i, 0 ≤ u i ∧ u i < (denominator n : ℤ)) ∧
  ∀ a ∈ A, (∀ i j, ∃ z : ℤ, |z| ≤ (denominator n : ℤ) ∧
      a i j = (z : ℚ) / denominator n) ∧
    ∀ x ∈ candidateLattice U, act a x ∈ candidateLattice U

def Transports {n : ℕ} (b : GLQ n) (L L' : Submodule ℤ (Vec n ℚ)) : Prop :=
  ∀ x, act b x ∈ L' ↔ x ∈ L

def conjugate {n : ℕ} (b : GLQ n) (A : Subgroup (GLQ n)) : Subgroup (GLQ n) :=
  A.map (MulAut.conj b).toMonoidHom

def MaximalFinite {n : ℕ} (G : Subgroup (GLZ n)) : Prop :=
  Finite G ∧ ∀ H : Subgroup (GLZ n), Finite H → G ≤ H → H = G

theorem main : ∀ (n : ℕ) (G : Subgroup (GLZ n)),
    MaximalFinite G ↔
      ∃ (U : Finset (Vec n ℤ)) (A : Subgroup (GLQ n)) (b : GLQ n),
        Candidate U A ∧ Transports b (standardLattice n) (candidateLattice U) ∧
        conjugate b (G.map (rationalize n)) = A ∧
        ∀ (U' : Finset (Vec n ℤ)) (A' : Subgroup (GLQ n)),
          Candidate U' A' →
          (∃ c : GLQ n, Transports c (candidateLattice U) (candidateLattice U') ∧
            conjugate c A ≤ A') →
          Nat.card A' ≤ Nat.card A := by sorry

end OMA.S_mo_414134
