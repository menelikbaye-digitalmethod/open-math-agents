import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators

/-!
# Pair marginals determine common local records

Source: https://mathoverflow.net/questions/143298

For a tripartite pure vector, the two reduced density matrices on AB
and AC determine all families of projectors that can read the same
locally orthogonal branch, as well as their branch weights. The result
allows degenerate reductions. It concerns the feasible projectors and
weights, which are the measurement information about the decomposition.
An invertible reduced state on AB forces any agreeing projectors on
those two sites to be the two zero maps or the two identities.
-/

open Matrix
open scoped BigOperators

namespace OMA.S_mo_143298

abbrev Tensor (A B C : Type*) := A → B → C → ℂ

def flattenAB {A B C : Type*} (u : Tensor A B C) : Matrix (A × B) C ℂ :=
  fun p c ↦ u p.1 p.2 c

def flattenAC {A B C : Type*} (u : Tensor A B C) : Matrix (A × C) B ℂ :=
  fun p b ↦ u p.1 b p.2

def reducedAB {A B C : Type*} [Fintype C] (u : Tensor A B C) : Matrix (A × B) (A × B) ℂ :=
  flattenAB u * (flattenAB u)ᴴ

def reducedAC {A B C : Type*} [Fintype B] (u : Tensor A B C) : Matrix (A × C) (A × C) ℂ :=
  flattenAC u * (flattenAC u)ᴴ

def actA {A B C : Type*} [Fintype A] (P : Matrix A A ℂ) (u : Tensor A B C) : Tensor A B C :=
  fun i b c ↦ ∑ j, P i j * u j b c

def actB {A B C : Type*} [Fintype B] (Q : Matrix B B ℂ) (u : Tensor A B C) : Tensor A B C :=
  fun a i c ↦ ∑ j, Q i j * u a j c

def actC {A B C : Type*} [Fintype C] (R : Matrix C C ℂ) (u : Tensor A B C) : Tensor A B C :=
  fun a b i ↦ ∑ j, R i j * u a b j

def Agrees {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (u : Tensor A B C) (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (R : Matrix C C ℂ) : Prop :=
  actA P u = actB Q u ∧ actA P u = actC R u

def ProjectivePartition {K D : Type*} [Fintype K] [Fintype D] [DecidableEq D]
    (P : K → Matrix D D ℂ) : Prop :=
  (∀ k, (P k).IsHermitian ∧ P k * P k = P k) ∧
    (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ k, P k = 1

def LocalRecords {A B C K : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype K]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (u : Tensor A B C)
    (P : K → Matrix A A ℂ) (Q : K → Matrix B B ℂ) (R : K → Matrix C C ℂ) : Prop :=
  ProjectivePartition P ∧ ProjectivePartition Q ∧ ProjectivePartition R ∧
    ∀ k, Agrees u (P k) (Q k) (R k) ∧ actA (P k) u ≠ 0

def branchWeight {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (u : Tensor A B C) (P : Matrix A A ℂ) : ℝ :=
  (reducedAB (actA P u)).trace.re

theorem main :
    (∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] (u v : Tensor A B C),
      reducedAB u = reducedAB v → reducedAC u = reducedAC v →
      (∀ P Q R, Agrees u P Q R ↔ Agrees v P Q R) ∧
      (∀ P, reducedAB (actA P u) = reducedAB (actA P v) ∧
        reducedAC (actA P u) = reducedAC (actA P v) ∧
        branchWeight u P = branchWeight v P) ∧
      (∀ (K : Type) [Fintype K] (P : K → Matrix A A ℂ) (Q : K → Matrix B B ℂ)
        (R : K → Matrix C C ℂ), LocalRecords u P Q R ↔ LocalRecords v P Q R)) ∧
    (∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] (u : Tensor A B C),
      IsUnit (reducedAB u) → ∀ (P : Matrix A A ℂ) (Q : Matrix B B ℂ),
        actA P u = actB Q u → P * P = P → (P = 0 ∧ Q = 0) ∨ (P = 1 ∧ Q = 1)) := by
  sorry

end OMA.S_mo_143298
