import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Max-Cut inside the composite log objective

Source: https://mathoverflow.net/questions/219703

Set B to the weighted graph Laplacian and A to zero in the one-term
objective. Coordinate quadratic constraints are exactly the interval
[-1,1] at every vertex. Each coordinate can be rounded to an endpoint
without lowering the edge energy, which is four times the cut weight
on sign vectors. This gives the exact decision reduction. The triangle
gives a gap in the rank-relaxed semidefinite lift.

For general instances, lifting X = p pᵀ makes the quadratic forms affine:
each negative log of a positive affine form is convex, and log-sum-exp is
convex and coordinatewise increasing. Thus the lifted objective is a
difference of convex functions, subject to a positive semidefinite
rank-at-most-one constraint. Dropping that constraint can increase the
global optimal value. The exact reduction uses the classical Max-Cut
complexity theorem (https://doi.org/10.1007/978-1-4684-2001-2_9).
-/

open Finset Matrix
open scoped BigOperators

namespace LiftedBoxOptimization

noncomputable section

structure EdgeData (V E : Type*) where
  edges : Finset E
  leftEndpoint : E → V
  rightEndpoint : E → V
  weight : E → ℝ
  nonnegative : ∀ e ∈ edges, 0 ≤ weight e

def energy {V E : Type*} (G : EdgeData V E) (x : V → ℝ) : ℝ :=
  ∑ e ∈ G.edges, G.weight e * (x (G.leftEndpoint e)-x (G.rightEndpoint e))^2

def inBox {V : Type*} (x : V → ℝ) : Prop := ∀ i, |x i| ≤ 1

def sign {V : Type*} (b : V → Bool) (i : V) : ℝ := if b i then 1 else -1

def cut {V E : Type*} (G : EdgeData V E) (b : V → Bool) : ℝ :=
  ∑ e ∈ G.edges, if b (G.leftEndpoint e) ≠ b (G.rightEndpoint e) then G.weight e else 0

def objective {V E : Type*} (G : EdgeData V E) (x : V → ℝ) : ℝ := Real.log (1 + energy G x)

def incidence {V E : Type*} [DecidableEq V] (G : EdgeData V E) (e : E) (i : V) : ℝ :=
  (if i=G.leftEndpoint e then 1 else 0) - (if i=G.rightEndpoint e then 1 else 0)

def laplacian {V E : Type*} [DecidableEq V] (G : EdgeData V E) : Matrix V V ℝ :=
  fun i j => ∑ e ∈ G.edges, G.weight e * incidence G e i * incidence G e j

def quadratic {V : Type*} [Fintype V] (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * x j

def liftedEnergy {V E : Type*} (G : EdgeData V E) (M : Matrix V V ℝ) : ℝ :=
  ∑ e ∈ G.edges, G.weight e * (M (G.leftEndpoint e) (G.leftEndpoint e) +
    M (G.rightEndpoint e) (G.rightEndpoint e) - M (G.leftEndpoint e) (G.rightEndpoint e) -
    M (G.rightEndpoint e) (G.leftEndpoint e))

def triangle : EdgeData (Fin 3) (Fin 3) where
  edges := univ
  leftEndpoint := id
  rightEndpoint := fun e => e+1
  weight := fun _ => 1
  nonnegative := by simp

def triangleCertificate : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i=j then 1 else -(1/2)

def coordinateMatrix {V : Type*} [DecidableEq V] (i : V) : Matrix V V ℝ :=
  fun j k => if j=i ∧ k=i then 1 else 0

def oneTerm {V : Type*} [Fintype V] (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  Real.log (Real.exp (-Real.log (1+quadratic M x)))

end

end LiftedBoxOptimization

namespace OMA.S_mo_219703

open LiftedBoxOptimization

theorem main :
    (∀ (V E : Type*) [DecidableEq V] [Fintype V] (G : EdgeData V E) (k : ℝ), 0 ≤ k →
      (laplacian G).PosSemidef ∧ (∀ i : V, (coordinateMatrix i).PosSemidef) ∧
      ((∃ x : V → ℝ, (∀ i, quadratic (coordinateMatrix i) x ≤ 1) ∧
          Real.log (1+4*k) ≤ oneTerm (0 : Matrix V V ℝ) x - oneTerm (laplacian G) x) ↔
        ∃ b, k ≤ cut G b)) ∧
    (∀ (V E : Type*) (G : EdgeData V E) (x : V → ℝ),
      liftedEnergy G (fun i j => x i * x j) = energy G x) ∧
    (triangleCertificate.PosSemidef ∧ (∀ i, triangleCertificate i i = 1) ∧
      liftedEnergy triangle triangleCertificate = 9) ∧
    ((∀ x, inBox x → energy triangle x ≤ 8) ∧
      (∃ x, inBox x ∧ energy triangle x = 8)) := by
  sorry

end OMA.S_mo_219703
