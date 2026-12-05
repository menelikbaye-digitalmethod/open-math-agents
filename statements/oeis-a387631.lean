import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Sigma

/-!
# Sombor energy of the triangular honeycomb queen graph
Source: https://oeis.org/A387631 (Librandi, September 2025)
Graph: https://mathworld.wolfram.com/TriangularHoneycombQueenGraph.html
Sombor matrix: https://mathworld.wolfram.com/SomborMatrix.html
Credit: @NOELOO6

A board with n vertices on a side has coordinates x+y+z=n-1. Two
different points attack precisely when they share a coordinate. Each
edge of the actual Sombor matrix has weight sqrt(deg(u)^2+deg(v)^2).
The normalized energy is the sum of the absolute values of all its real
eigenvalues, including multiplicity, divided by sqrt(2). The strict
inequality refutes the printed polynomial throughout its claimed range.
-/

namespace OMA.S_oeis_a387631
open Matrix BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def energy {A : Matrix V V ℝ} (h : A.IsHermitian) := ∑ i, |h.eigenvalues i|

abbrev Vertex (n : ℕ) := (i : Fin n) × Fin (n-i.val)
def x {n : ℕ} (v : Vertex n) := v.1.val
def y {n : ℕ} (v : Vertex n) := v.2.val
def z {n : ℕ} (v : Vertex n) := n-1-x v-y v

def adjacent {n : ℕ} (u v : Vertex n) : Prop :=
  u≠v ∧ (x u=x v ∨ y u=y v ∨ z u=z v)

instance {n : ℕ} (u v : Vertex n) : Decidable (adjacent u v) := by
  unfold adjacent; infer_instance

def degree {n : ℕ} (u : Vertex n) : ℝ := ∑ v : Vertex n, if adjacent u v then 1 else 0

def sombor (n : ℕ) : Matrix (Vertex n) (Vertex n) ℝ :=
  fun p q => if adjacent p q then Real.sqrt (degree p^2+degree q^2) else 0

def normalized (n : ℕ) : ℝ := energy (A := sombor n) (by
  ext p q
  change sombor n q p=sombor n p q
  simp [sombor,adjacent,eq_comm,add_comm])/Real.sqrt 2

theorem main : (∀ n : ℕ, 2*n*((n:ℝ)-1)^2 ≤ normalized n) ∧
    ∀ n : ℕ, 4<n → (3*(n:ℝ)^3-9*(n:ℝ)^2+24*n)/2 < normalized n := by
  sorry

end
end OMA.S_oeis_a387631
