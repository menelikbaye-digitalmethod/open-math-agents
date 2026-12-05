import Mathlib.Algebra.Group.Int.Units
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selecting simplex bisectors to compute a circumcenter

Source: https://mathoverflow.net/questions/503857
Credit: @davidNbreslauer

The n+1 vertices lie in Euclidean n-space. The anchor-edge determinant is nonzero
exactly for a nondegenerate simplex. A selection consists of n indexed oriented
edges, and a connected selection is a spanning tree. Direction and row order
do not affect the geometric hyperplanes.

For unit-normal bisector rows, an additive right-hand-side error e is a vector
of signed hyperplane offsets. With error measured in the Euclidean norm and
the normals fixed, the inverse operator norm is the sharp amplification factor.
It is the reciprocal of the smallest singular value for n>0. Minimizing this
score over the finitely many trees gives an optimal choice for that model.

A Euclidean minimum spanning tree maximizes the absolute normalized determinant.
This gives a fast volume-based selection rule. A separate perturbation bound
allows errors in the normalized coefficient rows as well as the offsets. A concrete
tetrahedron proves that a minimum tree can have strictly worse offset amplification.
-/

namespace OMA.S_mo_503857

open Matrix

abbrev EdgeList (n : ℕ) := Fin n → Fin (n+1) × Fin (n+1)

def edgeStep {n : ℕ} (E : EdgeList n) (u v : Fin (n+1)) : Prop :=
  ∃ i, (E i).1 = u ∧ (E i).2 = v

/-- Every vertex can be reached from vertex zero along the chosen undirected edges. -/
def edgeConnected {n : ℕ} (E : EdgeList n) : Prop :=
  ∀ v, Relation.EqvGen (edgeStep E) 0 v

open scoped BigOperators Matrix

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Vertices (n : ℕ) := Fin (n+1) → Point n
abbrev Edges (n : ℕ) := Fin n → Fin (n+1) × Fin (n+1)
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def anchor {n : ℕ} (v : Vertices n) : Square n := fun i j => v i.succ j-v 0 j

def rows {n : ℕ} (v : Vertices n) (E : Edges n) : Square n :=
  fun i j => v (E i).2 j-v (E i).1 j

noncomputable def edgeLength {n : ℕ} (v : Vertices n) (E : Edges n) (i : Fin n) : ℝ :=
  ‖(WithLp.toLp 2 (rows v E i) : Point n)‖

noncomputable def normalized {n : ℕ} (v : Vertices n) (E : Edges n) : Square n :=
  Matrix.diagonal (fun i => (edgeLength v E i)⁻¹) * rows v E

noncomputable def rhs {n : ℕ} (v : Vertices n) (E : Edges n) : Point n :=
  WithLp.toLp 2 (fun i => ((∑ j, (v (E i).2 j)^2) - (∑ j, (v (E i).1 j)^2)) /
    (2 * edgeLength v E i))

def sqdist {n : ℕ} (x y : Point n) : ℝ := ∑ j, (x j-y j)^2

def Equidistant {n : ℕ} (v : Vertices n) (x : Point n) : Prop :=
  ∀ i j, sqdist x (v i) = sqdist x (v j)

noncomputable def action {n : ℕ} (A : Square n) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

/-- Exact worst Euclidean amplification for additive errors in the right hand side of
a nonsingular square system, with its coefficient rows held fixed. -/
noncomputable def amplification {n : ℕ} (A : Square n) : ℝ := ‖action A⁻¹‖

open scoped BigOperators Matrix

def MinimumTree {n : ℕ} (v : Vertices n) (E : Edges n) : Prop :=
  edgeConnected E ∧ ∀ F : Edges n, edgeConnected F → ∑i,edgeLength v E i ≤ ∑i,edgeLength v F i

theorem main :
    (∀ (n : ℕ) (v : Vertices n), (anchor v).det ≠ 0 →
      (∀ E : Edges n, ((normalized v E).det ≠ 0 ↔ edgeConnected E) ∧
        (edgeConnected E →
          |(rows v E).det| = |(anchor v).det| ∧
          |(normalized v E).det| = |(anchor v).det| / ∏ i, edgeLength v E i ∧
          (∀ x : Point n, Equidistant v x ↔ x = action (normalized v E)⁻¹ (rhs v E)))) ∧
      (∃ E : Edges n, MinimumTree v E) ∧
      (∀ E : Edges n, MinimumTree v E → ∀ F : Edges n,
        |(normalized v F).det| ≤ |(normalized v E).det|) ∧
      (∃ E : Edges n, edgeConnected E ∧ ∀ F : Edges n, edgeConnected F →
        amplification (normalized v E) ≤ amplification (normalized v F)) ∧
      (∀ E : Edges n, edgeConnected E →
        let A := normalized v E
        (∀ g : ℝ, 0 < g → ((∀ d : Point n, g * ‖d‖ ≤ ‖action A d‖) ↔ amplification A ≤ 1/g)) ∧
        (∀ (c : Point n), Equidistant v c → ∀ K : ℝ, 0 ≤ K →
          (amplification A ≤ K ↔
            ∀ e x : Point n, action A x = rhs v E + e → ‖x-c‖ ≤ K*‖e‖)) ∧
        (∀ (c x e : Point n) (D : Square n), Equidistant v c →
          action A x + action D x = rhs v E + e → amplification A * ‖action D‖ < 1 →
          ‖x-c‖ ≤ amplification A * (‖e‖ + ‖action D‖ * ‖c‖) / (1-amplification A*‖action D‖)))) ∧
    (∃ (v : Vertices 3) (E F : Edges 3), (anchor v).det ≠ 0 ∧ MinimumTree v E ∧
      edgeConnected F ∧ amplification (normalized v F) < amplification (normalized v E)) := by
  sorry

end OMA.S_mo_503857
