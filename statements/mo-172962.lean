import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Node covering in a random graph

Source: https://mathoverflow.net/questions/172962

The nodes are independent uniform points of the Euclidean square of side (D).
The agent can start anywhere in the square. A node is marked if its distance
from the route is at most (d) at some time in ([0,T]). The objective is the
maximum number of distinct node indices marked, optimized for each realization
before taking the expectation.

The time budget is modeled by 1-Lipschitz routes on ([0,T]). For this objective
it gives the unit-speed optimum: visit one witness position for each marked
node in time order, join consecutive positions by straight segments, and
traverse the resulting polygonal path at unit speed. Its length is at most
(T) by the Lipschitz condition. Any remaining duration can be spent moving
back and forth along a segment in the square.

The question allows an upper bound. For a mesh of width (D/m), discretize
time at this spacing and round each sampled position down to a grid point.
The bound uses the time sample count and a binomial union bound for having
more than (k) nodes in any of the enlarged grid boxes. Both the mesh and the
threshold are free parameters. The bound holds for every node count and
positive side length, including the large-size regime of the question.
-/

namespace OMA.S_mo_172962

open Set MeasureTheory
open scoped ENNReal

abbrev Point := EuclideanSpace ℝ (Fin 2)

def square (D : ℝ) : Set Point :=
  {x | ∀ i, x i ∈ Icc 0 D}

abbrev Time (T : ℝ) := Icc (0 : ℝ) T

abbrev Path (D T : ℝ) := BoundedContinuousFunction (Time T) (square D)

def admissible {D T : ℝ} (γ : Path D T) : Prop :=
  LipschitzWith 1 γ

def feasible {N : ℕ} (D T d : ℝ) (x : Fin N → Point) (s : Finset (Fin N)) : Prop :=
  ∃ γ : Path D T, admissible γ ∧
    ∀ i ∈ s, ∃ t : Time T, dist (x i) (γ t : Point) ≤ d

noncomputable def optimalCoverage {N : ℕ} (D T d : ℝ) (x : Fin N → Point) : ℕ :=
  open Classical in
  (Finset.univ.powerset : Finset (Finset (Fin N))).sup fun s =>
    if feasible D T d x s then s.card else 0

noncomputable def uniformCoord (D : ℝ) : Measure ℝ :=
  (ENNReal.ofReal D)⁻¹ • volume.restrict (Icc 0 D)

noncomputable def uniformNode (D : ℝ) : Measure Point :=
  (Measure.pi fun _ : Fin 2 => uniformCoord D).map (WithLp.toLp 2)

noncomputable def placement (N : ℕ) (D : ℝ) : Measure (Fin N → Point) :=
  Measure.pi fun _ => uniformNode D

theorem main :
    ∀ (N m k : ℕ) (D T d : ℝ), 0 < m → 0 < D → 0 ≤ T → 0 ≤ d →
      let h := D / (m : ℝ)
      let K := ⌊T / h⌋₊ + 1
      let q := (ENNReal.ofReal (2 * (d + 2 * h)) / ENNReal.ofReal D) ^ 2
      Measurable (optimalCoverage (N := N) D T d) ∧
        (∫⁻ x, (optimalCoverage D T d x : ℝ≥0∞) ∂placement N D) ≤
          min (N : ℝ≥0∞)
            ((↑(K * k : ℕ) : ℝ≥0∞) + (N : ℝ≥0∞) *
              min 1 ((↑((m + 1) ^ 2 * N.choose (k + 1) : ℕ) : ℝ≥0∞) * q ^ (k + 1))) := by
  sorry

end OMA.S_mo_172962
