import Mathlib

/-!
# Critical scaling profile for lattice trees and lattice animals

Source: https://arxiv.org/abs/2412.05503, v2, Conjecture 1.4 and equation (1.25).
Credit: @leyanpan

The explicit conjecture concerns dimensions above eight. The following paragraph
of the source discusses logarithmic corrections at dimension eight without
specifying their exponents.

Lattice graphs are given by a finite nonempty set of nonzero steps invariant
under signed coordinate permutations. The torus is obtained by projecting
the lattice edges modulo the period. The two-point asymptotic applies to
every choice of torus sites, as in the originating conjecture
(https://arxiv.org/abs/2412.05491, Conjecture 1.5).
-/

namespace OMA.S_arxiv_2412_05503

open Filter
open scoped BigOperators Topology

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Torus (d r : ℕ) := Fin d → ZMod (r + 1)

/-- Invariance of the allowed steps under lattice coordinate symmetries. -/
def IsSymmetric {d : ℕ} (steps : Finset (Site d)) : Prop :=
  ∀ (u : Site d), u ∈ steps →
    ∀ (σ : Equiv.Perm (Fin d)) (negate : Fin d → Bool),
      (fun i => if negate i then -u (σ i) else u (σ i)) ∈ steps

def latticeGraph {d : ℕ} (steps : Finset (Site d)) : SimpleGraph (Site d) :=
  SimpleGraph.fromRel fun u v => v - u ∈ steps

def torusGraph {d : ℕ} (steps : Finset (Site d)) (r : ℕ) : SimpleGraph (Torus d r) :=
  SimpleGraph.fromRel fun u v =>
    ∃ step ∈ steps, ∀ i, v i - u i = (step i : ZMod (r + 1))

/-- Use the representative in the integer box with coordinate intervals
open at minus half the period and closed at plus half the period. -/
def representative {d r : ℕ} (x : Torus d r) : Site d := fun i =>
  let v := (x i).val
  if 2 * v ≤ r + 1 then (v : ℤ) else (v : ℤ) - (r + 1 : ℕ)

inductive Model
  | tree
  | animal

/-- The finite connected subgraphs containing both marked vertices, with the
acyclicity requirement in the tree model. -/
def IsConfiguration {V : Type} {G : SimpleGraph V} (model : Model)
    (u v : V) (H : G.Subgraph) : Prop :=
  H.verts.Finite ∧ u ∈ H.verts ∧ v ∈ H.verts ∧ H.coe.Connected ∧
    (model = Model.tree → H.coe.IsAcyclic)

noncomputable def numberWithBonds {V : Type} {G : SimpleGraph V} (model : Model)
    (u v : V) (m : ℕ) : ℕ :=
  Nat.card {H : G.Subgraph // IsConfiguration model u v H ∧ H.edgeSet.ncard = m}

noncomputable def infiniteTwoPoint {d : ℕ} (steps : Finset (Site d)) (model : Model)
    (z : ℝ) (x : Site d) : ℝ :=
  ∑' m : ℕ, (numberWithBonds (G := latticeGraph steps) model 0 x m : ℝ) * z ^ m

/-- The radius of convergence of the infinite-volume one-point series. -/
noncomputable def criticalPoint {d : ℕ} (steps : Finset (Site d)) (model : Model) : ℝ :=
  sSup {z : ℝ | 0 ≤ z ∧ Summable (fun m : ℕ =>
    (numberWithBonds (G := latticeGraph steps) model 0 0 m : ℝ) * z ^ m)}

noncomputable def finiteTwoPoint {V : Type} [Finite V] (G : SimpleGraph V)
    (model : Model) (z : ℝ) (u v : V) : ℝ := by
  classical
  letI := Fintype.ofFinite {H : G.Subgraph // IsConfiguration model u v H}
  exact ∑ H : {H : G.Subgraph // IsConfiguration model u v H}, z ^ H.val.edgeSet.ncard

noncomputable def torusTwoPoint {d : ℕ} (steps : Finset (Site d)) (model : Model)
    (r : ℕ) (z : ℝ) (x : Torus d r) : ℝ :=
  finiteTwoPoint (torusGraph steps r) model z 0 x

noncomputable def susceptibility {d : ℕ} (steps : Finset (Site d)) (model : Model)
    (r : ℕ) (z : ℝ) : ℝ :=
  ∑ x : Torus d r, torusTwoPoint steps model r z x

noncomputable def profile (s : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 4) / 4 - s * x ^ 2 / 2)

def volume (d r : ℕ) : ℝ := ((r + 1 : ℕ) : ℝ) ^ d

/-- The same model-dependent constants appear in the two-point and
susceptibility asymptotics throughout the critical window. -/
theorem main :
    ∀ d : ℕ, 8 < d → ∀ steps : Finset (Site d),
      steps.Nonempty → 0 ∉ steps → IsSymmetric steps → ∀ model : Model,
      ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ ∀ s : ℝ,
        let zc := criticalPoint steps model
        let z := fun r => zc + s * volume d r ^ (-(1 / 2 : ℝ))
        (∀ x : (r : ℕ) → Torus d r,
          Tendsto (fun r =>
            (torusTwoPoint steps model r (z r) (x r) -
              infiniteTwoPoint steps model zc (representative (x r))) /
                (b * volume d r ^ (-(3 / 4 : ℝ)) * profile (a * s)))
            atTop (𝓝 1)) ∧
        Tendsto (fun r =>
          susceptibility steps model r (z r) /
            (b * volume d r ^ (1 / 4 : ℝ) * profile (a * s))) atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2412_05503
