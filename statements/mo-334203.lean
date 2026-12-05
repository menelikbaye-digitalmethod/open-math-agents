import Mathlib

/-!
# Near-critical bond percolation after stationary edge deletion

Source: https://mathoverflow.net/questions/334203

Start with independent bond percolation of parameter $p$ on the square lattice.
Independently delete edges according to a translation-invariant ergodic law with
positive deletion density. The question is whether, for each such deletion law,
there is an interval just above $1/2$ on which the surviving graph has only finite
components almost surely. Under ergodicity, positive density is expressed by a
positive deletion probability for an edge of at least one orientation.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_334203

open MeasureTheory ProbabilityTheory

abbrev Vertex := ℤ × ℤ
abbrev Edge := Vertex × Bool
abbrev Configuration := Edge → Bool

/-- The horizontal and vertical steps for the two edge orientations. -/
def step (vertical : Bool) : Vertex := if vertical then (0, 1) else (1, 0)

/-- Translation of an edge configuration. -/
def shift (z : Vertex) (ω : Configuration) : Configuration :=
  fun e ↦ ω (e.1 + z, e.2)

/-- Stationarity and ergodicity for the full group of lattice translations. -/
def IsErgodicLaw (μ : Measure Configuration) : Prop :=
  (∀ z : Vertex, MeasurePreserving (shift z) μ μ) ∧
    ∀ A : Set Configuration, MeasurableSet A →
      (∀ z : Vertex, shift z ⁻¹' A = A) → μ A = 0 ∨ μ A = 1

/-- The independent open-edge configuration with parameter $p$. -/
noncomputable def bondLaw (p : Set.Icc (0 : ℝ) 1) : Measure Configuration :=
  Measure.infinitePi (fun _ : Edge ↦ bernoulliMeasure true false p)

/-- The symmetric adjacency relation for edges that survive both processes. -/
def survives (deleted openEdges : Configuration) (x y : Vertex) : Prop :=
  ∃ e : Edge, openEdges e = true ∧ deleted e = false ∧
    ((x = e.1 ∧ y = e.1 + step e.2) ∨ (y = e.1 ∧ x = e.1 + step e.2))

theorem main :
    ∀ μ : Measure Configuration, IsProbabilityMeasure μ → IsErgodicLaw μ →
      (∃ vertical : Bool, 0 < μ {d | d (0, vertical) = true}) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ p : Set.Icc (0 : ℝ) 1, 1 / 2 < (p : ℝ) → (p : ℝ) < 1 / 2 + ε →
          ∀ᵐ ω ∂(μ.prod (bondLaw p)), ∀ v : Vertex,
            {w | Relation.ReflTransGen (survives ω.1 ω.2) v w}.Finite := by
  sorry

end OMA.S_mo_334203
