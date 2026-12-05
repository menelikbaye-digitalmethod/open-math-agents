import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fast Kawasaki mixing below the tree reconstruction threshold

Source: https://arxiv.org/abs/2310.04609 (Roland Bauerschmidt, Thierry Bodineau,
and Benoit Dagallier), introduction and Theorem 1.1.
"Fast" is read in the authors' near-linear sense: `N` times a power of `log N`
edge-update attempts, without prescribing the logarithmic exponent.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2310_04609

open Filter
open scoped BigOperators Topology Classical

noncomputable section

abbrev State (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- Exchange the spins at `i` and `j`, preserving the number of plus spins. -/
def exchange {n k : ℕ} (s : State n k) (i j : Fin n) : State n k :=
  ⟨s.1.map (Equiv.swap i j).toEmbedding, by simpa using s.2⟩

def spin {n k : ℕ} (s : State n k) (i : Fin n) : ℝ :=
  if i ∈ s.1 then 1 else -1

def directedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => G.Adj e.1 e.2

/-- Zero-field ferromagnetic Gibbs weight. Each unoriented edge is counted twice. -/
def gibbsWeight {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ) (s : State n k) : ℝ :=
  Real.exp (β / 2 * ∑ e ∈ directedEdges G, spin s e.1 * spin s e.2)

def gibbs {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ) (s : State n k) : ℝ :=
  gibbsWeight G β s / (∑ z : State n k, gibbsWeight G β z)

/-- Lazy, nearest-neighbour Metropolis exchange. Given an update, choose an
edge uniformly. This has the same mixing-time scale as bounded comparable
reversible Kawasaki rates. -/
def transition {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ) :
    Matrix (State n k) (State n k) ℝ :=
  fun s t =>
    (if s = t then 1 / 2 else 0) +
    (∑ e ∈ directedEdges G,
      let z := exchange s e.1 e.2
      let a := min 1 (gibbsWeight G β z / gibbsWeight G β s)
      (if z = t then a else 0) + (if s = t then 1 - a else 0)) /
      (2 * ((directedEdges G).card : ℝ))

/-- Total variation mixing to accuracy `1/e`, from every state in every sector. -/
def Mixed {n : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ) (r : ℕ) : Prop :=
  ∀ k ≤ n, ∀ s : State n k,
    (∑ t : State n k,
      |((transition G β : Matrix (State n k) (State n k) ℝ) ^ r) s t - gibbs G β t|) / 2
        ≤ Real.exp (-1)

def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun G =>
    ∀ i : Fin n, ((Finset.univ : Finset (Fin n)).filter (G.Adj i)).card = d

/-- Restrict the limit to admissible vertex counts; graphs are labelled and uniform. -/
def mixedFraction (n d : ℕ) (β : ℝ) (r : ℕ) : ℝ :=
  let gs := regularGraphs n d
  if gs.Nonempty then ((gs.filter fun G => Mixed G β r).card : ℝ) / (gs.card : ℝ) else 1

def reconstructionThreshold (d : ℕ) : ℝ :=
  let x := 1 / Real.sqrt ((d : ℝ) - 1)
  Real.log ((1 + x) / (1 - x)) / 2

theorem main :
    ∀ (d : ℕ) (β : ℝ), 3 ≤ d → 0 ≤ β → β < reconstructionThreshold d →
      ∃ (C : ℝ) (q : ℕ), 0 < C ∧
        Tendsto (fun n : ℕ => mixedFraction n d β
          ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊) atTop (𝓝 1) := by
  sorry

end

end OMA.S_arxiv_2310_04609
