import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Local concentration of measure on Erdos-Rényi graph

Source: https://mathoverflow.net/questions/126139

A graph on `Fin n` is encoded by one Boolean for each unordered pair of distinct
vertices, stored in the row of the larger vertex. The joint atom law specifies
independent Bernoulli edges at each size. The edge probability is `c / n` for
all sufficiently large `n` and is capped at one for smaller positive sizes.
There is no independence assumption between sizes.

The closed ball uses extended distance, so unreachable vertices are excluded.
The event tests isomorphism of the induced graph with the prescribed tree and
requires that the isomorphism take the center to the root. The conclusion is
almost-sure convergence of the absolute difference between the fraction of
matching vertices and its expectation.
-/

namespace OMA.S_mo_126139

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

abbrev Row (n : ℕ) (i : Fin n) := Fin i.val → Bool
abbrev Configuration (n : ℕ) := (i : Fin n) → Row n i

noncomputable def edgeProbability (c : ℝ) (n : ℕ) : ℝ :=
  min 1 (c / (n : ℝ))

noncomputable def edgeWeight (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

noncomputable def graph {n : ℕ} (x : Configuration n) : SimpleGraph (Fin n) where
  Adj u v := if h : u < v then x v ⟨u.val, h⟩ = true
    else if h : v < u then x u ⟨v.val, h⟩ = true else False
  symm := ⟨by
    intro u v
    rcases lt_trichotomy u v with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · subst v
      exact id
    · simp [h, not_lt_of_ge h.le]
    ⟩
  loopless := ⟨by
    intro u
    simp⟩

def closedBall {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {u | G.edist v u ≤ (r : ℕ∞)}

def matchesTree {V W : Type*} (G : SimpleGraph V) (v : V) (r : ℕ)
    (T : SimpleGraph W) (o : W) : Prop :=
  ∃ e : G.induce (closedBall G v r) ≃g T,
    e ⟨v, by simp [closedBall]⟩ = o

noncomputable def proportion {W : Type*} {n : ℕ} (x : Configuration n) (r : ℕ)
    (T : SimpleGraph W) (o : W) : ℝ := by
  classical
  exact (∑ v : Fin n, if matchesTree (graph x) v r T o then (1 : ℝ) else 0) / (n : ℝ)

theorem main : ∀ {Ω W : Type*} [MeasurableSpace Ω] [Finite W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ), 0 ≤ c →
    ∀ (r : ℕ) (T : SimpleGraph W) (o : W), T.IsTree →
    (∀ w, T.edist o w ≤ (r : ℕ∞)) →
    ∀ (X : (n : ℕ) → Ω → Configuration n), (∀ n, Measurable (X n)) →
    (∀ n (x : Configuration n), μ {ω | X n ω = x} =
      ENNReal.ofReal (∏ i : Fin n, ∏ j : Fin i.val, edgeWeight (edgeProbability c n) (x i j))) →
    ∀ᵐ ω ∂μ, Tendsto (fun n =>
      |proportion (X n ω) r T o - ∫ ω', proportion (X n ω') r T o ∂μ|)
      atTop (𝓝 0) := by
  sorry

end OMA.S_mo_126139
