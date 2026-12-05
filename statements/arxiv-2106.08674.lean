import Mathlib

/-! Victor Falgas-Ravry and Vincent Pfenninger, *1-independent percolation
on ℤ² × Kₙ*, arXiv:2106.08674, Conjecture 1.13. -/

namespace OMA.S_arxiv_2106_08674

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- The Cartesian product of the square lattice and the n-dimensional cube. -/
def slab (n : ℕ) : SimpleGraph ((ℤ × ℤ) × (Fin n → Bool)) :=
  let line : SimpleGraph ℤ := SimpleGraph.fromRel (fun i j => j = i + 1)
  let cube : SimpleGraph (Fin n → Bool) :=
    SimpleGraph.fromRel (fun x y => hammingDist x y = 1)
  (line.boxProd line).boxProd cube

/-- Each host edge has one Boolean open/closed coordinate. -/
abbrev Configuration {V : Type*} (G : SimpleGraph V) := G.edgeSet → Bool

/-- Definition 1.1 for k = 1. The full configurations on two edge sets with
disjoint vertex supports are independent random variables. -/
def oneIndependent {V : Type*} (G : SimpleGraph V) (μ : Measure (Configuration G)) : Prop :=
  ∀ A B : Set G.edgeSet,
    (∀ e ∈ A, ∀ f ∈ B, ∀ v : V, v ∈ (e : Sym2 V) → v ∉ (f : Sym2 V)) →
    IndepFun (fun ω : Configuration G => fun e : A => ω e.val)
      (fun ω : Configuration G => fun f : B => ω f.val) μ

/-- Open edges give a spanning subgraph on the original vertex type. -/
def openGraph {V : Type*} (G : SimpleGraph V) (ω : Configuration G) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Subtype.val '' {e : G.edgeSet | ω e = true})

/-- Definition 1.2. Every admissible law must almost surely yield an infinite
connected component. Each edge separately has open probability at least p. -/
noncomputable def criticalProbability {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧
    ∀ μ : Measure (Configuration G), IsProbabilityMeasure μ → oneIndependent G μ →
      (∀ e : G.edgeSet, p ≤ (μ {ω : Configuration G | ω e = true}).toReal) →
      ∀ᵐ ω ∂μ, ∃ v : V, {w : V | (openGraph G ω).Reachable v w}.Infinite}

/-- Conjecture 1.13 for the hypercube slabs. -/
theorem main :
    Tendsto (fun n : ℕ => criticalProbability (slab n)) atTop (𝓝 (4 - 2 * Real.sqrt 3)) := by
  sorry

end OMA.S_arxiv_2106_08674
