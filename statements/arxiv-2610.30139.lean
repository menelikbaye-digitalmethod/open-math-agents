import Mathlib

/-!
# Eliminating vehicle counts from the path-flow linear relaxation

Varvara Kovaleva and Alexander Ponomarenko, *A General Variable Neighborhood Search
for Logistic Network Flow Design with Nonlinear Edge Costs and Transshipment
Capacities*, Section 2.6, equations (9) and (10).
https://arxiv.org/abs/2610.30139

Each path is tagged with its commodity and records its roads and its intermediate
storages. With fixed feasible path flows, the continuous vehicle counts given by
the road loads divided by vehicle capacity attain the flow-only objective and
minimize the original objective over all feasible continuous vehicle counts.
-/

namespace OMA.S_arxiv_2610_30139

open scoped BigOperators

noncomputable def edgeLoad {P E : Type} [Fintype P] [DecidableEq E]
    (roads : P → Finset E) (x : P → ℝ) (e : E) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p => e ∈ roads p), x p

def feasibleFlow {P K V : Type} [Fintype P] [DecidableEq K] [DecidableEq V]
    (commodity : P → K) (transit : P → Finset V) (d : K → ℝ) (W : V → ℝ)
    (x : P → ℝ) : Prop :=
  (∀ p, 0 ≤ x p) ∧
  (∀ k, (∑ p ∈ Finset.univ.filter (fun p => commodity p = k), x p) = d k) ∧
  (∀ v, (∑ p ∈ Finset.univ.filter (fun p => v ∈ transit p), x p) ≤ W v)

theorem main :
    ∀ {P E K V : Type} [Fintype P] [Fintype E]
      [DecidableEq E] [DecidableEq K] [DecidableEq V]
      (commodity : P → K) (roads : P → Finset E) (transit : P → Finset V)
      (d : K → ℝ) (W f : V → ℝ) (c : E → ℝ) (C : ℝ),
      0 < C → (∀ e, 0 ≤ c e) →
      ∀ x, feasibleFlow commodity transit d W x →
      let load := edgeLoad roads x
      let count := fun e => load e / C
      let cost := fun y : E → ℝ =>
        (∑ e, c e * y e) + ∑ p, x p * (∑ v ∈ transit p, f v)
      let reduced := ∑ p, x p * ((∑ e ∈ roads p, c e) / C + ∑ v ∈ transit p, f v)
      (∀ e, 0 ≤ count e ∧ load e = C * count e) ∧
      cost count = reduced ∧
      ∀ y : E → ℝ, (∀ e, load e ≤ C * y e) → reduced ≤ cost y := by
  sorry

end OMA.S_arxiv_2610_30139
