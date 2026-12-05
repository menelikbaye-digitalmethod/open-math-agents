import Mathlib

/-!
# Stationary probabilities under finite Markov chain lumping

Olya Mandelshtam and Jerónimo Valencia-Porras,
*Type C multiline queues and the open-boundary TASEP*, Proposition 2.2.
https://arxiv.org/abs/2607.24637

A stationary distribution pushes forward along a lumping by summing probabilities over
fibers. If the lifted distribution is uniform, the resulting probabilities are normalized
fiber cardinalities. When the lumped chain has a unique stationary distribution, this
identifies it.
-/

namespace OMA.S_arxiv_2607_24637

open scoped BigOperators

def Stationary {X : Type} [Fintype X] (P : Matrix X X ℝ) (π : X → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ (∑ x, π x) = 1 ∧ Matrix.vecMul π P = π

theorem main : ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (P : Matrix X X ℝ) (Q : Matrix Y Y ℝ) (f : X → Y) (π : X → ℝ),
    P ∈ Matrix.rowStochastic ℝ X → Q ∈ Matrix.rowStochastic ℝ Y →
    Function.Surjective f →
    (∀ x y, (∑ z ∈ Finset.univ.filter (fun z => f z = y), P x z) = Q (f x) y) →
    Stationary P π →
    let μ : Y → ℝ := fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), π x
    Stationary Q μ ∧
      ((∀ x, π x = (Fintype.card X : ℝ)⁻¹) →
        ∀ y, μ y = ((Finset.univ.filter (fun x => f x = y)).card : ℝ) / Fintype.card X) ∧
      (∀ ν, Stationary Q ν → (∀ ρ, Stationary Q ρ → ρ = ν) → μ = ν) := by
  sorry

end OMA.S_arxiv_2607_24637
