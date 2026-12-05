import Mathlib

/-!
# Strong lumpability for finite Markov chains

Frederik Sørensen, *A down-up chain with persistent labels on multifurcating
trees*, Proposition 8.1(i), the Kemeny–Snell criterion.
https://arxiv.org/abs/2008.02761

If the one-step probability of reaching each fibre depends only on the
current fibre, the projected chain has those probabilities as its kernel.
The law is expressed on finite paths and the initial law is pushed forward.
-/

namespace OMA.S_arxiv_2008_02761

open scoped BigOperators

def fibreMass {X Y : Type*} [Fintype X] [DecidableEq Y]
    (π : X → Y) (w : X → ℝ) (y : Y) : ℝ :=
  ∑ x, if π x = y then w x else 0

def projectedTail {X Y : Type*} [Fintype X] [DecidableEq Y]
    (π : X → Y) (K : X → X → ℝ) (x : X) : List Y → ℝ
  | [] => 1
  | y :: ys => fibreMass π (fun z => K x z * projectedTail π K z ys) y

def chainTail {Y : Type*} (Q : Y → Y → ℝ) (y : Y) : List Y → ℝ
  | [] => 1
  | z :: zs => Q y z * chainTail Q z zs

theorem main : ∀ {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (π : X → Y) (μ : X → ℝ) (K : X → X → ℝ),
    Function.Surjective π → (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
    (∀ x z, 0 ≤ K x z) → (∀ x, ∑ z, K x z = 1) →
    (∀ x x', π x = π x' → ∀ y, fibreMass π (K x) y = fibreMass π (K x') y) →
    ∃ Q : Y → Y → ℝ, (∀ y z, 0 ≤ Q y z) ∧ (∀ y, ∑ z, Q y z = 1) ∧
      (∀ x y, Q (π x) y = fibreMass π (K x) y) ∧
      (∀ y, 0 ≤ fibreMass π μ y) ∧ (∑ y, fibreMass π μ y = 1) ∧
      ∀ y ys,
        fibreMass π (fun x => μ x * projectedTail π K x ys) y =
          fibreMass π μ y * chainTail Q y ys := by
  sorry

end OMA.S_arxiv_2008_02761
