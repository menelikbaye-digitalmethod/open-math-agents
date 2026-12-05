import Mathlib

/-!
# Uniform returns below polynomial entropy one

Serge Cantat and Olga Paris-Romaskevich,
*Automorphisms of compact Kähler manifolds with slow dynamics*, Lemma 7.1(1).
https://arxiv.org/abs/2002.03615

Polynomial entropy strictly below one is expressed through the equivalent
cover-growth criterion: for some exponent below one, at every scale the
Bowen covering numbers are bounded by a scale-dependent multiple of that
power of the observation time. Then every point returns within any
prescribed radius in a uniformly bounded positive time.
-/

namespace OMA.S_arxiv_2002_03615

open Dynamics

def polynomialEntropyBelow {X : Type*} [MetricSpace X] (f : X → X) (a : ℝ) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ b < a ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 0 < n → ∃ S : Finset X,
      IsDynCoverOf f Set.univ {(x, y) | dist x y < ε} n (S : Set X) ∧
      (S.card : ℝ) ≤ C * (n : ℝ) ^ b

theorem main : ∀ {X : Type*} [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X),
    polynomialEntropyBelow f 1 →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ x : X,
      ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ dist x (f^[j] x) ≤ ε := by
  sorry

end OMA.S_arxiv_2002_03615
