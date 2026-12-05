import Mathlib

/-!
# A Lipschitz bound for products of transition densities

Source: https://mathoverflow.net/questions/465985 (Luís Ferreira, CC BY-SA 4.0)

At fixed observation times each kernel is jointly Lipschitz in its two spatial
variables. The Markov product is Lipschitz for the maximum metric on tuples.
The explicit constant uses the individual Lipschitz constants, the diameter
of the enlarged sampling set, and one value of each kernel.
-/

namespace OMA.S_mo_465985

def joint {X : Type} {n : ℕ} (x₀ : X) (K : Fin n → X × X → ℝ) (x : Fin n → X) : ℝ :=
  ∏ i : Fin n, K i (x i, Fin.cons (α := fun _ => X) x₀ x i.castSucc)

theorem main : ∀ (X : Type) [MetricSpace X] (n : ℕ) (S : Set X) (x₀ : X)
    (K : Fin n → X × X → ℝ) (L : Fin n → ℝ), Bornology.IsBounded S →
    (∀ i, 0 ≤ L i) →
    (∀ i, ∀ p ∈ (insert x₀ S) ×ˢ (insert x₀ S), ∀ q ∈ (insert x₀ S) ×ˢ (insert x₀ S),
      |K i p - K i q| ≤ L i * dist p q) →
    ∀ (x y : Fin n → X), (∀ i, x i ∈ S) → (∀ i, y i ∈ S) →
      |joint x₀ K x - joint x₀ K y| ≤
        (∏ i : Fin n, (|K i (x₀, x₀)| + L i * Metric.diam (insert x₀ S) + L i)) *
          dist x y := by
  sorry

end OMA.S_mo_465985
