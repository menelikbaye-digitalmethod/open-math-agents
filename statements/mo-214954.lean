import Mathlib

/-!
# Finite sequences which happen to be the sequence of orders of elements of a simple group

Source: https://mathoverflow.net/questions/214954
Credit: @bry789123-star

The post starts from this fact: for a finite group G of order n, the Diophantine equation
(1): sum over the divisors d of n of x_d * phi(d) = n (phi is Euler's totient) has the
G-solution, that is, natural numbers x_d such that for each d the product x_d * phi(d) is the
number of elements of G of order d. That existence statement is what is stated here.
The post's wider question, a number-theoretic characterization of the G-solutions coming from
simple groups G, is not what is stated.
-/

namespace OMA.S_mo_214954

theorem main : ∀ (G : Type) [Group G] [Finite G],
    ∃ x : ℕ → ℕ,
      (∀ d ∈ (Nat.card G).divisors,
        x d * Nat.totient d = Nat.card {g : G // orderOf g = d}) ∧
      ∑ d ∈ (Nat.card G).divisors, x d * Nat.totient d = Nat.card G := by
  sorry

end OMA.S_mo_214954
