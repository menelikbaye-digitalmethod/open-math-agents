import Mathlib

/-!
# A game of singletons

Source: https://mathoverflow.net/questions/268807
Credit: @pankajarm

What is stated:
Refutation of the asker's yes/no question asking whether Bob can always guarantee a score of at
least Omega(k * m^(1/k)) distinct singletons when Alice picks m sets of size k and Bob colors
a subset of items green. Specifically, there is no constant c > 0 and threshold N such that for
all m, k >= N (even restricting to k <= m) and every family A of m distinct k-element sets,
Bob has a coloring B achieving at least c * k * m^(1/k) distinct singletons.

Reading choices:
Items are represented as natural numbers and Alice's choice is a Finset of m distinct Finsets
each of cardinality k. Bob's coloring is any Finset B of natural numbers; a green item x in B
is a singleton if there exists S in A with S inter B = {x}. The lower bound Omega(k * m^(1/k))
is formalized with an existential constant c > 0 and threshold N on both m and k, and we include
the non-degeneracy condition k <= m inside the universal quantifier, making the negated statement
strictly stronger than without k <= m.

Asks left out:
The open-ended question asking for the exact optimal score as a function of m and k, and the
companion question asking whether Alice can always force O(m^(1/k)).

How it is settled:
Disproved using the grouped-set construction from the posted answer: partition 2*g^2 items into
2*g disjoint groups of size g, and let Alice pick all choose(2*g, g) unions of g groups
(so k = g^2 and m = choose(2*g, g) >= k for g >= 5). Bob can obtain at most one singleton per
group, hence at most 2*g singletons, whereas k * m^(1/k) >= g^2, which beats (2*g)/c for large g.
-/

namespace OMA.S_mo_268807

def singletons (A : Finset (Finset ℕ)) (B : Finset ℕ) : Finset ℕ :=
  B.filter (fun x => ∃ S ∈ A, S ∩ B = {x})

theorem main :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ m k : ℕ, N ≤ m → N ≤ k → k ≤ m →
        ∀ A : Finset (Finset ℕ), A.card = m → (∀ S ∈ A, S.card = k) →
          ∃ B : Finset ℕ,
            c * (k : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤
              ((singletons A B).card : ℝ) := by
  sorry

end OMA.S_mo_268807
