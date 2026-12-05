import Mathlib

/-!
# The graph on the primes joining primes that differ by a power of 2

Source: https://mathoverflow.net/questions/503329
Credit: @jarrettbranch

Let `Γ` be the graph whose vertices are the primes, two of them adjacent when they differ by a power
of `2`. The questions: *Is it true that Γ has exactly one infinite connected component, infinitely
many isolated vertices and no other connected components? The number p = 52504261 is an isolated
vertex. Is it true that it is the smallest one?*

Conventions:
* Powers of `2` include `2^0 = 1` (so `2` and `3` are adjacent).
* "Exactly one infinite component and no others besides isolated vertices" is stated as: some
  vertex `p₀` has an infinite component, and every vertex is either in that component or isolated.
* `main` states both questions in the affirmative, as a conjunction.
-/

namespace OMA.S_mo_503329

/-- The graph `Γ` on the primes. -/
def Γ : SimpleGraph {p : ℕ // p.Prime} :=
  SimpleGraph.fromRel fun p q => ∃ k : ℕ, p.1 + 2 ^ k = q.1

/-- `p` is an isolated vertex of `Γ`. -/
def Isolated (p : {p : ℕ // p.Prime}) : Prop := ∀ q, ¬ Γ.Adj p q

/-- The questions of mo-503329, in the affirmative. -/
theorem main :
    (∃ p₀, {q | Γ.Reachable p₀ q}.Infinite ∧ (∀ q, Γ.Reachable p₀ q ∨ Isolated q) ∧
      {q | Isolated q}.Infinite) ∧
    (∀ hp : (52504261 : ℕ).Prime, Isolated ⟨52504261, hp⟩) ∧
    ∀ q : {p : ℕ // p.Prime}, q.1 < 52504261 → ¬ Isolated q := by
  sorry

end OMA.S_mo_503329
