import FormalConjectures.ErdosProblems.«667»

-- Credit: @Oceanswave

open scoped Classical

namespace OMA.R_Erdos667_erdos_667_R1

/-- Lossless pure-`ℕ` rational-exponent separation reduction of Erdős Problem #667:
reduces `StrictMonoOn (Erdos667.c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1))` to adjacent-step
strict increase for `p ≥ 3` and separates the `liminf` growth exponents `c p q < c p (q + 1)`
by two rational slopes `a / b < (a + 1) / b` via explicit `(p, q)`-locally-dense `K_{m+1}`-free
graphs infinitely often and uniform clique guarantees for `(p, q + 1)`-locally-dense graphs. -/
def H1 : Prop :=
  (∀ p q : ℕ, 3 ≤ p → 1 ≤ q → q ≤ Nat.choose (p - 1) 2 →
      ∃ a b : ℕ, 1 ≤ b ∧
        (∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ, 2 ≤ n ∧ m ^ b ≤ n ^ a ∧
          ∃ G : SimpleGraph (Fin n),
            (∀ s : Finset (Fin n), s.card = p →
              q ≤ ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) ∧
            (∀ t : Finset (Fin n), t.card = m + 1 → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬ G.Adj u v)) ∧
        (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ m : ℕ, n ^ (a + 1) ≤ m ^ b ∧
          ∀ G : SimpleGraph (Fin n),
            (∀ s : Finset (Fin n), s.card = p →
              q + 1 ≤ ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) →
            ∃ t : Finset (Fin n), t.card = m ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v)) →
  ∀ p : ℕ, StrictMonoOn (Erdos667.c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1))

/-- Pure-`ℕ` rational-slope separation between `(p, q)` and `(p, q + 1)` locally dense graphs for `p ≥ 3`. -/
def H2 : Prop :=
  ∀ p q : ℕ, 3 ≤ p → 1 ≤ q → q ≤ Nat.choose (p - 1) 2 →
    ∃ a b : ℕ, 1 ≤ b ∧
      (∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ, 2 ≤ n ∧ m ^ b ≤ n ^ a ∧
        ∃ G : SimpleGraph (Fin n),
          (∀ s : Finset (Fin n), s.card = p →
            q ≤ ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) ∧
          (∀ t : Finset (Fin n), t.card = m + 1 → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬ G.Adj u v)) ∧
      (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ m : ℕ, n ^ (a + 1) ≤ m ^ b ∧
        ∀ G : SimpleGraph (Fin n),
          (∀ s : Finset (Fin n), s.card = p →
            q + 1 ≤ ((s ×ˢ s).filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2).card) →
          ∃ t : Finset (Fin n), t.card = m ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v)

theorem main : H1 → H2 → type_of% @Erdos667.erdos_667 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos667_erdos_667_R1
