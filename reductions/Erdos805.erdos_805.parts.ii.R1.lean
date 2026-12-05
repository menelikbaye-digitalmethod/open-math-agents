import FormalConjectures.ErdosProblems.«805»

namespace OMA.R_Erdos805_erdos_805_parts_ii_R1

/--
Reduces Erdős Problem 805 (`parts.ii`, `d=58`: existence of locally Ramsey graphs on `n` vertices
with window `⌊(log n)^3⌋` and target `⌈log n⌉`) to an explicit exact-cardinality clique/complement-
clique formulation with threshold `N₀` and exponential-bracket bounds on `m` and `k`, eliminating
`HasRamseyGraphs`, `IsLocallyRamsey`, `IsIndepSet`, `Nat.floor`, `Nat.ceil`, and `Filter.atTop`.
-/
def H1 : Prop :=
  (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m k : ℕ,
    (m : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 → (Real.log (n : ℝ)) ^ 3 < (m : ℝ) + 1 →
    Real.exp ((k : ℝ) - 1) < (n : ℝ) → (n : ℝ) ≤ Real.exp (k : ℝ) →
    ∃ G : SimpleGraph (Fin n), ∀ S : Finset (Fin n), S.card = m →
      (∃ C ⊆ S, G.IsNClique k C) ∧ (∃ I ⊆ S, Gᶜ.IsNClique k I)) →
  Erdos805.HasRamseyGraphs (fun n ↦ ⌊Real.log (n : ℝ) ^ 3⌋₊)

def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m k : ℕ,
    (m : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 → (Real.log (n : ℝ)) ^ 3 < (m : ℝ) + 1 →
    Real.exp ((k : ℝ) - 1) < (n : ℝ) → (n : ℝ) ≤ Real.exp (k : ℝ) →
    ∃ G : SimpleGraph (Fin n), ∀ S : Finset (Fin n), S.card = m →
      (∃ C ⊆ S, G.IsNClique k C) ∧ (∃ I ⊆ S, Gᶜ.IsNClique k I)

theorem main : H1 → H2 → type_of% @Erdos805.erdos_805.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos805_erdos_805_parts_ii_R1
