import FormalConjectures.ErdosProblems.«644»

-- Reduction Erdos644.erdos_644.parts.i.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos644_erdos_644_parts_i_R1

open Filter Asymptotics

def H1 : Prop :=
  (
  (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (V : Type) (F : Set (Finset V)),
      (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
        ∃ S : Finset V, S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
      ∃ T : Finset V, 4 * m * T.card ≤ (3 * m + 4) * k ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e) ∧
  (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ (V : Type) (F : Set (Finset V)),
      (∀ e ∈ F, e.card = k) ∧
      (∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
        ∃ S : Finset V, S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) ∧
      ∀ T : Finset V, (∀ e ∈ F, ∃ x ∈ T, x ∈ e) → 3 * m * k ≤ 4 * m * T.card + 4 * k)
  ) →
  (fun k ↦ ((Hypergraph.subfamilyTransversalBound k 7 2).toNat : ℝ)) ~[atTop]
    (fun k ↦ (3 / 4 : ℝ) * k)

def H2 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (V : Type) (F : Set (Finset V)),
      (∀ e ∈ F, e.card = k) →
      (∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
        ∃ S : Finset V, S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) →
      ∃ T : Finset V, 4 * m * T.card ≤ (3 * m + 4) * k ∧ ∀ e ∈ F, ∃ x ∈ T, x ∈ e) ∧
  (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ (V : Type) (F : Set (Finset V)),
      (∀ e ∈ F, e.card = k) ∧
      (∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
        ∃ S : Finset V, S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) ∧
      ∀ T : Finset V, (∀ e ∈ F, ∃ x ∈ T, x ∈ e) → 3 * m * k ≤ 4 * m * T.card + 4 * k)

theorem main : H1 → H2 → type_of% @Erdos644.erdos_644.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos644_erdos_644_parts_i_R1
