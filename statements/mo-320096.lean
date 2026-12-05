import Mathlib

/-!
# Is each Choquet topological group strong Choquet?

Source: https://mathoverflow.net/questions/320096
Credit: ＠StanislavHronek94
Problem by Taras Banakh (MathOverflow; CC BY-SA 4.0).

The question: *A topological space X is called (strong) Choquet if the player II has a winning
strategy in the (strong) Choquet game. ... Problem. Is each Choquet topological group strong
Choquet?* This file states the affirmative answer.

Conventions. A topological group is `[Group G] [TopologicalSpace G] [IsTopologicalGroup G]` with
`G : Type`; no separation axiom is assumed (the source assumes none; a group and its quotient by
the closure of `{1}` have the same open sets, so both properties pass between them and the
Hausdorff case is equivalent).

*Choquet game*: player I plays nonempty open sets `U 0, U 1, ...`, player II answers nonempty open
`V n ⊆ U n`, and I must play `U (n + 1) ⊆ V n`; II wins if `⋂ n, V n` is nonempty. *Strong
Choquet game*: I plays pairs `(x n, U n)` with `U n` open, `x n ∈ U n` and `U (n + 1) ⊆ V n`;
II answers an open `V n` with `x n ∈ V n ⊆ U n`; II wins if `⋂ n, V n` is nonempty. A strategy
of II is a function `σ` from the list of I's moves so far (`List.ofFn` of the first `n + 1`
moves) to II's next move. It is *winning* if (a) against every legal partial play its answer is
legal, and (b) every infinite play that is legal for I (against `σ`'s answers) has nonempty
`⋂ n, V n`. Requiring (a) separately keeps a strategy from winning by making I's next move
impossible.
-/

namespace OMA.S_mo_320096

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    (∃ σ : List (Set G) → Set G,
      (∀ (U : ℕ → Set G) (n : ℕ),
        (∀ k ≤ n, IsOpen (U k) ∧ (U k).Nonempty ∧
          ∀ j, k = j + 1 → U k ⊆ σ (List.ofFn fun i : Fin (j + 1) => U i)) →
        IsOpen (σ (List.ofFn fun i : Fin (n + 1) => U i)) ∧
          (σ (List.ofFn fun i : Fin (n + 1) => U i)).Nonempty ∧
          σ (List.ofFn fun i : Fin (n + 1) => U i) ⊆ U n) ∧
      ∀ U : ℕ → Set G,
        (∀ k, IsOpen (U k) ∧ (U k).Nonempty ∧
          ∀ j, k = j + 1 → U k ⊆ σ (List.ofFn fun i : Fin (j + 1) => U i)) →
        (⋂ n, σ (List.ofFn fun i : Fin (n + 1) => U i)).Nonempty) →
    ∃ τ : List (G × Set G) → Set G,
      (∀ (P : ℕ → G × Set G) (n : ℕ),
        (∀ k ≤ n, IsOpen (P k).2 ∧ (P k).1 ∈ (P k).2 ∧
          ∀ j, k = j + 1 → (P k).2 ⊆ τ (List.ofFn fun i : Fin (j + 1) => P i)) →
        IsOpen (τ (List.ofFn fun i : Fin (n + 1) => P i)) ∧
          (P n).1 ∈ τ (List.ofFn fun i : Fin (n + 1) => P i) ∧
          τ (List.ofFn fun i : Fin (n + 1) => P i) ⊆ (P n).2) ∧
      ∀ P : ℕ → G × Set G,
        (∀ k, IsOpen (P k).2 ∧ (P k).1 ∈ (P k).2 ∧
          ∀ j, k = j + 1 → (P k).2 ⊆ τ (List.ofFn fun i : Fin (j + 1) => P i)) →
        (⋂ n, τ (List.ofFn fun i : Fin (n + 1) => P i)).Nonempty := by
  sorry

end OMA.S_mo_320096
