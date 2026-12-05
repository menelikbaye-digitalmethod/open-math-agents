import Mathlib

/-!
# Boolean cut width for complements of bounded-degree graphs
The Boolean cut value counts the distinct unions of neighborhoods on the opposite
shore. For complement maximum degree d each selected vertex misses at most d
vertices on that shore. This bound applies to each cut of every decomposition.
The implications for the clique running time are discussed separately.

Source: https://mathoverflow.net/questions/279158
Credit: @RGerhardt-Pressmind
-/

namespace OMA.S_mo_279158

def unions {A B : Type} [DecidableEq A] [DecidableEq B] (left : Finset A)
    (N : A → Finset B) := left.powerset.image (fun s => s.biUnion N)

theorem main : ∀ {A B : Type} [DecidableEq A] [DecidableEq B] (left : Finset A) (right : Finset B)
    (N : A → Finset B) (d : ℕ), (∀ a ∈ left, N a ⊆ right) →
    (∀ a ∈ left, (right \ N a).card ≤ d) →
    (unions left N).card ≤ 1 + left.card * 2^d := by
  sorry

end OMA.S_mo_279158
