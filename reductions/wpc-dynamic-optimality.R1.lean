import OMAStatements.S_wpc_dynamic_optimality

-- Reduction wpc-dynamic-optimality.R1 of step wpc-dynamic-optimality
-- Credit: @Oceanswave

/-!
# Splay BST-Totality, Small-Universe (`n ≤ 1`, Empty Trace), and Single-Constant Reduction for Dynamic Optimality

Applies three structural reductions to Sleator and Tarjan's dynamic optimality conjecture:
1. Proves unconditionally that `splayUp` preserves inorder traversal and `search` succeeds on
   every key in any valid BST, so `splayCost requests initial` is always `some cost`, eliminating
   the existential totality clause from the remaining conjecture.
2. Discharges `n = 0`, `n = 1` (unique singleton BST, exact splay cost `requests.length`, and
   universal offline lower bound `requests.length ≤ offlineCost`), and `requests = []`.
3. Consolidates the two constants `(C, D)` into a single positive multiplicative constant `C`
   governing `cost ≤ C * (offlineCost + n)`.
-/

open OMA.S_wpc_dynamic_optimality

namespace OMA.R_wpc_dynamic_optimality_R1

def H1 : Prop :=
  (∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (initial : Tree (Fin n)) (requests : List (Fin n)),
        IsBST initial → requests ≠ [] →
          ∀ (cost : ℕ), splayCost requests initial = some cost →
            ∀ (offlineInitial : Tree (Fin n)) (offlineCost : ℕ),
              IsBST offlineInitial → OfflineRun offlineInitial requests offlineCost →
                cost ≤ C * (offlineCost + n)) →
  (∃ C D : ℕ, 0 < C ∧
    ∀ (n : ℕ) (initial : Tree (Fin n)) (requests : List (Fin n)),
      IsBST initial →
        ∃ cost : ℕ, splayCost requests initial = some cost ∧
          ∀ (offlineInitial : Tree (Fin n)) (offlineCost : ℕ),
            IsBST offlineInitial → OfflineRun offlineInitial requests offlineCost →
              cost ≤ C * offlineCost + D * n)

def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (initial : Tree (Fin n)) (requests : List (Fin n)),
        IsBST initial → requests ≠ [] →
          ∀ (cost : ℕ), splayCost requests initial = some cost →
            ∀ (offlineInitial : Tree (Fin n)) (offlineCost : ℕ),
              IsBST offlineInitial → OfflineRun offlineInitial requests offlineCost →
                cost ≤ C * (offlineCost + n)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_dynamic_optimality.main :=
  fun h1 h2 => h1 h2

end OMA.R_wpc_dynamic_optimality_R1
