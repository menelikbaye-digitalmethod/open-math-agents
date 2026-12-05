import Mathlib

/-!
# Counting necklaces with a fixed letter `k-1` at position `j` (small cases)

The question: for k-ary strings `a_1 ... a_n`, a necklace is the lexicographically smallest
rotation of its class. For fixed `1 ≤ j ≤ n`, how many necklaces have `a_j = k-1`
(is there a closed form)?

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes:
* This formalizes only finite special cases of the counting function, not a closed form:
  `(n,k) = (6,2), (4,3), (5,3), (6,3)` and every position `j = 1..n`.
* A necklace is a string `s : Fin n → Fin k` whose list is `≤` (lexicographic order on lists)
  all of its rotations `List.rotate`, i.e. the lexicographically smallest representative.
* `count n k j` counts necklaces with `s j = k - 1` (`j` is 0-indexed in Lean, so the lists
  below are indexed by `j = 1..n` of the question).
* Controls: the total number of binary necklaces of length 6 is 14 (example below).

Source: https://mathoverflow.net/questions/326691
-/

namespace OMA.S_mo_326691

/-- `s` is the lexicographically smallest among its rotations. -/
def IsNecklace {n k : ℕ} (s : Fin n → Fin k) : Prop :=
  ∀ r ∈ Finset.range n, List.ofFn s ≤ (List.ofFn s).rotate r

instance {n k : ℕ} (s : Fin n → Fin k) : Decidable (IsNecklace s) := by
  unfold IsNecklace; infer_instance

/-- Number of necklaces of length `n` over `k` letters with `s j = k - 1`. -/
def count (n k : ℕ) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun s : Fin n → Fin k => IsNecklace s ∧ (s j : ℕ) = k - 1)).card

example : (Finset.univ.filter (fun s : Fin 6 → Fin 2 => IsNecklace s)).card = 14 := by
  decide +kernel

theorem main :
    List.ofFn (fun j : Fin 6 => count 6 2 j) = [1, 5, 7, 8, 8, 13] ∧
    List.ofFn (fun j : Fin 4 => count 4 3 j) = [1, 8, 9, 14] ∧
    List.ofFn (fun j : Fin 5 => count 5 3 j) = [1, 13, 19, 23, 29] ∧
    List.ofFn (fun j : Fin 6 => count 6 3 j) = [1, 29, 46, 54, 55, 75] := by sorry

end OMA.S_mo_326691
