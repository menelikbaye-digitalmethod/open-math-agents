import Mathlib

/-! Source: https://mathoverflow.net/questions/480706 -/

namespace OMA.S_mo_480706

open Finset

def latticeAdj {n : ℕ} (u v : Fin n × Fin n) : Prop :=
  (u.1.val - v.1.val) + (v.1.val - u.1.val) +
    ((u.2.val - v.2.val) + (v.2.val - u.2.val)) = 1

/-- Count by the current vertex, the unvisited set, and the number of moves left. -/
def continuations {V : Type} [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (dest : V) : ℕ → V → Finset V → ℕ
  | 0, u, _ => if u = dest then 1 else 0
  | k + 1, u, S => ∑ v ∈ S.filter (adj u), continuations adj dest k v (S.erase v)

/-- The list describes the vertices after the fixed starting corner. -/
def CornerPaths (n : ℕ) :=
  {l : List (Fin (n + 1) × Fin (n + 1)) //
    l.length = (n + 1) ^ 2 - 1 ∧
    ((0, 0) :: l).Nodup ∧
    ((0, 0) :: l).IsChain latticeAdj ∧
    ((0, 0) :: l).getLastD (0, 0) = (Fin.last n, Fin.last n)}

theorem main : ∀ n : ℕ, Odd (n + 1) →
    letI : DecidableRel (@latticeAdj (n + 1)) := fun u v => inferInstanceAs (Decidable (_ = 1))
    Nat.card (CornerPaths n) =
      continuations latticeAdj (Fin.last n, Fin.last n) ((n + 1) ^ 2 - 1)
        (0, 0) (univ.erase (0, 0)) := by sorry

end OMA.S_mo_480706
