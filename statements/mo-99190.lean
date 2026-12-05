import Mathlib

/-! # Maintaining a search-optimal tree
https://mathoverflow.net/questions/99190

A finite numeric recurrence for the exact budget threshold in the reformulated game.
-/
namespace OMA.S_mo_99190
inductive Tree where
  | leaf
  | node (l r : Tree)
  deriving DecidableEq
open Tree

def leaves : Tree → ℕ
  | leaf => 1
  | node l r => leaves l + leaves r

def high : Tree → ℕ
  | leaf => 0
  | node l r => max (high l) (high r) + 1

def low : Tree → ℕ
  | leaf => 0
  | node l r => min (low l) (low r) + 1

def insertions : Tree → List Tree
  | leaf => [node leaf leaf]
  | node l r => (insertions l).map (fun u => node u r) ++ (insertions r).map (node l)

/-- Each entry gives the selected subtree and the operation of plugging its hole. -/
def holes : Tree → List (Tree × (Tree → Tree))
  | leaf => [(leaf, id)]
  | node l r => (node l r, id) :: ((holes l).map (fun (s,f) => (s, fun u => node (f u) r)) ++ (holes r).map (fun (s,f) => (s, fun u => node l (f u))))

/-- Finite-horizon existence of a winning contingent strategy; checking affordability
before natural subtraction implements loss on a negative balance. -/
def Wins : ℕ → ℕ → Tree → Prop
  | 0, _, _ => True
  | k+1, n, t => ∀ a ∈ insertions t, ∃ h ∈ holes a, ∃ u, leaves u = leaves h.1 ∧
      high (h.2 u) ≤ low (h.2 u) + 1 ∧ leaves u - 1 ≤ n ∧ Wins k (n - (leaves u - 1)) (h.2 u)

def shapes : ℕ → List Tree
  | 0 => [leaf]
  | d+1 => leaf :: (shapes d).flatMap (fun l => (shapes d).map (node l))

abbrev Cost := WithTop ℕ

def cheapest : List Cost → Cost
  | [] => ⊤
  | x :: xs => min x (cheapest xs)

def worst : List Cost → Cost
  | [] => 0
  | x :: xs => max x (worst xs)

/-- Bottom-up minimax budget, independent of the supplied bankroll. -/
def budget : ℕ → Tree → Cost
  | 0, _ => 0
  | k+1, t => worst ((insertions t).map fun a => cheapest ((holes a).flatMap fun h =>
      ((shapes (leaves h.1)).filter (fun u => leaves u = leaves h.1 ∧ high (h.2 u) ≤ low (h.2 u) + 1)).map
        (fun u => ((leaves u - 1 : ℕ) : Cost) + budget k (h.2 u))))

theorem main : ∀ K N : ℕ, Wins (2^K-1) N leaf ↔ budget (2^K-1) leaf ≤ (N : Cost) := by sorry
end OMA.S_mo_99190
