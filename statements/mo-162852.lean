import Mathlib

/-!
# Coin reversal puzzle with one hand and two stacks
Source: https://mathoverflow.net/questions/162852
-/
namespace OMA.S_mo_162852

/-- The hand is written from bottom to top; the two table stacks from top to bottom. -/
abbrev State := List ℕ × List ℕ × List ℕ

inductive Drop : State → State → Prop
  | left (a : ℕ) (h l r : List ℕ) : Drop (a :: h, l, r) (h, a :: l, r)
  | right (a : ℕ) (h l r : List ℕ) : Drop (a :: h, l, r) (h, l, a :: r)

/-- A pickup transfers any nonempty top segment of one table stack to the hand. -/
inductive Pick : State → State → Prop
  | left (h p q r : List ℕ) (hp : p ≠ []) :
      Pick (h, p ++ q, r) (p.reverse ++ h, q, r)
  | right (h l p q : List ℕ) (hp : p ≠ []) :
      Pick (h, l, p ++ q) (p.reverse ++ h, l, q)

/-- A legal sequence of moves, indexed by the number of pickup events. -/
inductive Run : State → ℕ → State → Prop
  | done (s : State) : Run s 0 s
  | drop {s t u : State} {k : ℕ} : Drop s t → Run t k u → Run s k u
  | pick {s t u : State} {k : ℕ} : Pick s t → Run t k u → Run s (k + 1) u

def falls : List ℕ → List ℕ → List ℕ → Finset State
  | [], l, r => {([], l, r)}
  | a :: h, l, r => insert (a :: h, l, r) (falls h (a :: l) r ∪ falls h l (a :: r))

def lifts (s : State) : Finset State :=
  let (h, l, r) := s
  ((Finset.range l.length).image fun i => ((l.take (i + 1)).reverse ++ h, l.drop (i + 1), r)) ∪
  ((Finset.range r.length).image fun i => ((r.take (i + 1)).reverse ++ h, l, r.drop (i + 1)))

def table (s : State) : ℕ → Finset State
  | 0 => falls s.1 s.2.1 s.2.2
  | k + 1 => falls s.1 s.2.1 s.2.2 ∪
      (falls s.1 s.2.1 s.2.2).biUnion (fun t => (lifts t).biUnion (fun u => table u k))

def initial (n : ℕ) : State := (List.range n, [], [])
def flipped (n : ℕ) : State := ((List.range n).reverse, [], [])

def answer (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if flipped n ∈ table (initial n) k then 0 else 1

theorem main : ∀ n : ℕ, IsLeast {k | Run (initial n) k (flipped n)} (answer n) := by sorry

end OMA.S_mo_162852
