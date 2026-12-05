import Mathlib

/-!
# Deletion-contraction can beat addition-identification

Source: https://mathoverflow.net/questions/327297

A recursion stops at a chordal graph, tested by the existence of a perfect
elimination ordering. A step expands both children. We compare maximum branch
depth; the witness in the proof also separates total numbers of expansions
because deletion-contraction needs just one expansion in total.
-/
namespace OMA.S_mo_327297

abbrev Adj (n : ℕ) := Fin n → Fin n → Bool

structure State (n : ℕ) where
  active : List (Fin n)
  edges : Adj n

/-- Can the active vertices be removed in simplicial order? -/
def eliminate {n : ℕ} (E : Adj n) : ℕ → List (Fin n) → Bool
  | 0, V => V.isEmpty
  | k+1, V =>
    V.isEmpty || V.any (fun v =>
      let rest := V.erase v
      let N := rest.filter (E v)
      N.all (fun x => N.all (fun y => x == y || E x y)) && eliminate E k rest)

def chordal {n : ℕ} (s : State n) : Bool := eliminate s.edges s.active.length s.active

def changeEdge {n : ℕ} (s : State n) (a b : Fin n) (value : Bool) : State n :=
  ⟨s.active, fun x y => if (x == a && y == b) || (x == b && y == a) then value else s.edges x y⟩

def identify {n : ℕ} (s : State n) (a b : Fin n) : State n :=
  ⟨s.active.erase b, fun x y =>
    if x == y then false else
    if x == a then s.edges a y || s.edges b y else
    if y == a then s.edges x a || s.edges x b else s.edges x y⟩

/-- `add` selects addition-identification (true) or deletion-contraction (false).
    The bound is the number of expansions allowed along each root-to-leaf branch. -/
def within {n : ℕ} (add : Bool) : ℕ → State n → Bool
  | 0, s => chordal s
  | k+1, s => chordal s || s.active.any (fun a => s.active.any (fun b =>
    (a != b) && (s.edges a b != add) &&
      within add k (changeEdge s a b add) && within add k (identify s a b)))

theorem main : ∃ (n k : ℕ) (E : Adj n),
    (∀ a b, E a b = E b a) ∧ (∀ a, E a a = false) ∧
    within false k ⟨List.finRange n, E⟩ = true ∧
    within true k ⟨List.finRange n, E⟩ = false := by
  sorry

end OMA.S_mo_327297
