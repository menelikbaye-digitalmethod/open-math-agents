import Mathlib

/-!
# Are infinite loops possible in the game Prodway?

Source: https://mathoverflow.net/questions/455347

Black and White play on an n × n board; Black owns the top and bottom edges, White the left and
right. A move places a stone on an empty point, or pushes an enemy stone to an adjacent empty point,
takes its place, and removes the other enemy stones that share a crosscut with the pushed stone. The
placed stone may not end in a crosscut, and `late` says whether this is tested before or after the
removals, since the source leaves it open. A player wins when a chain of their stones joins their
two edges, and a player with no legal move is skipped. `main` asks, under both readings, for a board
size and a game from the empty board that never ends and repeats periodically.
-/

namespace OMA.S_mo_455347

inductive Stone
  | black
  | white
  deriving DecidableEq

def Stone.other : Stone → Stone
  | .black => .white
  | .white => .black

abbrev Board (n : ℕ) := Fin n → Fin n → Option Stone

def cell {n : ℕ} (b : Board n) (r c : ℕ) : Option Stone :=
  if h : r < n ∧ c < n then b ⟨r, h.1⟩ ⟨c, h.2⟩ else none

def Crosscut {n : ℕ} (b : Board n) (i j : ℕ) : Prop :=
  ∃ s : Stone, cell b i j = some s ∧ cell b (i + 1) (j + 1) = some s ∧
    cell b i (j + 1) = some s.other ∧ cell b (i + 1) j = some s.other

def InArea (i j r c : ℕ) : Prop := (r = i ∨ r = i + 1) ∧ (c = j ∨ c = j + 1)

def InCrosscut {n : ℕ} (b : Board n) (r c : ℕ) : Prop :=
  ∃ i j, InArea i j r c ∧ Crosscut b i j

def ShareCrosscut {n : ℕ} (b : Board n) (r c r' c' : ℕ) : Prop :=
  ∃ i j, InArea i j r c ∧ InArea i j r' c' ∧ Crosscut b i j

def Adjacent (r c r' c' : ℕ) : Prop :=
  (r = r' ∧ (c + 1 = c' ∨ c' + 1 = c)) ∨ (c = c' ∧ (r + 1 = r' ∨ r' + 1 = r))

def setCell {n : ℕ} (b : Board n) (r c : ℕ) (v : Option Stone) : Board n :=
  fun i j => if i.val = r ∧ j.val = c then v else b i j

structure Pos (n : ℕ) where
  board : Board n
  toMove : Stone

inductive Move
  | place (r c : ℕ)
  | push (r c r' c' : ℕ)

def pushed {n : ℕ} (P : Pos n) (r c r' c' : ℕ) : Board n :=
  setCell (setCell P.board r' c' (some P.toMove.other)) r c (some P.toMove)

def Captured {n : ℕ} (b : Board n) (s : Stone) (r c : ℕ) (i j : Fin n) : Prop :=
  b i j = some s ∧ ¬ (i.val = r ∧ j.val = c) ∧ ShareCrosscut b i.val j.val r c

def Legal {n : ℕ} (late : Bool) (P : Pos n) : Move → Board n → Prop
  | .place r c, b' => r < n ∧ c < n ∧ cell P.board r c = none ∧
      (∀ i j, b' i j = setCell P.board r c (some P.toMove) i j) ∧ ¬ InCrosscut b' r c
  | .push r c r' c', b' => r < n ∧ c < n ∧ r' < n ∧ c' < n ∧ Adjacent r c r' c' ∧
      cell P.board r c = some P.toMove.other ∧ cell P.board r' c' = none ∧
      (∀ i j, (Captured (pushed P r c r' c') P.toMove.other r' c' i j → b' i j = none) ∧
        (¬ Captured (pushed P r c r' c') P.toMove.other r' c' i j →
          b' i j = pushed P r c r' c' i j)) ∧
      ¬ InCrosscut (if late then b' else pushed P r c r' c') r c

def Edge1 : Stone → ℕ → ℕ → Prop
  | .black, r, _ => r = 0
  | .white, _, c => c = 0

def Edge2 (n : ℕ) : Stone → ℕ → ℕ → Prop
  | .black, r, _ => r + 1 = n
  | .white, _, c => c + 1 = n

def Link {n : ℕ} (b : Board n) (s : Stone) (x y : ℕ × ℕ) : Prop :=
  cell b x.1 x.2 = some s ∧ cell b y.1 y.2 = some s ∧ Adjacent x.1 x.2 y.1 y.2

def Wins {n : ℕ} (b : Board n) (s : Stone) : Prop :=
  ∃ x y : ℕ × ℕ, cell b x.1 x.2 = some s ∧ Edge1 s x.1 x.2 ∧ cell b y.1 y.2 = some s ∧
    Edge2 n s y.1 y.2 ∧ Relation.ReflTransGen (Link b s) x y

def GameOver {n : ℕ} (P : Pos n) : Prop := Wins P.board .black ∨ Wins P.board .white

inductive Step {n : ℕ} (late : Bool) : Pos n → Pos n → Prop
  | move (P : Pos n) (m : Move) (b' : Board n) :
      ¬ GameOver P → Legal late P m b' → Step late P ⟨b', P.toMove.other⟩
  | skip (P : Pos n) :
      ¬ GameOver P → (∀ m b', ¬ Legal late P m b') → Step late P ⟨P.board, P.toMove.other⟩

def start (n : ℕ) : Pos n := ⟨fun _ _ => none, .black⟩

theorem main : ∀ late : Bool, ∃ n : ℕ, 0 < n ∧ ∃ f : ℕ → Pos n, f 0 = start n ∧
    (∀ k, Step late (f k) (f (k + 1))) ∧
    ∃ p N : ℕ, 0 < p ∧ ∀ k, N ≤ k → f (k + p) = f k := by
  sorry

end OMA.S_mo_455347
