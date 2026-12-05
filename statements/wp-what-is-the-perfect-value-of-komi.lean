import Mathlib

/-!
# What is the perfect value of komi?

Source: https://en.wikipedia.org/wiki/Komi_(Go)#Perfect_Komi
Credit: @flash631

Komi is the number of points added to White's score for moving second.
The source suggests seven under area scoring. We fix the base Tromp–Taylor
rules on an empty 19 × 19 board. In particular, a placement may not repeat any
earlier coloring, two consecutive passes end the game, and scoring uses the
stones on the final board. Empty regions bordering both colors score for neither.

Perfect play gives a draw at seven if Black can secure at least seven points
of raw lead and White can hold that lead to at most seven. The two players may
use different strategies. Positional superko makes the game finite: each
placement produces a new board, and there can be at most one pass between
placements before the final two passes.

Rules: https://tromp.github.io/go.html (Logical Rules 1–10).
-/

namespace OMA.S_wp_what_is_the_perfect_value_of_komi

abbrev Point := Fin 19 × Fin 19

inductive Side where
  | black
  | white
  deriving DecidableEq

def Side.other : Side → Side
  | .black => .white
  | .white => .black

abbrev Board := Point → Option Side

def empty : Board := fun _ => none

/-- Points are adjacent when one coordinate agrees and the other differs by one. -/
def adjacent (p q : Point) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

/-- Walk through points of the starting color and take one last step to the target color. -/
def reaches (b : Board) (p : Point) (target : Option Side) : Prop :=
  b p ≠ target ∧
    ∃ q, Relation.ReflTransGen (fun x y => adjacent x y ∧ b y = b p) p q ∧
      ∃ r, adjacent q r ∧ b r = target

/-- Remove all stones of this side whose group has no liberty on the given board. -/
noncomputable def clear (b : Board) (c : Side) : Board := by
  classical
  exact fun p => if b p = some c ∧ ¬ reaches b p none then none else b p

/-- Board change for a placement. The game rules check vacancy and prior boards. -/
noncomputable def place (b : Board) (c : Side) (p : Point) : Board :=
  clear (clear (Function.update b p (some c)) c.other) c

/-- Count a side's stones and the empty points that reach only that side. -/
noncomputable def score (b : Board) (c : Side) : Nat := by
  classical
  exact (Finset.univ.filter fun p =>
    b p = some c ∨ (b p = none ∧ reaches b p (some c) ∧ ¬ reaches b p (some c.other))).card

/-- Black's score minus White's score, before komi. -/
noncomputable def margin (b : Board) : Int :=
  (score b .black : Int) - (score b .white : Int)

structure Position where
  board : Board
  toMove : Side
  seen : List Board
  passes : Nat

/-- The initial coloring already counts for positional superko. -/
def initial : Position := ⟨empty, .black, [empty], 0⟩

/-- Passing repeats the current coloring. A placement must produce a new coloring
after both clearing operations. Two successive passes end play. -/
inductive Step : Position → Position → Prop where
  | pass (s : Position) (live : s.passes < 2) :
      Step s ⟨s.board, s.toMove.other, s.seen, s.passes + 1⟩
  | stone (s : Position) (p : Point) (live : s.passes < 2)
      (vacant : s.board p = none) (fresh : place s.board s.toMove p ∉ s.seen) :
      Step s ⟨place s.board s.toMove p, s.toMove.other,
        place s.board s.toMove p :: s.seen, 0⟩

/-- A strategy for `player` reaches a final board satisfying `goal` against
every legal reply. The player chooses a successor only on their own turn. -/
inductive Forces (player : Side) (goal : Board → Prop) : Position → Prop where
  | terminal {s : Position} (twoPasses : s.passes = 2) (result : goal s.board) :
      Forces player goal s
  | own {s t : Position} (turn : s.toMove = player) (legal : Step s t)
      (continuation : Forces player goal t) : Forces player goal s
  | opponent {s : Position} (turn : s.toMove ≠ player) (live : s.passes < 2)
      (replies : ∀ t, Step s t → Forces player goal t) : Forces player goal s

/-- Both players can guarantee at least a draw with seven points of compensation for White. -/
theorem main :
    Forces .black (fun b => 7 ≤ margin b) initial ∧
    Forces .white (fun b => margin b ≤ 7) initial := by
  sorry

end OMA.S_wp_what_is_the_perfect_value_of_komi

