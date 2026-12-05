import Mathlib

/-!
# Polynomial-time recognition of three-directional orthogonal ray graphs

Source: https://mathoverflow.net/questions/313327
Credit: @leyanpan

Chaplick, Kindermann, Lipp and Wolff, *Solving Optimization Problems on
Orthogonal Ray Graphs*, use representations in which no two anchors have the
same horizontal or vertical coordinate. Directions are right, left and up.
The input is a binary row-major adjacency matrix, including its diagonal.
-/

namespace OMA.S_mo_313327

inductive Direction where
  | right | left | up

/-- The closed half-line with anchor (x,y) and the indicated direction. -/
def ray (x y : ℝ) : Direction → Set (ℝ × ℝ)
  | .right => {p | x ≤ p.1 ∧ p.2 = y}
  | .left  => {p | p.1 ≤ x ∧ p.2 = y}
  | .up    => {p | p.1 = x ∧ y ≤ p.2}

def ThreeDirectional {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (x y : Fin n → ℝ) (d : Fin n → Direction),
    Function.Injective x ∧ Function.Injective y ∧
    ∀ i j, i ≠ j →
      (G.Adj i j ↔ (ray (x i) (y i) (d i) ∩ ray (x j) (y j) (d j)).Nonempty)

noncomputable def encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact (List.finRange n).flatMap fun u =>
    (List.finRange n).map fun v => decide (G.Adj u v)

def Recognition (input : List Bool) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), encodeGraph G = input ∧ ThreeDirectional G

/-- A deterministic polynomial-time recognizer over finite stack alphabets. -/
theorem main : ∃ decideGraph : List Bool → Bool,
    (∃ machine : Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) decideGraph,
      ∀ s, Finite (machine.tm.Γ s)) ∧
    ∀ input, decideGraph input = true ↔ Recognition input := by
  sorry

end OMA.S_mo_313327
