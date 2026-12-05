import Mathlib

/-!
# Four-piece dissection for the unit square

Source: https://math.stackexchange.com/questions/253518
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We give the area-one case of the bound A+3. Each copy of the unit
square splits along its diagonal into two congruent triangles. The four
quarter-turn copies of the lower triangle tile the diamond
|x| + |y| ≤ 1, a square of side √2 rotated by 45 degrees.
The placed pieces overlap only on the coordinate axes.
-/

namespace OMA.S_mse_253518

abbrev Point := ℝ × ℝ

def square : Set Point := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
def lower : Set Point := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}
def upper : Set Point := {p | p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ 1 ≤ p.1+p.2}

def halfTurn (p : Point) : Point := (1-p.1,1-p.2)

def rotate (i : Fin 4) (p : Point) : Point :=
  ![p,(-p.2,p.1),(-p.1,-p.2),(p.2,-p.1)] i

def diamond : Set Point := {p | |p.1|+|p.2| ≤ 1}

theorem main :
    lower ∪ upper = square ∧ upper = halfTurn '' lower ∧
    (∀ p : Point, p ∈ diamond ↔ ∃ i : Fin 4, p ∈ rotate i '' lower) ∧
    (∀ (p : Point) (i j : Fin 4), p.1 ≠ 0 → p.2 ≠ 0 →
      p ∈ rotate i '' lower → p ∈ rotate j '' lower → i = j) := by
  sorry

end OMA.S_mse_253518