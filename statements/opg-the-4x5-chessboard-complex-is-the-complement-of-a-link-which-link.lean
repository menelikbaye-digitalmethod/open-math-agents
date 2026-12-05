import Mathlib

namespace OMA.S_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link

open Set
open scoped BigOperators

noncomputable section

abbrev Cell := Fin 4 × Fin 5
abbrev ChessCoordinates := EuclideanSpace ℝ Cell

/-- Barycentric realization of the nonattacking-rook complex, with its vertices removed. -/
def IdealChessboard : Set ChessCoordinates :=
  {x | (∀ c, 0 ≤ x c) ∧ (∑ c, x c = 1) ∧
    (∀ c d, c ≠ d → 0 < x c → 0 < x d → c.1 ≠ d.1 ∧ c.2 ≠ d.2) ∧
    ∃ c d, c ≠ d ∧ 0 < x c ∧ 0 < x d}

/-- Crossing and seam events below the twist boxes in Görner's Figure 1.27.
A crossing j has the strand in slot j−1 move to the right and pass over slot j.
The events 20 and −20 rotate all slots to the right and left, respectively. -/
def diagramBody : List ℤ :=
  [2, 11, 3, 13, 14, 4, -20, 4, 14, 6, 15, 16, 17,
   7, 8, 9, 18, 20, 11, 1, 2, 12, 13, 3, 15, 4,
   5, 6, 16, 17, -20, 17, 6, 18, 8, 9, 19, 20, 1,
   11, 3, 12, 13, 14, 4, -20, 4, 5, 14, 6, 16, 17,
   7, 8, 18, 10, 19, 20, 1, 2, 12, 13, 14, 3, 15,
   5, 6, 16, 17, 7, 19, -20, 7, 8, 9, 19, 20, 1,
   2, 11, 3, 13, 14, 4, -20, 4, 14, 6, 15, 16, 17,
   7, 8, 9, 18, 20, 11, 1, 2, 12, 13, 3, 15, 4,
   5, 6, 16, 17, -20, 17, 6, 18, 8, 9, 19, 20, 1,
   11, 3, 12, 13, 14, 4, 5, -20, 5, 14, 6, 16, 17,
   7, 8, 18, 10, 19, 20, 1, 2, 12, 13, 14, 3, 15,
   5, 6, 16, 17, 7, 19, -20, 7, 8, 9, 19, 20, 1]

/-- The +1 Rolfsen full twist, adding +1 linking between each pair of strands.
With the chosen outward normal its adjacent moves have the right-hand strand over. -/
def fullTwist (start count : ℕ) : List ℤ :=
  (List.replicate count ((List.range (count - 1)).map
    fun j => -(Int.ofNat (start + j + 1)))).flatten

def diagram : List ℤ := fullTwist 0 13 ++ fullTwist 13 7 ++ diagramBody

/-- The first coordinate is the horizontal circle parameter and the second is a normal height. -/
def braidStep (crossing : ℤ) (slot : Fin 20) (t : ℝ) : ℝ × ℝ :=
  let a : ℝ := slot.val
  if crossing = 20 then ((a + t) / 20, 0)
  else if crossing = -20 then ((a - t) / 20, 0)
  else
    let h := (if 0 < crossing then 1 else -1) * Real.sin (Real.pi * t) / 80
    if slot.val + 1 = crossing.natAbs then ((a + t) / 20, h)
    else if slot.val = crossing.natAbs then ((a - t) / 20, -h)
    else (a / 20, 0)

abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev ThreeSphere := Metric.sphere (0 : Ambient) 1

/-- A neighborhood of the standard Heegaard torus in the unit three-sphere. -/
def torusPoint (x y height : ℝ) : Ambient :=
  let r := Real.sqrt (1 / 2 - height)
  let s := Real.sqrt (1 / 2 + height)
  WithLp.toLp 2 ![r * Real.cos (2 * Real.pi * x), r * Real.sin (2 * Real.pi * x),
    s * Real.cos (2 * Real.pi * y), s * Real.sin (2 * Real.pi * y)]

/-- The specific twenty-component link of Figure 1.27, closed along the time circle. -/
def chessboardLink : Set ↥ThreeSphere :=
  {z | ∃ (k : Fin diagram.length) (slot : Fin 20) (t : ℝ), t ∈ Icc 0 1 ∧
    let u := braidStep (diagram.get k) slot t
    z.val = torusPoint u.1 ((k.val + t) / (diagram.length : ℝ)) u.2}

theorem main : Nonempty (↥IdealChessboard ≃ₜ {z : ↥ThreeSphere // z ∉ chessboardLink}) := by
  sorry

end

end OMA.S_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link
