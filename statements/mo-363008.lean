import Mathlib

/-!
# A new theorem (discovered in 2013) equivalent to Brianchon theorem (the old theorem) discovered in XIX century?

Source: https://mathoverflow.net/questions/363008
Credit: @LordMike

'Special case: Let a hexagon $C_1C_2C_3C_4C_5C_6$ circumscribed a conic with two focus $O_1$, $O_2$.
Draw six circles $(C_1)$, ..., $(C_6)$ with centers $C_1$, ..., $C_6$ and radii $C_1O_1$, ...,
$C_6O_1$ respectively. Let circles $(C_i)$ meets circle $(C_{i+1})$ again at $A_i$ then six points
$A_1, ..., A_6$ lie on a circle, namely circle $(A)$. Similarly: Draw six circles with centers
$C_1$, ..., $C_6$ and radii $C_1O_2$, ..., $C_6O_2$ respectively. Let circles $(C_i)$ meets circle
$(C_{i+1})$ again at $B_i$ then six points $B_1, ..., B_6$ lie on a circle, namely the circle $(B)$.
Question 2: How can one prove the radius of circle $(A)$ is equal to the radius of circle $(B)$?'

Reading used here: the plane is `EuclideanSpace ℝ (Fin 2)` and the conic is the ellipse with foci
`O₁`, `O₂` and major axis `2 * a`, the set of points `p` with `dist p O₁ + dist p O₂ = 2 * a`, where
`dist O₁ O₂ < 2 * a`. The hexagon has vertices `C i`, indexed cyclically by `ZMod 6`, consecutive
vertices distinct, and it is circumscribed: every side line `C i, C (i + 1)` is tangent to the
ellipse, that is, meets it in exactly one point. `A i` is the second common point (other than `O₁`)
of the circles with centres `C i`, `C (i + 1)` through `O₁`; likewise `B i` with `O₂`. The claim is
that the six `A i` lie on a circle, the six `B i` lie on a circle, and the two circles have the same
radius `R`. (Question 1 of the source, a converse, is not part of this statement; neither is the
case of a hyperbola. The ellipse is not required to lie inside the hexagon.)
-/

namespace OMA.S_mo_363008

theorem main : ∀ (O₁ O₂ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (C A B : ZMod 6 → EuclideanSpace ℝ (Fin 2)),
    dist O₁ O₂ < 2 * a → (∀ i, C i ≠ C (i + 1)) →
    (∀ i, ∃! p, p ∈ line[ℝ, C i, C (i + 1)] ∧ dist p O₁ + dist p O₂ = 2 * a) →
    (∀ i, A i ≠ O₁ ∧ dist (C i) (A i) = dist (C i) O₁ ∧ dist (C (i + 1)) (A i) = dist (C (i + 1)) O₁) →
    (∀ i, B i ≠ O₂ ∧ dist (C i) (B i) = dist (C i) O₂ ∧ dist (C (i + 1)) (B i) = dist (C (i + 1)) O₂) →
    ∃ X Y R, ∀ i, dist (A i) X = R ∧ dist (B i) Y = R := by
  sorry

end OMA.S_mo_363008
