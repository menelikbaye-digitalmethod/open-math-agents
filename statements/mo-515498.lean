import Mathlib

/-!
# Six circles in a rectangle

Source: https://mathoverflow.net/questions/515498
Credit: @LordMike

'The diagram shows a rectangle, six circles, and a red line segment joining the centres of two
circles. Wherever things look tangent, they are tangent. (The tangencies imply that there are three
pairs of congruent circles.) [...] Show that the length of the red line segment equals the height
of the rectangle, using only pure geometry (no coordinates, no trigonometry, no polynomials). [...]'

The source asks for a proof by pure geometry; that restriction is not expressible here, so the
statement is only the equality, which is already known (coordinate proofs are in the answers).

The source gives the configuration only as a figure. The reading used here is the one written out
in the answers (the answer to the MathOverflow post, and the coordinate set-up in the answers to the
same question at https://math.stackexchange.com/questions/5112314). The rectangle has centre `0`,
half-width `w` and half-height `h`, with sides parallel to the axes. In the top row, from left to
right, are the circle `A` of radius `a` in the top left corner (centre `(-w + a, h - a)`), the
circle `B` of radius `b` touching the top side (centre `(x, h - b)`), and the circle `C` of radius
`c` in the top right corner (centre `(w - c, h - c)`). The other three circles `A'`, `B'`, `C'` are
their images under the half-turn about the centre of the rectangle (the three congruent pairs; this
symmetry is taken as part of the configuration; the source says it follows from the tangencies).
The tangencies used: `A` touches `B`, `B` touches `C`, `B` touches `A'`, `A` touches `C'` (both lie
along the left side), and `B` touches `B'`, which by the symmetry says that `B` passes through the
centre. The hypotheses `a < h`, `c < h` say that the centres of the corner circles lie above the
horizontal midline (no circle touches both the top and the bottom side), and `-w + a < x`,
`x < w - c` say that the centre of `B` lies strictly between those of `A` and `C`. The red segment
joins the centres of `A` and `A'`. These conditions fix the figure up to scale (`a / h` is about
`0.6066`, `b / h` about `0.5210`, `c / h` about `0.4037`, `w / h` about `1.5259`).
-/

namespace OMA.S_mo_515498

theorem main : ∀ w h a b c x : ℝ, 0 < a → 0 < b → 0 < c → a < h → c < h → -w + a < x → x < w - c →
    dist (!₂[-w + a, h - a] : EuclideanSpace ℝ (Fin 2)) !₂[x, h - b] = a + b →
    dist (!₂[x, h - b] : EuclideanSpace ℝ (Fin 2)) !₂[w - c, h - c] = b + c →
    dist (!₂[x, h - b] : EuclideanSpace ℝ (Fin 2)) !₂[w - a, -(h - a)] = a + b →
    dist (!₂[-w + a, h - a] : EuclideanSpace ℝ (Fin 2)) !₂[-w + c, -(h - c)] = a + c →
    dist (!₂[x, h - b] : EuclideanSpace ℝ (Fin 2)) 0 = b →
    dist (!₂[-w + a, h - a] : EuclideanSpace ℝ (Fin 2)) !₂[w - a, -(h - a)] = 2 * h := by
  sorry

end OMA.S_mo_515498
