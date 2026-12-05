import Mathlib

/-!
# Orthogonal decompositions of x^2 + y^2 over F_3 are not unique up to isometry

Source: https://mathoverflow.net/questions/446170
Credit: @zarnab222-dev

The question asks whether an orthogonal decomposition into indecomposable pieces is unique up to
isomorphism, and justifies the hypothesis of quadratic closure by the example: Let P(x,y) = Q(x,y) =
x^2 + y^2 acting on V := (F_3)^2. We get V = (1,0)F_3 + (0,1)F_3 but also V = (1,1)F_3 + (1,-1)F_3,
and Q restricted to (1,0)F_3 is isomorphic to Q restricted to (0,1)F_3, which is not isomorphic to Q
restricted to (1,1)F_3, which is isomorphic to Q restricted to (1,-1)F_3. This states that example:
both pairs of vectors are bases of (ZMod 3)^2 (nonzero determinant) and are orthogonal for the polar
form Q(v + w) - Q(v) - Q(w); and the isometry relations hold as claimed. Q restricted to the line
spanned by v is the form t -> Q(t v); two such lines spanned by v and w are isometric when some
linear bijection t v -> c t w (c nonzero) preserves the forms, that is when c^2 Q(w) = Q(v).
-/

namespace OMA.S_mo_446170

/-- The quadratic form Q(x, y) = x^2 + y^2 on (F_3)^2. -/
def Q (v : ZMod 3 × ZMod 3) : ZMod 3 := v.1 ^ 2 + v.2 ^ 2

/-- The polar bilinear form of Q. -/
def polar (v w : ZMod 3 × ZMod 3) : ZMod 3 := Q (v + w) - Q v - Q w

/-- The two vectors form a basis of (F_3)^2. -/
def IsBasis2 (v w : ZMod 3 × ZMod 3) : Prop := v.1 * w.2 - v.2 * w.1 ≠ 0

/-- The restrictions of Q to the lines spanned by v and by w are isometric: some linear bijection
t v -> c t w (c nonzero) carries one restricted form to the other. -/
def LineIso (v w : ZMod 3 × ZMod 3) : Prop := ∃ c : ZMod 3, c ≠ 0 ∧ ∀ t : ZMod 3, Q ((c * t) • w) = Q (t • v)

theorem main :
    (IsBasis2 (1, 0) (0, 1) ∧ polar (1, 0) (0, 1) = 0) ∧
    (IsBasis2 (1, 1) (1, -1) ∧ polar (1, 1) (1, -1) = 0) ∧
    LineIso (1, 0) (0, 1) ∧ ¬ LineIso (0, 1) (1, 1) ∧ LineIso (1, 1) (1, -1) := by
  sorry

end OMA.S_mo_446170
