import Mathlib

/-!
# Conjugacy classes of PGammaL(2,q)

Source: https://mathoverflow.net/questions/448792
Credit: @zarnab222-dev

The question says there are cycle types in PGammaL(2,9) which do not follow from the linear group
counterpart, namely [1,3,6], which does not seem to be derived from PGL(2,9) but exists under
the action z -> (z^3 + x + 1)/(z^3 + 1), where x in GF(9) satisfies x^2 = 2. Stated here, on the
projective line GF(9) together with infinity (10 points): (1) the map z -> (z^3+x+1)/(z^3+1) has
cycle type [1,3,6]; (2) no Moebius map z -> (az+b)/(cz+d) with ad - bc nonzero, i.e. no element
of PGL(2,9), has cycle type [1,3,6].
Conventions: GF(9) is F_3[x]/(x^2 - 2), an element (a, b) of ZMod 3 x ZMod 3 standing for a + b x,
with the product `mul9` and the inverse `inv9` (inv9 0 = 0) written out; `none` is infinity.
A map has cycle type [1,3,6] exactly when the minimal periods of the 10 points (searched in
1..10) are, up to order, 1, 3, 3, 3, 6, 6, 6, 6, 6, 6.
-/

namespace OMA.S_mo_448792

/-- `(a, b)` stands for `a + b x` with `x ^ 2 = 2`. -/
abbrev GF9 := ZMod 3 × ZMod 3

/-- Multiplication in `F_3[x]/(x^2 - 2)`. -/
def mul9 (p q : GF9) : GF9 := (p.1 * q.1 + 2 * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- Inverse in `F_3[x]/(x^2 - 2)`: `(a + b x)⁻¹ = (a - b x) N` with `N = a^2 - 2 b^2 = N⁻¹`. -/
def inv9 (p : GF9) : GF9 :=
  let n := p.1 * p.1 - 2 * p.2 * p.2
  (p.1 * n, -p.2 * n)

/-- The Moebius map `z ↦ (a z + b)/(c z + d)` on the projective line (`none` = infinity). -/
def mob (a b c d : GF9) : Option GF9 → Option GF9
  | none => if c = 0 then none else some (mul9 a (inv9 c))
  | some z =>
    if mul9 c z + d = 0 then none else some (mul9 (mul9 a z + b) (inv9 (mul9 c z + d)))

/-- The Frobenius `z ↦ z ^ 3`. -/
def frob (z : GF9) : GF9 := mul9 z (mul9 z z)

/-- The map `z ↦ (z ^ 3 + x + 1)/(z ^ 3 + 1)` of the question. -/
def f0 (p : Option GF9) : Option GF9 := mob (1, 0) (1, 1) (1, 0) (1, 0) (p.map frob)

/-- The 10 points of the projective line over GF(9). -/
def points : List (Option GF9) :=
  [none, some (0, 0), some (0, 1), some (0, 2), some (1, 0), some (1, 1), some (1, 2),
    some (2, 0), some (2, 1), some (2, 2)]

/-- Least `n` in `1..10` with `f^[n] p = p` (0 if none). -/
def period (f : Option GF9 → Option GF9) (p : Option GF9) : ℕ :=
  (((List.range 10).map (· + 1)).find? (fun n => decide (f^[n] p = p))).getD 0

/-- Cycle type `[1, 3, 6]`, read off from the minimal periods of the 10 points. -/
def HasType136 (f : Option GF9 → Option GF9) : Prop :=
  (points.map (period f)).Perm [1, 3, 3, 3, 6, 6, 6, 6, 6, 6]

theorem main : HasType136 f0 ∧
    ∀ a b c d : GF9, mul9 a d - mul9 b c ≠ 0 → ¬ HasType136 (mob a b c d) := by
  sorry

end OMA.S_mo_448792
