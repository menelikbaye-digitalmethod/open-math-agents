import Mathlib.Data.ZMod.Defs

/-!
# Is the orthocenter "(roughly) equationally finitely-based"?

Source: https://mathoverflow.net/questions/426245
Credit: @yhay81

The question asks whether the "almost everywhere" equational theory `T` of the orthocenter
function `orth(x, y, z)` is finitely based, listing the symmetry equations `S₁`, `S₂`
(`orth(x,y,z) = orth(x,z,y) = orth(y,z,x)`), involutivity `I`
(`orth(orth(x,y,z),y,z) = x`) and Matt F.'s equation `E`
(`orth(orth(x,y,z),orth(x,y,w),y) = orth(orth(x,y,z),orth(x,z,w),z)`). The answer proves the
identity `(P)`: `orth(a, b, orth(a, c, c'')) = a`, where `d' = orth(a,b,d)`,
`e' = orth(a,b,e)`, `c' = orth(e,e',c)`, `c'' = orth(d,d',c')`, and shows that `(P)` does not
follow from `S₁, S₂, I, E`, even when only assignments are considered in which every
application of `orth` has three pairwise distinct arguments. Its countermodel is the sixteen
element algebra `A = 𝔽₂² × 𝔽₂²` with
`o((x,α),(y,β),(z,γ)) = (x+y+z, α+β+γ+ε(x,y,z) η)`, `ε(x,y,z) = 1` iff `x = y = z`,
`η = (0, 1)`, and the assignment encoded as `(a,b,c,d,e) = (0,2,4,1,8)` (upper two bits in
the first factor, lower two bits in the second, `η` the lowest bit).

That countermodel claim is stated here: `o` satisfies `S₁`, `S₂`, `I` and `E` for all
arguments, and at that assignment all six applications of `o` in `(P)` have pairwise distinct
arguments while `(P)` fails.

Not stated here: the geometric proof of `(P)` for the orthocenter, the collapse of `T` under
ordinary equational logic, the identity `(J)`, and the question whether `T` is finitely based.
-/

namespace OMA.S_mo_426245

/-- The field `𝔽₂` and the factor `𝔽₂²`. -/
abbrev F := ZMod 2 × ZMod 2

/-- The sixteen-element carrier `𝔽₂² × 𝔽₂²`. -/
abbrev A := F × F

/-- `η = (0, 1)`. -/
def η : F := (0, 1)

/-- The answer's operation. -/
def o (p q r : A) : A :=
  (p.1 + q.1 + r.1, p.2 + q.2 + r.2 + if p.1 = q.1 ∧ q.1 = r.1 then η else 0)

/-- Three pairwise distinct arguments. -/
def Distinct3 (x y z : A) : Prop := x ≠ y ∧ y ≠ z ∧ x ≠ z

/-- The elements encoded by the integers `0, 2, 4, 1, 8`. -/
def a : A := ((0, 0), (0, 0))
def b : A := ((0, 0), (1, 0))
def c : A := ((0, 1), (0, 0))
def d : A := ((0, 0), (0, 1))
def e : A := ((1, 0), (0, 0))

/-- `o` satisfies `S₁, S₂, I, E`, but `(P)` fails at `(a,b,c,d,e)`, where all applications of
`o` have pairwise distinct arguments. -/
theorem main :
    (∀ x y z : A, o x y z = o x z y) ∧ (∀ x y z : A, o x y z = o y z x) ∧
      (∀ x y z : A, o (o x y z) y z = x) ∧
      (∀ x y z w : A, o (o x y z) (o x y w) y = o (o x y z) (o x z w) z) ∧
      (let d' := o a b d
       let e' := o a b e
       let c' := o e e' c
       let c'' := o d d' c'
       let h := o a c c''
       Distinct3 a b d ∧ Distinct3 a b e ∧ Distinct3 e e' c ∧ Distinct3 d d' c' ∧
         Distinct3 a c c'' ∧ Distinct3 a b h ∧ o a b h ≠ a) := by
  sorry

end OMA.S_mo_426245
