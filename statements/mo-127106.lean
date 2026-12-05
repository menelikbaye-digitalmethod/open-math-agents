import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Conj

/-!
# Elements of minimal length in normal closures of elements in free groups

Source: https://mathoverflow.net/questions/127106
Credit: @yhay81

For a cyclically reduced `w` in a free group, the question asks about the elements of minimal
length in the normal closure `ncl(w)`, and when such an element is a trivial normal root of `w`
(conjugate to `w^{±1}`). A comment answers that there are no good answers in general: sometimes
there are no non-trivial normal roots (when `w` is a proper power), and "sometimes such normal
roots exist, e.g. `[x, y] ∈ ⟨⟨x y^2013⟩⟩`".

Stated here is that example, in the free group on `x = of 0` and `y = of 1` with
`w = x y^2013`: the commutator `[x, y] = x y x⁻¹ y⁻¹` lies in the normal closure of `w`, it is
not `1`, and it is conjugate neither to `w` nor to `w⁻¹`, so it is a non-trivial normal root
of `w`.

Not stated here: the word lengths (`[x, y]` has length `4`, `w` has length `2014`), the general
questions, and the question about `ncl(w) ∩ ncl(v)`.
-/

namespace OMA.S_mo_127106

/-- The generator `x`. -/
def x : FreeGroup (Fin 2) := FreeGroup.of 0

/-- The generator `y`. -/
def y : FreeGroup (Fin 2) := FreeGroup.of 1

/-- The comment's element `w = x y^2013`. -/
def w : FreeGroup (Fin 2) := x * y ^ 2013

/-- The commutator `[x, y] = x y x⁻¹ y⁻¹`. -/
def c : FreeGroup (Fin 2) := x * y * x⁻¹ * y⁻¹

theorem main :
    c ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) ∧ c ≠ 1 ∧
      ¬ IsConj c w ∧ ¬ IsConj c w⁻¹ := by
  sorry

end OMA.S_mo_127106
