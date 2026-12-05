import Mathlib

/-!
# Every element is a quotient of two short elements (degree at least 3)

Source: https://mathoverflow.net/questions/380963
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Setting of the question: `F` a field of characteristic zero, `L = F[α]` an extension of degree `d`;
an element `x = x₀ + x₁ α + ... + x_{d-1} α^{d-1}` is called short if `x_{d-1} = 0`. The question asks
under which conditions on `α` every element of `L^×` is a product of short elements, and remarks that
"it is easy to see that every element of `L` is a quotient of two short elements for `d ≥ 3`".

Formalized here: exactly that remark. `pb : PowerBasis F L` is the power basis `1, α, ..., α^(d-1)`
of `L = F[α]` (with `d = pb.dim`), the coordinates are those of this basis, and for `d ≥ 3` every
`x : L` equals `y / z` with `y`, `z` short and `z ≠ 0` (stated as `x * z = y`).
NOT formalized: the main question (when is every element of `L^×` a product of short elements).
-/

namespace OMA.S_mo_380963

theorem main : ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L] (pb : PowerBasis F L),
    3 ≤ pb.dim → ∀ x : L, ∃ y z : L, z ≠ 0 ∧
      (∀ i : Fin pb.dim, i.val = pb.dim - 1 → pb.basis.repr y i = 0) ∧
      (∀ i : Fin pb.dim, i.val = pb.dim - 1 → pb.basis.repr z i = 0) ∧ x * z = y := by sorry

end OMA.S_mo_380963
