import Mathlib

/-!
# How to construct an explicit isomorphism of the split Quaternion Algebra $(a,b)_F$ over the field $F$ to $\mathrm{Mat}_2(F)$

Source: https://mathoverflow.net/questions/471778
Credit: @pankajarm

What is stated: an explicit isomorphism of the split quaternion algebra `(a,b)_F` with the
2 x 2 matrices, given a witness of splitting. Let `F` be a field with `2 ≠ 0`, let `a, b` be
nonzero, and let `p, r` in `F` satisfy `p^2 - a r^2 = b` (that is, `b` is a norm from
`F(sqrt a)`; this is the classical criterion for `(a,b)_F` to be split). Then there is an
`F`-algebra isomorphism `e` from `(a,b)_F` onto `Mat_2(F)` given on the generators by
`e(i) = [[0, a], [1, 0]]` and `e(j) = [[p, -a r], [r, -p]]` (rows listed). Since `i` and `j`
generate the algebra, these two values determine `e`.
Reading choices: `(a,b)_F` is Mathlib's `QuaternionAlgebra F a 0 b`, the algebra with basis
`1, i, j, k`, `i^2 = a`, `j^2 = b`, `ij = k = -ji`; its elements are written as coefficient
tuples, so `⟨0, 1, 0, 0⟩` is `i` and `⟨0, 0, 1, 0⟩` is `j`. The characteristic is taken
different from 2, as is standard for the symbol `(a,b)_F`. The splitting witness is taken in the
form `p^2 - a r^2 = b`; in characteristic not 2 such `p, r` exist exactly when the algebra is
split, and they are obtained by explicit rational formulas from any nonzero element of reduced
norm zero.
Asks left out: the algorithmic part, namely how to find a splitting witness `p, r` over a given
field (e.g. over number fields, where this is the problem of finding a rational point on a
conic), is not covered.
How it is settled: proved in the proof file: the two matrices satisfy the quaternion relations,
so they define an algebra map, which is injective by a direct computation and hence bijective
by comparing dimensions.
-/

namespace OMA.S_mo_471778

theorem main : ∀ (F : Type*) [Field F] (a b p r : F),
    (2 : F) ≠ 0 → a ≠ 0 → b ≠ 0 → p ^ 2 - a * r ^ 2 = b →
    ∃ e : QuaternionAlgebra F a 0 b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F,
      e ⟨0, 1, 0, 0⟩ = !![0, a; 1, 0] ∧ e ⟨0, 0, 1, 0⟩ = !![p, -(a * r); r, -p] := by sorry

end OMA.S_mo_471778
