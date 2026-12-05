import Mathlib

/-!
# Transversality of Slodowy-type slice

Source: https://mathoverflow.net/questions/418461 (MathManiac, 18 March 2022).
Credit: @yhay81

The question takes a nilpotent `x` and an element `y` of `gl_n` such that `[x, y] + I` has
rank `1`, and asks about the intersection of `y + Z(x)` with the nilpotent cone. A comment
claims that this rank condition forces `x` to be regular nilpotent: `[x, y] + I` has rank
greater than `1` unless `x` is a single Jordan block. A later comment answers it with an
explicit pair of `4 × 4` matrices.

That claim is stated here over `ℂ`: for every `n` and all `x y : Matrix (Fin n) (Fin n) ℂ`
with `x` nilpotent and `x y - y x + 1` of rank `1`, the matrix `x` is a single Jordan block,
which for a nilpotent `n × n` matrix means `x ^ (n - 1) ≠ 0`. The expected answer is a
disproof.

Not stated here: the question itself, about the dimension of the intersection of the affine
slice with the nilpotent cone.
-/

namespace OMA.S_mo_418461

theorem main :
    ∀ (n : ℕ) (x y : Matrix (Fin n) (Fin n) ℂ),
      IsNilpotent x → (x * y - y * x + 1).rank = 1 → x ^ (n - 1) ≠ 0 := by
  sorry

end OMA.S_mo_418461
