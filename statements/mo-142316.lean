import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Ring.Parity

/-!
# Degree of a cone over the set of rank `r` `n × n` matrices

Source: https://mathoverflow.net/questions/142316
Credit: @yhay81

The question expresses the degree of a cone over a determinantal variety as
`dim[k^k] · (n - ½(k² - 1))`, where `[k^k]` is the irreducible representation of the symmetric
group `𝔖_{k²}` for the square Young diagram with `k` rows of length `k`. Asked whether this is
an integer when `k` is even, the asker replies in a comment: "it is now ok as written:
`dim[k^k]` will be a multiple of `2`".

Stated here: that parity claim, for every `k ≥ 2` (for `k = 1` the dimension is `1`). The
dimension of the irreducible representation of `𝔖_N` for a Young diagram is the number of
standard Young tableaux of that shape. A standard Young tableau of the square shape `k × k` is
a bijection `T` from the cells `Fin k × Fin k` to `{0, ..., k² - 1}` that increases along every
row and down every column, that is, `T` is monotone for the componentwise order on
`Fin k × Fin k`. The claim is that the number of these is even.

Not stated here: the degree formula itself and the geometric or representation-theoretic
explanation that the question asks for.
-/

namespace OMA.S_mo_142316

/-- For `k ≥ 2` the number of standard Young tableaux of square shape `k × k` is even. -/
theorem main :
    ∀ k : ℕ, 2 ≤ k →
      Even (Nat.card {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T}) := by
  sorry

end OMA.S_mo_142316
