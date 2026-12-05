import Mathlib

/-!
# For each `n` is it possible to have `crit(x^[n] * y) > crit(x^[n-1] * y) > ... > crit(x * y)`?

Source: https://mathoverflow.net/questions/324454
Credit: @yhay81

The question considers algebras `(X, *, 1)` satisfying the identities `x * (y * z) =
(x * y) * (x * z)`, `1 * x = x` and `x * 1 = 1`. The Fibonacci terms are `t₁(x,y) = y`,
`t₂(x,y) = x` and `tₙ₊₂(x,y) = tₙ₊₁(x,y) * tₙ(x,y)`, and the algebra is permutative if for all
`x, y` some `tₙ(x,y)` equals `1`. It defines `x^[1] = x`, `x^[n+1] = x * x^[n]`, states that it is
easy to show `x^[n+1] = x^[n] * x^[n]` for all `n ≥ 1`, and asks whether for each `n` some
permutative algebra has elements `x, y` with `crit(x^[n] * y) > ... > crit(x * y)`.

Stated here: two facts stated in the source, as a conjunction.

1. The identity `x^[n+1] = x^[n] * x^[n]` for all `n ≥ 1`, in every algebra satisfying the three
   identities.
2. A comment on the question states that a permutative algebra `(X, *, 1)` is not associative
   whenever `|X| > 1`.

The sequences `x^[n]` and `tₙ(x,y)` are given as functions `p, t : ℕ → X` satisfying their
defining recursions, shifted to start at index `0`: `p n = x^[n+1]` and `t n = tₙ₊₁(x,y)`.

Not stated here: the main question about chains of critical points, and the other remarks in the
comments (about the size of such algebras and about cryptography).
-/

namespace OMA.S_mo_324454

/-- In an algebra `(X, *, 1)` with `x * (y * z) = (x * y) * (x * z)`, `1 * x = x` and `x * 1 = 1`:
(1) `x^[n+1] = x^[n] * x^[n]` for all `n ≥ 1`; (2) if the algebra is permutative and has two
distinct elements, then `*` is not associative. -/
theorem main :
    ∀ (X : Type) (op : X → X → X) (one : X),
      (∀ x y z, op x (op y z) = op (op x y) (op x z)) →
      (∀ x, op one x = x) → (∀ x, op x one = one) →
      (∀ (x : X) (p : ℕ → X), p 0 = x → (∀ n, p (n + 1) = op x (p n)) →
          ∀ n, p (n + 1) = op (p n) (p n)) ∧
      ((∀ (x y : X) (t : ℕ → X), t 0 = y → t 1 = x →
          (∀ n, t (n + 2) = op (t (n + 1)) (t n)) → ∃ n, t n = one) →
        (∃ a b : X, a ≠ b) → ¬ ∀ x y z, op (op x y) z = op x (op y z)) := by
  sorry

end OMA.S_mo_324454
