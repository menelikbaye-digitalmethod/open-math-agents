import Mathlib

/-!
# A Capelli-type identity: `det^column (E + diag(n-1, ..., 1, 0)) = 0` for `E i j = a i * b j`

Source: https://mathoverflow.net/questions/115369 (asked 17 December 2012).

The question fixes two commuting families `a : Fin n → R`, `b : Fin n → R` whose products
`E i j = a i * b j` behave like matrix units,

  `[E i j, E k l] = delta_{j k} * E i l - delta_{l i} * E k j`,

and asks whether, for `n > 1`, the column determinant of `E + diag(n-1, n-2, ..., 1, 0)` vanishes;
`det^column` means the signed sum over permutations with the factors of each product taken column
by column, first column first. If `a` and `b` commuted with each other, `E` would have rank one and
the determinant would vanish, so the diagonal correction is exactly what the non-commutativity buys.

The question asks whether this identity is a consequence of the relations alone, so it is stated
here in the equivalent universal form: for every ring `R` and every pair of families satisfying the
relations, the identity holds. (One direction is immediate; the other takes `R` to be the algebra
universally presented by the relations, through which every other solution factors.)

The question records that the case `n = 2` is checked, that the case `[a i, b j] = -delta_{i j}`
is known as part of the Capelli story, and that the general case seems to be open.
-/

namespace OMA.S_mo_115369

/-- The column determinant of an `n x n` matrix over a possibly non-commutative ring: the signed sum
over permutations `sigma` of the products `M (sigma 0) 0 * M (sigma 1) 1 * ... * M (sigma (n-1)) (n-1)`,
each product written column by column, the factor from the first column first. -/
noncomputable def coldet {n : ℕ} {R : Type*} [Ring R] (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n),
    (((σ.sign : ℤˣ) : ℤ) : R) * ((List.finRange n).map (fun j => M (σ j) j)).prod

theorem main :
    ∀ (n : ℕ), 1 < n → ∀ (R : Type) [Ring R] (a b : Fin n → R),
      (∀ i k : Fin n, a i * a k = a k * a i) →
      (∀ j l : Fin n, b j * b l = b l * b j) →
      (∀ i j k l : Fin n,
        (a i * b j) * (a k * b l) - (a k * b l) * (a i * b j)
          = (if j = k then a i * b l else 0) - (if l = i then a k * b j else 0)) →
      coldet (fun i j => a i * b j + if i = j then (((n - 1 - i.val : ℕ)) : R) else 0) = 0 := by
  sorry

end OMA.S_mo_115369
