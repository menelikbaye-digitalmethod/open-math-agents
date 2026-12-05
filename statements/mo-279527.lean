import Mathlib

/-!
# Dividing coins into four piles, each "almost" as light as any other

Source: https://mathoverflow.net/questions/279527
Credit: @yhay81

There are `n ≥ 4` coins with nonnegative weights. The question asks for the worst-case number
of weighing queries needed to divide the coins into four sets such that between any two sets
`A, B` there is a coin in `B` whose removal makes `A` weigh at least as much as `B`. Before
asking it, the question states that such a division always exists, by the simple algorithm
that places each coin in the pile of minimum weight so far.

That existence claim is stated here: for every `n ≥ 4` and all nonnegative weights
`w : Fin n → ℝ`, there is an assignment `f : Fin n → Fin 4` of coins to piles such that for
all piles `A` and `B` some coin `c` of `B` satisfies `weight(B) - w c ≤ weight(A)`.

Not stated here: the query complexity, which is what the question asks for and is not settled
in the comments.
-/

namespace OMA.S_mo_279527

/-- The weight of pile `b` under the assignment `f`. -/
def pileWeight {n : ℕ} (w : Fin n → ℝ) (f : Fin n → Fin 4) (b : Fin 4) : ℝ :=
  ∑ x : Fin n, if f x = b then w x else 0

/-- Four piles, each of which drops to at most the weight of any other pile after removing one
of its own coins, always exist. -/
theorem main :
    ∀ (n : ℕ), 4 ≤ n → ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
      ∃ f : Fin n → Fin 4, ∀ a b : Fin 4,
        ∃ c : Fin n, f c = b ∧ pileWeight w f b - w c ≤ pileWeight w f a := by
  sorry

end OMA.S_mo_279527
