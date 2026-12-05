import Mathlib

/-!
# MO 107545: Cliques in the Paley graph and a problem of Sarkozy

Source: https://mathoverflow.net/questions/107545
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The question (V. Lev): for a prime `p ≡ 1 (mod 4)`, writing `Q` for the set of all squares in
`𝔽_p`, does there exist a set `A ⊆ 𝔽_p` such that `A - A = Q`? The post observes that such sets
exist for `p = 5` and `p = 13`, and that it would be very plausible to conjecture that these values
of `p` are exceptional (verified computationally for `p < 1000` by P. Mueller). We state this
conjectured answer: for primes `p ≡ 1 (mod 4)`, such an `A` exists if and only if `p = 5` or
`p = 13`.

Conventions:
* `Q = {x^2 : x ∈ 𝔽_p}` includes `0` (as in the post, the set of all squares), and
  `A - A = {a - b : a, b ∈ A}` is the pointwise difference set; `A` is a `Set (ZMod p)` (every
  subset of `𝔽_p` is finite).
* Sanity check: `A = {0, 1}` works for `p = 5` and `A = {0, 1, 4}` for `p = 13`; an exhaustive
  search finds no such `A` for the other primes `p ≡ 1 (mod 4)` below `140`.
-/

namespace OMA.S_mo_107545

open scoped Pointwise

/-- The set of all squares in `ZMod p`. -/
def squares (p : ℕ) : Set (ZMod p) :=
  Set.range fun x : ZMod p => x ^ 2

/-- For a prime `p ≡ 1 (mod 4)`, the squares of `𝔽_p` form a difference set `A - A` exactly
when `p = 5` or `p = 13`. -/
theorem main : ∀ p : ℕ, p.Prime → p % 4 = 1 →
    ((∃ A : Set (ZMod p), A - A = squares p) ↔ (p = 5 ∨ p = 13)) := by
  sorry

end OMA.S_mo_107545
