import Mathlib

/-!
# Maximum of a normalised terminating hypergeometric polynomial on the unit circle

Source: https://mathoverflow.net/questions/304042
Credit: Sudharsan Rajendiran

For a positive integer `n` and `0 < a < 1/2` consider the polynomial
`₂F₁(-n, -n-a; 1-a; z)`. The asker reports from computations that
`|₂F₁(-n, -n-a; 1-a; z)| · |1 + √z|^(-2n)` attains its maximum on the unit circle at `z = 1`
when `n` is odd and at `z = -1` when `n` is even, and asks for a proof (the question has no answer).
We state this observed claim.

Conventions: `√z` is the principal square root `z ^ (1/2 : ℂ)` (as in the question);
`poch x k = x (x+1) ⋯ (x+k-1)` is the rising factorial, and the hypergeometric series is summed for
`k ≤ n` (all later terms vanish because `poch (-n) k = 0` for `k > n`). The factor `|1 + √z|` does not
vanish on the unit circle, so the quotient is well defined there.
-/

namespace OMA.S_mo_304042

/-- Rising factorial `x (x+1) ⋯ (x+k-1)`. -/
def poch (x : ℂ) (k : ℕ) : ℂ := ∏ i ∈ Finset.range k, (x + i)

/-- The terminating Gauss hypergeometric function `₂F₁(-n, -n-a; 1-a; z)`. -/
noncomputable def F (n : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    poch (-(n : ℂ)) k * poch (-(n : ℂ) - a) k / (poch (1 - a) k * (Nat.factorial k : ℂ)) * z ^ k

/-- The normalised modulus `|₂F₁(-n, -n-a; 1-a; z)| / |1 + √z| ^ (2n)`. -/
noncomputable def ratio (n : ℕ) (a : ℝ) (z : ℂ) : ℝ :=
  ‖F n a z‖ / ‖1 + z ^ (1 / 2 : ℂ)‖ ^ (2 * n)

theorem main :
    ∀ (n : ℕ) (a : ℝ), 1 ≤ n → 0 < a → a < 1 / 2 →
      ∀ z : ℂ, ‖z‖ = 1 → ratio n a z ≤ ratio n a (if n % 2 = 1 then 1 else -1) := by
  sorry

end OMA.S_mo_304042
