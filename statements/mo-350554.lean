import Mathlib

/-!
# For human proofs of two novel combinatorial identities

Source: https://mathoverflow.net/questions/350554
Credit: @JeremyDevs

Question (MathOverflow 350554, Zhi-Wei Sun, 2020). For `n = 0, 1, 2, …` define the polynomial
`S_n(x) := ∑_{k=0}^n binom(x/2, k) binom((x-1)/2, k) binom(-(x+1)/2, n-k) binom(-(x+2)/2, n-k)`.
The asker found the identities
`S_n(x) = binom(-1/2, n) ∑_{k=0}^n (-1)^k binom(x, k)^2 binom(-1-x, n-k)`  (1) and
`∑_{k=0}^n binom(n,k) (-1)^k S_k(x)
= ∑_{k=0}^n binom(x/2, k) binom(-(x+1)/2, k) binom((x-1)/2, n-k) binom(-(x+2)/2, n-k)`  (2),
both provable by the Zeilberger algorithm, and asks for human proofs.

`main` states both identities.

Conventions:
* `binom(x, k) = x (x-1) ⋯ (x-k+1) / k!` is the generalized binomial coefficient `gb x k`.
* The polynomial identities are stated as identities of values for every rational `x`
  (equivalent to the polynomial identities, as `ℚ` is infinite).
-/

namespace OMA.S_mo_350554

/-- The generalized binomial coefficient `binom(x, k) = x (x-1) ⋯ (x-k+1) / k!`. -/
def gb (x : ℚ) (k : ℕ) : ℚ := (∏ i ∈ Finset.range k, (x - (i : ℚ))) / (k.factorial : ℚ)

/-- Sun's polynomial `S_n(x)`. -/
def S (n : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    gb (x / 2) k * gb ((x - 1) / 2) k * gb (-(x + 1) / 2) (n - k) * gb (-(x + 2) / 2) (n - k)

/-- Sun's identities (1) and (2) for the polynomials `S_n(x)`. -/
theorem main : ∀ (n : ℕ) (x : ℚ),
    S n x = gb (-1 / 2) n *
      ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * gb x k ^ 2 * gb (-1 - x) (n - k) ∧
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (-1 : ℚ) ^ k * S k x =
      ∑ k ∈ Finset.range (n + 1),
        gb (x / 2) k * gb (-(x + 1) / 2) k * gb ((x - 1) / 2) (n - k) *
          gb (-(x + 2) / 2) (n - k) := by
  sorry

end OMA.S_mo_350554
