import Mathlib

/-!
# Clemens' congruence for the Legendre family and the truncated hypergeometric series

The question recalls (Clemens, attributing the discovery to Manin) that for the Legendre family
`E_lam : y^2 = x (x - 1) (x - lam)` over `F_p` the number `a_p(lam) = p + 1 - #E_lam(F_p)` satisfies
`a_p(lam) ≡ (-1)^((p-1)/2) * F(lam) (mod p)`, where
`F(lam) = sum_{m=0}^{(p-1)/2} ((1/2)_m / (1)_m)^2 lam^m`,
and asks whether there is a similar interpretation modulo prime powers.

Formalized here: only the quoted congruence modulo `p`, for the primes `p = 3, 5, 7, 11, 13` and every
`lam` in `F_p` (not the general statement for all odd primes, and not the question about prime powers).
`#E_lam(F_p)` is the number of affine solutions plus the point at infinity; `(1/2)_m` is the rising
factorial `prod_{i<m} (1/2 + i)` computed in `F_p`, and `(1)_m = m!`.

Source: https://mathoverflow.net/questions/248097

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_248097

/-- Number of affine points `(x, y)` of `y^2 = x (x - 1) (x - lam)` over `F_p`. -/
def affineCount (p : ℕ) [NeZero p] (lam : ZMod p) : ℕ :=
  (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - lam))).card

/-- `a_p(lam) = p + 1 - #E_lam(F_p)`, where `#E_lam(F_p)` is the affine count plus the point at infinity. -/
def traceA (p : ℕ) [NeZero p] (lam : ZMod p) : ℤ :=
  (p : ℤ) + 1 - ((affineCount p lam : ℤ) + 1)

/-- The truncated hypergeometric series `sum_{m=0}^{(p-1)/2} ((1/2)_m / (1)_m)^2 lam^m` in `F_p`. -/
def truncF (p : ℕ) [NeZero p] (lam : ZMod p) : ZMod p :=
  ∑ m ∈ Finset.range ((p - 1) / 2 + 1),
    ((∏ i ∈ Finset.range m, ((2 : ZMod p)⁻¹ + (i : ZMod p))) * (Nat.factorial m : ZMod p)⁻¹) ^ 2 * lam ^ m

theorem main :
    (∀ lam : ZMod 3, ((traceA 3 lam : ℤ) : ZMod 3) = (-1) ^ ((3 - 1) / 2) * truncF 3 lam) ∧
    (∀ lam : ZMod 5, ((traceA 5 lam : ℤ) : ZMod 5) = (-1) ^ ((5 - 1) / 2) * truncF 5 lam) ∧
    (∀ lam : ZMod 7, ((traceA 7 lam : ℤ) : ZMod 7) = (-1) ^ ((7 - 1) / 2) * truncF 7 lam) ∧
    (∀ lam : ZMod 11, ((traceA 11 lam : ℤ) : ZMod 11) = (-1) ^ ((11 - 1) / 2) * truncF 11 lam) ∧
    (∀ lam : ZMod 13, ((traceA 13 lam : ℤ) : ZMod 13) = (-1) ^ ((13 - 1) / 2) * truncF 13 lam) := by
  sorry

end OMA.S_mo_248097
