import Mathlib

/-!
# OEIS A355585: rational parts of resistances in the infinite triangular lattice

Source: https://oeis.org/A355585
Credit: Sudharsan Rajendiran

In an infinite triangular lattice of one-ohm resistors, the resistance between two nodes separated
by `(j, k)` (oblique coordinates, 120 degrees between the axes) is
`R(j,k) = (1/π) ∫_{0}^{π/2} (1 - exp(-|j-k| x) cos((j+k) y)) / (sinh(x) cos(y)) dy` with
`x = arccosh(2/cos(y) - cos(y))`, and has the form `R = s/t + (2√3/π) u/v` with rationals
`s/t` and `u/v`. A355585 lists the numerators `s`, A355586 the denominators `t`. Hugo Pfoertner
(2022) conjectured that `T(n,0)/A355586(n,0) = T(n-1,0)/A355586(n-1,0) + A084768(n-1)/3` for
`n ≥ 1`, where A084768(m) = `P_m(7)` (Legendre polynomial); here `T(0,0)/A355586(0,0) = 0`.

We state: there are rational sequences `s, u` with `R(n,0) = s(n) + (2√3/π) u(n)` for all `n`,
`s(0) = 0`, and `s(n) = s(n-1) + A084768(n-1)/3` for all `n ≥ 1`.

Conventions: the existential form is used because uniqueness of the representation would need the
irrationality of `√3/π`, which is not known; whenever the representation is unique this is exactly
the conjecture. A084768 is given by its listed formula
`a(m) = (-1)^m ∑_{k=0}^{m} (-4)^k C(2k,k) C(m+k,m-k)`. The integral is the interval integral over
`[0, π/2]` (the endpoint values of the integrand do not matter).
-/

namespace OMA.S_oeis_a355585

/-- A084768(m) = `P_m(7)`, via `(-1)^m ∑_{k=0}^{m} (-4)^k C(2k,k) C(m+k,m-k)`. -/
def legendre7 (m : ℕ) : ℤ :=
  (-1) ^ m * ∑ k ∈ Finset.range (m + 1),
    (-4) ^ k * (Nat.choose (2 * k) k : ℤ) * (Nat.choose (m + k) (m - k) : ℤ)

/-- The auxiliary variable `x(y) = arccosh(2/cos(y) - cos(y))`. -/
noncomputable def xv (y : ℝ) : ℝ := Real.arcosh (2 / Real.cos y - Real.cos y)

/-- The resistance between two nodes at distance `(j, k)` in the infinite triangular lattice of
one-ohm resistors. -/
noncomputable def R (j k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ y in (0 : ℝ)..(Real.pi / 2),
    (1 - Real.exp (-|(j : ℝ) - k| * xv y) * Real.cos (((j : ℝ) + k) * y)) /
      (Real.sinh (xv y) * Real.cos y)

/-- Conjecture: the rational parts `s(n)` of `R(n,0)` satisfy
`s(n) = s(n-1) + A084768(n-1)/3`. -/
theorem main :
    ∃ s u : ℕ → ℚ,
      (∀ n : ℕ, R n 0 = (s n : ℝ) + 2 * Real.sqrt 3 / Real.pi * (u n : ℝ)) ∧
      s 0 = 0 ∧
      ∀ n : ℕ, 1 ≤ n → s n = s (n - 1) + (legendre7 (n - 1) : ℚ) / 3 := by
  sorry

end OMA.S_oeis_a355585
