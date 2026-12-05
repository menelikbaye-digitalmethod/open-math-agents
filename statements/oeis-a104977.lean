import Mathlib

/-!
# OEIS A104977: Defining sequence for an inverse Fredholm-Rueppel triangle

Source: https://oeis.org/A104977
Credit: Sudharsan Rajendiran

A104977 has the g.f. `x / (Sum_{k>=0} x^(2^k)) = 1 / (Sum_{k>=0} x^(2^k - 1))`, offset 0.
Michael Somos conjectured (Jan 03 2013) that this g.f. equals the S-fraction
`1 + b(1) x / (1 + b(2) x / (1 + b(3) x / ...))` with `b(n) = (-1)^A090678(n+1)`, where
A090678(n) = A088567(n) mod 2 and A088567(n) is the number of non-squashing partitions of `n`
into distinct parts (parts `p_1 < ... < p_k` with `p_1 + ... + p_i <= p_(i+1)` for all `i < k`).

Conventions: the infinite continued fraction is understood as the `X`-adic limit of its
convergents. The depth-`k` convergent is `cf 1 k`, where `cf m 0 = 1` and
`cf m (j+1) = 1 + b(m) X / cf (m+1) j` (inverse in `ℚ⟦X⟧`; each `cf m j` has constant term 1).
The conjecture is stated as: for all `n <= k`, the coefficient of `x^n` in the depth-`k`
convergent equals `a(n)`. A non-squashing partition into distinct parts is a finite set `s` of
positive integers summing to `n` such that every `x ∈ s` is at least the sum of the elements of
`s` smaller than `x`.
-/

namespace OMA.S_oeis_a104977

/-- A088567(n): the number of non-squashing partitions of `n` into distinct parts. -/
def nonSquash (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter
    (fun s => s.sum id = n ∧ ∀ x ∈ s, (s.filter (· < x)).sum id ≤ x)).card

/-- A090678(n) = A088567(n) mod 2. -/
def A090678 (n : ℕ) : ℕ := nonSquash n % 2

/-- The continued fraction coefficient `b(m) = (-1)^A090678(m+1)`. -/
def b (m : ℕ) : ℚ := (-1) ^ A090678 (m + 1)

/-- The series `Sum_{k>=0} x^(2^k - 1)`. -/
def den : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n + 1 = 2 ^ Nat.log 2 (n + 1) then 1 else 0

/-- A104977(n): the coefficient of `x^n` in `1 / Sum_{k>=0} x^(2^k - 1)`. -/
noncomputable def a (n : ℕ) : ℚ := PowerSeries.coeff n den⁻¹

/-- `cf m j`: the depth-`j` truncation of `1 + b(m) x / (1 + b(m+1) x / (1 + ...))`. -/
noncomputable def cf : ℕ → ℕ → PowerSeries ℚ
  | _, 0 => 1
  | m, j + 1 => 1 + PowerSeries.C (b m) * PowerSeries.X * (cf (m + 1) j)⁻¹

theorem main : ∀ n k : ℕ, n ≤ k → PowerSeries.coeff n (cf 1 k) = a n := by
  sorry

end OMA.S_oeis_a104977
