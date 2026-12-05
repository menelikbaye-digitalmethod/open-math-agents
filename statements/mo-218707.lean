import Mathlib

/-!
# Analytic specializations of Witt symmetric functions

Source: https://mathoverflow.net/questions/218707
Credit: @parton69

The question asks when the formal Witt product is an analytic identity, in
particular for the reciprocal squares and for the power product of exp(-t).
This states the ordinary convergence behavior at every complex argument in
both cases. The reciprocal-square product has its usual Euler sine value.
Write z = (π²/6)t in that example and z = t in the exponential example.

The ghost identity comes from equating coefficients in the formal logarithms
of the products. The summation uses the quotient q = n/d and omits the
terms d = 1 and d = n, which are written explicitly. Thus the definition
determines the same coefficients as the formal product in the source.

The finite products are taken in order of increasing positive index.
Ordinary convergence includes a zero limit when a factor vanishes. The
classification distinguishes that case from convergence to the stated
analytic function and from divergence in modulus.
-/

namespace OMA.S_mo_218707

open Filter Topology

/-- Shifted quotients q = k + 2 with q dividing n and n/q at least 2. -/
def properQuotients (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun k => k + 2 ∣ n ∧ 2 ≤ n / (k + 2)

/-- The normalized Witt coordinates with positive first ghost equal to one. -/
def WittCoordinates (p u : ℕ → ℝ) : Prop :=
  u 0 = 0 ∧ u 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
    (n : ℝ) * u n = p n - 1 -
      ∑ k ∈ properQuotients n, ((n / (k + 2) : ℕ) : ℝ) * u (n / (k + 2)) ^ (k + 2)

noncomputable def squareScale : ℝ := Real.pi ^ 2 / 6

noncomputable def reciprocalSquare (j : ℕ) : ℝ :=
  (squareScale * ((j : ℝ) + 1) ^ 2)⁻¹

noncomputable def squaresGhost (n : ℕ) : ℝ := ∑' j : ℕ, reciprocalSquare j ^ n

def expGhost (n : ℕ) : ℝ := if n = 1 then 1 else 0

/-- The Euler sine product at the normalized argument z. -/
noncomputable def sineValue (z : ℂ) : ℂ :=
  ∏' j : ℕ, (1 - (reciprocalSquare j : ℂ) * z)

noncomputable def wittFactor (u : ℕ → ℝ) (z : ℂ) (i : ℕ) : ℂ :=
  1 - (u (i + 1) : ℂ) * z ^ (i + 1)

noncomputable def wittPartial (u : ℕ → ℝ) (z : ℂ) (N : ℕ) : ℂ :=
  ∏ i ∈ Finset.range N, wittFactor u z i

/-- Pointwise evaluation, exact zero-limit cases, and divergence beyond the disk. -/
def OrdinaryConvergence (u : ℕ → ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ n : ℕ, 2 ≤ n → u n < 0) ∧
  ∀ z : ℂ,
    (Tendsto (wittPartial u z) atTop (𝓝 (f z)) ↔ ‖z‖ ≤ 1 ∧ z ≠ 1) ∧
    (Tendsto (wittPartial u z) atTop (𝓝 0) ↔ ∃ i : ℕ, wittFactor u z i = 0) ∧
    (1 < ‖z‖ → (∀ i : ℕ, wittFactor u z i ≠ 0) →
      Tendsto (fun N => ‖wittPartial u z N‖) atTop atTop)

theorem main :
    (∃! u : ℕ → ℝ, WittCoordinates squaresGhost u) ∧
    (∀ u, WittCoordinates squaresGhost u → OrdinaryConvergence u sineValue) ∧
    (∃! u : ℕ → ℝ, WittCoordinates expGhost u) ∧
    (∀ u, WittCoordinates expGhost u → OrdinaryConvergence u (fun z => Complex.exp (-z))) := by
  sorry

end OMA.S_mo_218707
