import Mathlib

/-!
# Explicit tails for Bessel-weighted Kloosterman sums

Source: https://mathoverflow.net/questions/377397
Credit: @romechenko

An unconditional bound uses the classical Weil estimate and the
summatory divisor bound. A second estimate transfers any power bound
on the signed Kloosterman partial sums to a faster-decaying tail by
partial summation. The constants are explicit for both estimates.
-/

namespace OMA.S_mo_377397

noncomputable def exponential (c : ℕ) (x : ZMod c) : ℂ :=
  Complex.exp (((2 * Real.pi * (x.val : ℝ) / (c : ℝ)) : ℂ) * Complex.I)

noncomputable def kloosterman (a b : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  ∑ u : (ZMod c)ˣ,
    exponential c ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * (u⁻¹ : (ZMod c)ˣ))

noncomputable def normalizedSum (a b : ℤ) (c : ℕ) : ℂ :=
  if h : c = 0 then 0 else
    letI : NeZero c := ⟨h⟩
    kloosterman a b c / (c : ℂ)

noncomputable def besselI₁ (x : ℝ) : ℝ :=
  ∑' k : ℕ, (x / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

noncomputable def term (a b : ℤ) (K : ℝ) (c : ℕ) : ℂ :=
  normalizedSum a b c * (besselI₁ (K / (c : ℝ)) : ℂ)

noncomputable def partialSum (a b : ℤ) (x : ℕ) : ℂ :=
  ∑ c ∈ Finset.Icc 1 x, normalizedSum a b c

theorem main :
    ∀ (a b : ℤ) (N : ℕ), 1 ≤ N →
      let K := 4 * Real.pi * Real.sqrt (Int.natAbs (a * b) : ℝ)
      let g := Nat.gcd a.natAbs b.natAbs
      Summable (fun k : ℕ => term a b K (N + k)) ∧
      ‖∑' k : ℕ, term a b K (N + k)‖ ≤
        K / 2 * Real.exp (K / N) * Real.sqrt g *
          (3 * Real.log N + 9) / Real.sqrt N ∧
      ∀ M θ : ℝ, 0 ≤ M → 0 ≤ θ → θ < 1 →
        (∀ x : ℕ, 1 ≤ x → ‖partialSum a b x‖ ≤ M * (x : ℝ) ^ θ) →
        ‖∑' k : ℕ, term a b K (N + k)‖ ≤
          M * K * Real.exp (K / N) * (N : ℝ) ^ (θ - 1) * (1 / 2 + 1 / (1 - θ)) := by
  sorry

end OMA.S_mo_377397
