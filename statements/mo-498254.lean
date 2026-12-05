import Mathlib

/-!
# Poles of exponential series with frequencies n^(1/d)

Source: https://mathoverflow.net/questions/498254
Credit: @sjortiz

This states the meromorphic simple-pole case requested in the post. The
series runs over positive integers and agrees with its continuation on the
upper half-plane. The conclusion concerns rays containing a pole.
-/

namespace OMA.S_mo_498254

/-- The term indexed by the positive integer n + 1. -/
noncomputable def term (d : ℕ) (a : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  let frequency := Real.rpow ((n : ℝ) + 1) (1 / (d : ℝ))
  a (n + 1) * Complex.exp (Complex.I * (frequency : ℂ) * z)

theorem main :
    ∀ (d : ℕ) (a : ℕ → ℂ) (f : ℂ → ℂ),
      0 < d →
      (∀ z : ℂ, 0 < z.im → HasSum (term d a z) (f z)) →
      Meromorphic f →
      (∀ z : ℂ, meromorphicOrderAt f z < 0 →
        meromorphicOrderAt f z = ((-1 : ℤ) : WithTop ℤ)) →
      (∃ rays : Finset ℂ, ∀ z : ℂ, meromorphicOrderAt f z < 0 →
        ∃ ω ∈ rays, ω ≠ 0 ∧ ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) * ω) →
      ∀ z : ℂ, meromorphicOrderAt f z < 0 → (z ^ d).im = 0 := by
  sorry

end OMA.S_mo_498254
