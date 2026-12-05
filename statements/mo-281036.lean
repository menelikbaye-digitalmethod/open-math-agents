import Mathlib

/-!
# What is known about the following series?

Source: https://mathoverflow.net/questions/281036
Credit: @bry789123-star

The post defines, for `k ∈ ℤ²`, `|k| = √(k₁² + k₂²)` and `g(k) = gcd(k₁, k₂)`, and the series
`D(s) = ∑_{k ∈ ℤ², k ≠ 0} (|k| / g(k)) e^{-s|k|}`, and states that this sum converges for
`Re(s) > 0`. That convergence claim is stated here (as unconditional summability in `ℂ`, which
for `ℂ` is the same as absolute convergence). The post's actual questions (analytic continuation,
functional equation, poles and zeros of `D`) are not what is stated.
-/

namespace OMA.S_mo_281036

/-- The Euclidean norm `|k| = √(k₁² + k₂²)` of `k ∈ ℤ²`. -/
noncomputable def absK (k : ℤ × ℤ) : ℝ := Real.sqrt ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)

/-- `g(k) = gcd(k₁, k₂)`. -/
def g (k : ℤ × ℤ) : ℕ := Int.gcd k.1 k.2

/-- The general term `(|k| / g(k)) e^{-s|k|}` of the series `D(s)`. -/
noncomputable def term (s : ℂ) (k : ℤ × ℤ) : ℂ :=
  ((absK k / (g k : ℝ) : ℝ) : ℂ) * Complex.exp (-s * (absK k : ℂ))

theorem main : ∀ s : ℂ, 0 < s.re →
    Summable (fun k : {k : ℤ × ℤ // k ≠ 0} => term s k.1) := by
  sorry

end OMA.S_mo_281036
