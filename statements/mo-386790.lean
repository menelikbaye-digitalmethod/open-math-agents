import Mathlib

namespace OMA.S_mo_386790

/-- The upper incomplete gamma function `Γ(s, x) = ∫_x^∞ t^(s-1) e^(-t) dt`. -/
noncomputable def upperGamma (s x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, t ^ (s - 1) * Real.exp (-t)

/-- The incomplete beta function `B(x; a, b) = ∫_0^x w^(a-1) (1-w)^(b-1) dw`. -/
noncomputable def incBeta (x a b : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..x, w ^ (a - 1) * (1 - w) ^ (b - 1)

/-- The integral of the question:
`I(k, n) = ∫_0^∞ Γ(3/n, k r^n) r exp(-k r^n) dr`. -/
noncomputable def I (k n : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), upperGamma (3 / n) (k * r ^ n) * r * Real.exp (-(k * r ^ n))

/-- The main claim (closed form of the integral): for `k > 0` and `n > 0`,
`I(k, n) = Γ(5/n) · B(1/2; 2/n, 3/n) / (n k^(2/n))`,
where `B(1/2; a, b)` is the incomplete beta function at `1/2`. -/
theorem main :
    ∀ (k n : ℝ) (hk : 0 < k) (hn : 0 < n),
     
    I k n = Real.Gamma (5 / n) * incBeta (1 / 2) (2 / n) (3 / n) / (n * k ^ (2 / n)) := by
  sorry

end OMA.S_mo_386790
