import Mathlib

/-!
# A conjectured Cauchy-type determinant identity

Source: https://mathoverflow.net/questions/325886
Credit: Sudharsan Rajendiran

For `M ≥ 1` and `0 < q < 1` let `X_M(q)` be the `M × M` real matrix with entries (indices
`m, n = 1, …, M`)

  `(2/π) · Γ(m - 1/2) Γ(n + 1/2) / (Γ(m) Γ(n)) · (m - 3/4) / ((m - 3/4)^2 - (n - 1/4)^2) · q^(m+n-1)`.

The asker conjectures (the identity appears in chapter 5.1 of the cited reference, with
`q = exp(-π ρ)`, `ρ > 0`) that as `M → ∞`

  `det(I + X_M(q)ᵀ X_M(q)) → (q^2; q^2)_∞^(-1/4) = ∏_{k ≥ 1} (1 - q^(2k))^(-1/4)`.

This is identity (1) of the question. Conventions: the infinite determinant is read as the limit of
the determinants of the `M × M` truncations (the question introduces `X_M` and takes `M → ∞`);
the denominator never vanishes for integers `m, n ≥ 1`; the infinite product is the `tprod` of
`1 - q^(2(k+1))` over `k : ℕ`, raised to the real power `-1/4`. Only identity (1) is stated,
not the further identities (2) the asker found numerically.
-/

namespace OMA.S_mo_325886

/-- The truncated Cauchy-like matrix `X_M(q)`, with row index `m = i + 1` and column index
`n = j + 1`. -/
noncomputable def X (M : ℕ) (q : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun i j =>
    let m : ℝ := (i : ℕ) + 1
    let n : ℝ := (j : ℕ) + 1
    2 / Real.pi * (Real.Gamma (m - 1 / 2) * Real.Gamma (n + 1 / 2) /
        (Real.Gamma m * Real.Gamma n)) *
      ((m - 3 / 4) / ((m - 3 / 4) ^ 2 - (n - 1 / 4) ^ 2)) *
      q ^ ((i : ℕ) + (j : ℕ) + 1)

theorem main :
    ∀ q : ℝ, 0 < q → q < 1 →
      Filter.Tendsto (fun M : ℕ => (1 + (X M q).transpose * X M q).det) Filter.atTop
        (nhds ((∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) ^ (-(1 / 4 : ℝ)))) := by
  sorry

end OMA.S_mo_325886
