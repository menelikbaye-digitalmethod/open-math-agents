import Mathlib

/-!
# Trigonometric identities

Source: https://mathoverflow.net/questions/28124
Credit: @zarnab222-dev

The source defines, for angles θ₁, θ₂, ..., with e_n = Σ_{|A| = n} ∏_{i ∈ A} sin θᵢ ∏_{i ∉ A} cos θᵢ,
f₀ = Σ_{even n ≥ 0} (-1)^{n/2} e_n, f₁ = Σ_{odd n ≥ 1} (-1)^{(n-1)/2} e_n,
f₂ = Σ_{even n ≥ 2} (-1)^{(n-2)/2} n e_n, f₃ = Σ_{odd n ≥ 3} (-1)^{(n-3)/2} (n-1) e_n, and states the four identities
f₀ = cos(θ₁ + θ₂ + ...), f₁ = sin(θ₁ + θ₂ + ...), and, if Σ θᵢ = π, f₂ = Σ sin² θᵢ and f₃ = (1/2) Σ sin(2θᵢ).
This states the four identities for finitely many angles θ : Fin m → ℝ (equivalently, for sequences with only
finitely many nonzero terms, since the source notes 0 is an identity element), with the sums over n running
over 0, ..., m and the subsets A ranging over subsets of Fin m.
-/

namespace OMA.S_mo_28124

open Finset Real

/-- e_n: the sum over subsets A of size n of ∏_{i ∈ A} sin θᵢ ∏_{i ∉ A} cos θᵢ. -/
noncomputable def e {m : ℕ} (θ : Fin m → ℝ) (n : ℕ) : ℝ :=
  ∑ A ∈ (univ : Finset (Fin m)).powersetCard n,
    (∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ univ \ A, Real.cos (θ i)

noncomputable def f0 {m : ℕ} (θ : Fin m → ℝ) : ℝ :=
  ∑ n ∈ range (m + 1), if Even n then (-1 : ℝ) ^ (n / 2) * e θ n else 0

noncomputable def f1 {m : ℕ} (θ : Fin m → ℝ) : ℝ :=
  ∑ n ∈ range (m + 1), if Odd n then (-1 : ℝ) ^ ((n - 1) / 2) * e θ n else 0

noncomputable def f2 {m : ℕ} (θ : Fin m → ℝ) : ℝ :=
  ∑ n ∈ range (m + 1), if Even n ∧ 2 ≤ n then (-1 : ℝ) ^ ((n - 2) / 2) * (n : ℝ) * e θ n else 0

noncomputable def f3 {m : ℕ} (θ : Fin m → ℝ) : ℝ :=
  ∑ n ∈ range (m + 1),
    if Odd n ∧ 3 ≤ n then (-1 : ℝ) ^ ((n - 3) / 2) * ((n : ℝ) - 1) * e θ n else 0

theorem main : ∀ (m : ℕ) (θ : Fin m → ℝ),
    f0 θ = Real.cos (∑ i, θ i) ∧ f1 θ = Real.sin (∑ i, θ i) ∧
    ((∑ i, θ i) = π →
      f2 θ = ∑ i, Real.sin (θ i) ^ 2 ∧ f3 θ = (1 / 2) * ∑ i, Real.sin (2 * θ i)) := by
  sorry

end OMA.S_mo_28124
