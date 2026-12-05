import Mathlib

/-!
# Characterisation of Sobolev spaces using eigenvalues of laplacian

Source: https://mathoverflow.net/questions/219014

The question asks whether, on a bounded domain `Ω ⊂ ℝ^n` with smooth (or Lipschitz) boundary,
one has the equivalence
`ψ ∈ H^s(Ω) ↔ ∑_{n ≥ 0} (1 + λ_n^2)^s |⟨ψ, ψ_n⟩|^2 < +∞`
for `s ≥ 0`, where `(λ_n, ψ_n)` are the eigenvalues and eigenfunctions of the Laplacian on `Ω`
with suitable boundary conditions (Dirichlet or Neumann).

The answer is no: on a domain with nonempty boundary, the spectral characterization holds only
for subspaces incorporating the appropriate boundary conditions (domains of fractional powers
of the Dirichlet or Neumann Laplacian), not for the full Sobolev space `H^s(Ω)` — even for
`C^∞` functions on `ℝ` restricted to `Ω`.

Here we formalize the negative answer on the smooth bounded domain `Ω = (0, π) ⊂ ℝ` for both
the Dirichlet eigenbasis `ψ_D k x = √(2/π) sin((k + 1)x)` (`λ_D k = (k + 1)^2`) and the
Neumann eigenbasis `ψ_N k x = √(2/π) cos((k + 1)x)` (`λ_N k = (k + 1)^2`, alongside the
zero eigenmode `1/√π`), and for both the literal weight `(1 + λ_k^2)^s` from the question and
the standard spectral weight `(1 + λ_k)^s`:

1. The constant function `ψ ≡ 1` is `ContDiff ℝ ⊤` on `ℝ` (hence in `H^s(0, π)` for all
   `s ≥ 0`), yet its Dirichlet spectral series diverges for all `s ≥ 1 / 4` with weight
   `(1 + λ_D^2)^s` and for all `s ≥ 1 / 2` with weight `(1 + λ_D)^s`.
2. The linear function `ψ(x) = x` is `ContDiff ℝ ⊤` on `ℝ` (hence in `H^s(0, π)` for all
   `s ≥ 0`), yet its Neumann spectral series diverges for all `s ≥ 3 / 4` with weight
   `(1 + λ_N^2)^s` and for all `s ≥ 3 / 2` with weight `(1 + λ_N)^s`.
-/

namespace OMA.S_mo_219014

/-- The `k`-th `L^2`-normalized Dirichlet Laplacian eigenfunction on `(0, π)`:
`ψ_D k x = √(2 / π) * sin ((k + 1) * x)`. -/
noncomputable def ψ_D (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin ((k + 1 : ℝ) * x)

/-- The `k`-th Dirichlet Laplacian eigenvalue on `(0, π)`: `lam_D k = (k + 1)^2`. -/
noncomputable def lam_D (k : ℕ) : ℝ :=
  (k + 1 : ℝ) ^ 2

/-- The `k`-th nonconstant `L^2`-normalized Neumann Laplacian eigenfunction on `(0, π)`:
`ψ_N k x = √(2 / π) * cos ((k + 1) * x)`. -/
noncomputable def ψ_N (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.cos ((k + 1 : ℝ) * x)

/-- The `k`-th positive Neumann Laplacian eigenvalue on `(0, π)`: `lam_N k = (k + 1)^2`. -/
noncomputable def lam_N (k : ℕ) : ℝ :=
  (k + 1 : ℝ) ^ 2

theorem main :
    (∀ s : ℝ, 1 / 4 ≤ s →
      ¬ Summable (fun k : ℕ =>
        (1 + (lam_D k) ^ 2) ^ s * (∫ x in (0 : ℝ)..Real.pi, (1 : ℝ) * ψ_D k x) ^ 2)) ∧
    (∀ s : ℝ, 1 / 2 ≤ s →
      ¬ Summable (fun k : ℕ =>
        (1 + lam_D k) ^ s * (∫ x in (0 : ℝ)..Real.pi, (1 : ℝ) * ψ_D k x) ^ 2)) ∧
    (∀ s : ℝ, 3 / 4 ≤ s →
      ¬ Summable (fun k : ℕ =>
        (1 + (lam_N k) ^ 2) ^ s * (∫ x in (0 : ℝ)..Real.pi, x * ψ_N k x) ^ 2)) ∧
    (∀ s : ℝ, 3 / 2 ≤ s →
      ¬ Summable (fun k : ℕ =>
        (1 + lam_N k) ^ s * (∫ x in (0 : ℝ)..Real.pi, x * ψ_N k x) ^ 2)) := by
  sorry

end OMA.S_mo_219014
