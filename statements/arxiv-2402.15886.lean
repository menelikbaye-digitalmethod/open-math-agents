import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Int.Interval

namespace OMA.S_arxiv_2402_15886

/-- Gaussian coefficients from the q-Pascal recurrence. -/
noncomputable def gaussian : ℕ → ℕ → Polynomial ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, r + 1 => gaussian n (r + 1) + Polynomial.X ^ (n - r) * gaussian n r

noncomputable def gaussianAt (n : ℕ) (r : ℤ) : Polynomial ℤ :=
  if r < 0 then 0 else gaussian n r.toNat

/-- The two-term alternating sum in equation (1.1). The last four
parameters are αK, βK, αi, and βi, respectively. -/
noncomputable def borweinSum (K i N M alphaK betaK alphaI betaI : ℕ) : Polynomial ℤ :=
  let B : ℤ := (N : ℤ) + (M : ℤ) + 1
  let totalK : ℤ := (alphaK : ℤ) + (betaK : ℤ)
  let totalI : ℤ := (alphaI : ℤ) + (betaI : ℤ)
  ∑ j ∈ Finset.Icc (-B) B,
    let exponent₁ := j * (totalK * j + (betaK : ℤ) - totalI)
    let exponent₂ := totalK * j ^ 2 + ((betaK : ℤ) + totalI) * j + (betaI : ℤ)
    let lower := (M : ℤ) - (K : ℤ) * j
    Polynomial.X ^ exponent₁.toNat * gaussianAt (M + N) lower -
      Polynomial.X ^ exponent₂.toNat * gaussianAt (M + N) (lower - (i : ℤ))

/-- The extension of Bressoud's generalized Borwein conjecture in
Conjecture 2.1. Multiplying the parameter inequalities by K uses only integers. -/
theorem main :
    ∀ K i N M alphaK betaK alphaI betaI : ℕ, 0 < i → i < K →
      alphaI * K = alphaK * i → betaI * K = betaK * i →
      K ≤ alphaK + betaK → alphaK + betaK ≤ K * (K - 1) →
      (K = 4 → i = 2 → K < alphaK + betaK ∧ alphaK + betaK < K * (K - 1)) →
      let gap := (K : ℤ) * ((N : ℤ) - (M : ℤ) + (i : ℤ))
      (betaK : ℤ) ≤ gap → gap + (alphaK : ℤ) ≤ (K : ℤ) ^ 2 →
      ∀ d : ℕ, 0 ≤ (borweinSum K i N M alphaK betaK alphaI betaI).coeff d := by
  sorry

end OMA.S_arxiv_2402_15886
