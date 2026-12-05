import Mathlib

/-!
# Concentration of minimum Hamming distance between iid uniform points on the hypercube

Source: https://mathoverflow.net/questions/443344

Let `n ≥ 1` and sample `N ≥ 2` points `x_1, ..., x_N` independently and uniformly from `{0, 1}^n`
(modeled as `Fin N → (Fin n → Bool)`). Let `δ_{N,n} = min_{i ≠ j} d_H(x_i, x_j)` be the minimum
pairwise Hamming distance (`hammingDist`), and for `γ ∈ (0, 1)` let `p_{N,n,γ} = P(δ_{N,n} ≥ γ n)`.

We formalize non-asymptotic lower and upper tail bounds for `p_{N,n,γ}` (via union bound with
Hoeffding/Chernoff bounds on the lower tail and vertex-independence / second-moment Chebyshev bounds
on the upper tail), together with the exact `(c, α)` phase transitions for
`N(n) = ⌈2^{c n^α}⌉` (`c > 0`, `α ∈ (0, 1]`): `liminf p_{N(n),n,γ} = 0` iff `γ ≥ 1/2` or
`α = 1` and `c > (1 - H_2(γ)) / 2`, while `limsup p_{N(n),n,γ} = 1` iff `γ < 1/2` and either
`α < 1` or `c ≤ (1 - H_2(γ)) / 2`, where `H_2(γ)` is binary entropy in bits.
-/

namespace OMA.S_mo_443344

/-- The probability `P(min_{i ≠ j} hammingDist (x i) (x j) ≥ γ * n)` for `N` independent uniform
points in `{0, 1}^n`. -/
noncomputable def minGapProb (N n : ℕ) (γ : ℝ) : ℝ :=
  ((Finset.univ.filter (fun x : Fin N → (Fin n → Bool) =>
      ∀ i j : Fin N, i ≠ j → γ * (n : ℝ) ≤ (hammingDist (x i) (x j) : ℝ))).card : ℝ) /
    (2 : ℝ) ^ (N * n)

/-- The single-pair lower-tail probability `P(hammingDist X Y < γ * n)` for two independent
uniform points in `{0, 1}^n`, equal to `P(hammingDist v 0 < γ * n)` by translation invariance. -/
noncomputable def pairTailProb (n : ℕ) (γ : ℝ) : ℝ :=
  ((Finset.univ.filter (fun v : Fin n → Bool =>
      (hammingDist v (fun _ => false) : ℝ) < γ * (n : ℝ))).card : ℝ) /
    (2 : ℝ) ^ n

/-- Binary entropy function in bits, `H_2(γ) = - (γ log γ + (1 - γ) log (1 - γ)) / log 2`. -/
noncomputable def binaryEntropy (γ : ℝ) : ℝ :=
  -(γ * Real.log γ + (1 - γ) * Real.log (1 - γ)) / Real.log 2

theorem main :
    (∀ n N : ℕ, 1 ≤ n → 2 ≤ N → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 2 →
      1 - (N.choose 2 : ℝ) * Real.exp (-2 * (n : ℝ) * (1 / 2 - γ) ^ 2) ≤ minGapProb N n γ) ∧
    (∀ n N : ℕ, 1 ≤ n → 2 ≤ N → ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
      1 - (N.choose 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) ≤ minGapProb N n γ) ∧
    (∀ n N : ℕ, 1 ≤ n → 2 ≤ N → ∀ γ : ℝ, 0 < γ → γ < 1 →
      minGapProb N n γ ≤ (1 - pairTailProb n γ) ^ (N - 1) ∧
      (0 < (N.choose 2 : ℝ) * pairTailProb n γ →
        minGapProb N n γ ≤ 1 / ((N.choose 2 : ℝ) * pairTailProb n γ))) ∧
    (∀ γ c α : ℝ, 0 < γ → γ < 1 → 0 < c → 0 < α → α ≤ 1 →
      (Filter.liminf (fun n : ℕ => minGapProb (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α))) n γ)
          Filter.atTop = 0 ↔
        1 / 2 ≤ γ ∨ (α = 1 ∧ (1 - binaryEntropy γ) / 2 < c)) ∧
      (Filter.limsup (fun n : ℕ => minGapProb (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α))) n γ)
          Filter.atTop = 1 ↔
        γ < 1 / 2 ∧ (α < 1 ∨ c ≤ (1 - binaryEntropy γ) / 2))) := by
  sorry

end OMA.S_mo_443344
