import Mathlib

/-!
MathOverflow 492157: Zeros of trigonometric polynomials (odd cosine and sine sums)
Source: https://mathoverflow.net/questions/492157

Pólya and Szegö showed that cosine and sine polynomials with monotonically increasing
nonnegative coefficients 0 ≤ a_0 ≤ ... ≤ a_{n-1} < a_n have exact simple zeros in [0, π).
For odd sums u(θ) = ∑_{k=0}^{n-1} a_k cos((2k+1)θ) and v(θ) = ∑_{k=0}^{n-1} a_k sin((2k+1)θ)
with 0 ≤ a_0 ≤ ... ≤ a_{n-2} < a_{n-1} (or 0 < a_0 when n = 1), both u and v have
exactly 2n - 1 zeros in [0, π), and all of these zeros are simple.
-/

namespace OMA.S_mo_492157

/-- Odd cosine trigonometric polynomial `∑_{k=0}^{n-1} a_k cos((2k + 1) θ)`. -/
noncomputable def oddCosSum {n : ℕ} (a : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∑ k : Fin n, a k * Real.cos (((2 * k.val + 1 : ℕ) : ℝ) * θ)

/-- Odd sine trigonometric polynomial `∑_{k=0}^{n-1} a_k sin((2k + 1) θ)`. -/
noncomputable def oddSinSum {n : ℕ} (a : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∑ k : Fin n, a k * Real.sin (((2 * k.val + 1 : ℕ) : ℝ) * θ)

/-- A real function has simple zeros on a set `S` if its derivative is nonzero at every
zero in `S`. -/
def SimpleZerosOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ θ ∈ S, f θ = 0 → deriv f θ ≠ 0

/-- For `n ≥ 1` and `0 ≤ a_0 ≤ ... ≤ a_{n-2} < a_{n-1}` (with `0 < a_0` if `n = 1`),
both `oddCosSum a` and `oddSinSum a` have exact `2n - 1` simple zeros in `[0, π)`. -/
theorem main :
    ∀ (n : ℕ) (hn : 1 ≤ n) (a : Fin n → ℝ),
      (∀ k : Fin n, 0 ≤ a k) →
      Monotone a →
      (∀ (h : 2 ≤ n), a ⟨n - 2, by omega⟩ < a ⟨n - 1, by omega⟩) →
      (n = 1 → 0 < a ⟨0, hn⟩) →
      (Set.ncard {θ ∈ Set.Ico (0 : ℝ) Real.pi | oddCosSum a θ = 0} = 2 * n - 1 ∧
        SimpleZerosOn (oddCosSum a) (Set.Ico (0 : ℝ) Real.pi)) ∧
      (Set.ncard {θ ∈ Set.Ico (0 : ℝ) Real.pi | oddSinSum a θ = 0} = 2 * n - 1 ∧
        SimpleZerosOn (oddSinSum a) (Set.Ico (0 : ℝ) Real.pi)) := by
  sorry

end OMA.S_mo_492157
