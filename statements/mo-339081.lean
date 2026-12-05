import Mathlib

/-!
# A binomial-transform identity for Ramanujan-Sato type series (levels 4, 6, 10)

Source: https://mathoverflow.net/questions/339081

The question (part I, the question's own displayed yes/no claim): given any `A, B, C`, if the
series converge, is it true that

  `C^(-3/2) * ∑_{k ≥ 0} s₁(k) (A k + B) / C^k
     = (C + 4r)^(-3/2) * ∑_{k ≥ 0} s₂(k) (A k + B - D r) / (C + 4r)^k`

where `s₁(k) = binom(2k,k)^(2-p) * ∑_{j=0}^k binom(k,j)^(2+p)`,
`s₂(k) = binom(2k,k) * ∑_{j=0}^k r^(k-j) binom(k,j) binom(2j,j)^(1-p) ∑_{m=0}^j binom(j,m)^(2+p)`,
`D = (2A - 4B)/C`, for any real `r` with `C (C + 4r) > 0`?
Sections II-IV of the question are the examples `p = 0, 1, 2` (levels 4, 6, 10); the claim
formalized here is the general claim of section I.

Conventions and reading choices.
* `p` is an arbitrary integer (the question leaves `p` free; its examples are `p = 0, 1, 2`).
  The powers with exponents `2 - p`, `1 - p`, `2 + p` are integer powers (`zpow`) of the positive
  real numbers `binom(2k,k)` and `binom(k,j)` with `0 ≤ j ≤ k`, so no junk value occurs.
* `C` and `r` are real (the condition `C (C + 4r) > 0` is an order condition), `C` may be
  negative as in the question's example `C = -2^9`. `A` and `B` are arbitrary complex numbers
  (this includes all real `A, B`).
* `C^(3/2)` and `(C+4r)^(3/2)` are the principal complex powers (`Complex.cpow`), as in the
  question's own example, where `(-2^9)^(3/2)` is a non-real complex number. They are nonzero
  because `C (C + 4r) > 0`.
* `r ^ (k - j)` only occurs for `j ≤ k` (natural subtraction is exact) and `0 ^ 0 = 1`, so
  `r = 0` gives `s₂ = s₁`.
* `If the series converges` is read as: both series converge in the ordinary sense, i.e. their
  sequences of partial sums `∑_{k < n}` have limits `L₁` and `L₂` (conditional convergence is
  allowed, absolute convergence is not required). The claim is then the displayed identity
  between `L₁ / C^(3/2)` and `L₂ / (C+4r)^(3/2)`.
-/

namespace OMA.S_mo_339081

open Filter Topology

/-- `s₁(k) = binom(2k,k)^(2-p) * ∑_{j=0}^k binom(k,j)^(2+p)` (integer powers of real numbers). -/
noncomputable def s1 (p : ℤ) (k : ℕ) : ℝ :=
  ((Nat.choose (2 * k) k : ℕ) : ℝ) ^ (2 - p) *
    ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) ^ (2 + p)

/-- `s₂(k) = binom(2k,k) * ∑_{j=0}^k r^(k-j) binom(k,j) binom(2j,j)^(1-p) ∑_{m=0}^j binom(j,m)^(2+p)`. -/
noncomputable def s2 (p : ℤ) (r : ℝ) (k : ℕ) : ℝ :=
  ((Nat.choose (2 * k) k : ℕ) : ℝ) *
    ∑ j ∈ Finset.range (k + 1),
      r ^ (k - j) * ((Nat.choose k j : ℕ) : ℝ) * ((Nat.choose (2 * j) j : ℕ) : ℝ) ^ (1 - p) *
        ∑ m ∈ Finset.range (j + 1), ((Nat.choose j m : ℕ) : ℝ) ^ (2 + p)

theorem main : ∀ (p : ℤ) (A B : ℂ) (C r : ℝ), 0 < C * (C + 4 * r) → ∀ L₁ L₂ : ℂ,
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      ((s1 p k : ℝ) : ℂ) * (A * (k : ℂ) + B) / (C : ℂ) ^ k) atTop (𝓝 L₁) →
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      ((s2 p r k : ℝ) : ℂ) * (A * (k : ℂ) + B - (2 * A - 4 * B) / (C : ℂ) * (r : ℂ)) /
        ((C + 4 * r : ℝ) : ℂ) ^ k) atTop (𝓝 L₂) →
    L₁ / (C : ℂ) ^ (3 / 2 : ℂ) = L₂ / ((C + 4 * r : ℝ) : ℂ) ^ (3 / 2 : ℂ) := by
  sorry

end OMA.S_mo_339081
