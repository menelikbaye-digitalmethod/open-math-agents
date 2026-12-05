import Mathlib

/-!
# Symmetries of the Lommel polynomials in the order

Source: https://arxiv.org/abs/1910.02271 (Petr Blaschke, *The asymptotic zero distribution of Lommel
polynomials as functions of the order with a variable complex argument*, Section 1, equation (3) and
the first relation of equation (5))

> It is well known that the Lommel polynomials determined by the recurrence
> R_{n+1,ν}(x) = 2(ν+n)/x R_{n,ν}(x) − R_{n−1,ν}(x), n ∈ ℕ_0, (1)
> with the standard initial setting R_{−1,ν}(x)=0 and R_{0,ν}(x)=1, for ν ∈ ℂ and x ∈ ℂ∖{0} [...]
> If follows easily from the hypergeometric representation that
> R_{n,ν}(−x) = (−1)^n R_{n,ν}(x) = R_{n,1−n−ν}(x), (3)
> for n ∈ ℕ_0, ν ∈ ℂ, and x ∈ ℂ∖{0}. [...] we introduce polynomials
> Q_n^{(α)}(z) := R_{n,(1−n−nz)/2}(iαn), (4)
> for n ∈ ℕ_0, z ∈ ℂ, and α ∈ ℝ∖{0}. Then (3) implies symmetry relations
> Q_n^{(α)}(−z) = (−1)^n Q_n^{(α)}(z) and [...] (5)

What is stated: equation (3) in full (both equalities, for every n ∈ ℕ_0, ν ∈ ℂ and x ∈ ℂ∖{0}), and
the first relation of (5), Q_n^{(α)}(−z) = (−1)^n Q_n^{(α)}(z) for every n ∈ ℕ_0, real α ≠ 0 and
z ∈ ℂ. The second relation of (5), the complex conjugation identity, is not stated here (as printed,
without a factor (−1)^n, it fails already for n = 1, where Q_1^{(α)}(z) = iz/α).

Conventions: `R n ν x` is R_{n,ν}(x), defined from the recurrence (1) with R_{−1,ν} = 0 and
R_{0,ν} = 1, i.e. R_{0,ν}(x) = 1, R_{1,ν}(x) = 2ν/x and
R_{n+2,ν}(x) = 2(ν+n+1)/x · R_{n+1,ν}(x) − R_{n,ν}(x); division is the field division of ℂ (the
statement only uses x ≠ 0, except in Q_0^{(α)}, which is the constant 1 for every argument).
`Q n α z` is Q_n^{(α)}(z) = R_{n,(1−n−nz)/2}(iαn), with α real.
-/

namespace OMA.S_arxiv_1910_02271

/-- The Lommel polynomials `R_{n,ν}(x)`, from the three-term recurrence. -/
noncomputable def R : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, ν, x => 2 * ν / x
  | (n + 2), ν, x => 2 * (ν + (n + 1 : ℕ)) / x * R (n + 1) ν x - R n ν x

/-- `Q_n^{(α)}(z) = R_{n,(1−n−nz)/2}(iαn)`. -/
noncomputable def Q (n : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  R n ((1 - n - n * z) / 2) (Complex.I * α * n)

theorem main :
    ∀ n : ℕ,
      (∀ (ν x : ℂ), x ≠ 0 →
        R n ν (-x) = (-1) ^ n * R n ν x ∧ (-1) ^ n * R n ν x = R n (1 - n - ν) x) ∧
      (∀ (α : ℝ), α ≠ 0 → ∀ z : ℂ, Q n α (-z) = (-1) ^ n * Q n α z) := by
  sorry

end OMA.S_arxiv_1910_02271
