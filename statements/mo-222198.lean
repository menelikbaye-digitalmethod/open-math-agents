import Mathlib

/-!
# Linear dependence of the power-twisted polynomials `f₁, …, f_{p-1}` in `ℤ[x]/(x^p - 1)`

Source: https://mathoverflow.net/questions/222198
Credit: @marcusbuffett

Question (MathOverflow 222198, 2015). For a prime `p` and integers `a₁, …, a_{p-1}`, let
`f_k = a₁^k x^k + a₂^k x^{2k} + ⋯ + a_{p-1}^k x^{(p-1)k}` in `ℤ[x]/(x^p - 1)` for
`k = 1, …, p - 1`. Are `f₁, …, f_{p-1}` `ℤ`-linearly dependent, in the asker's sense that
`α₁ f₁ + ⋯ + α_{p-1} f_{p-1} = 0` for some integers `αₖ` with `α₁ α₂ ⋯ α_{p-1} ≠ 0`?

`main` states that the answer depends on the coefficients: for `p = 3` there are nonzero
coefficients `a` for which the `f_k` are dependent and coefficients for which they are not, so
neither "always dependent" nor "never dependent" holds.

Conventions:
* An element of `ℤ[x]/(x^p - 1)` is identified with its coefficient function `ZMod p → ℤ`
  (the coefficient of `x^r` for `r ∈ ZMod p`); `f p a k` is the coefficient function of `f_k`.
* The coefficients `a i` and the multipliers `α k` are indexed by `i, k ∈ {1, …, p - 1}`,
  given as functions on `ℕ` of which only these values matter.
-/

namespace OMA.S_mo_222198

/-- The coefficient function of `f_k = ∑_{i=1}^{p-1} a_i^k x^{ik}` in `ℤ[x]/(x^p - 1)`. -/
def f (p : ℕ) (a : ℕ → ℤ) (k : ℕ) : ZMod p → ℤ :=
  fun r => ∑ i ∈ Finset.Ico 1 p, if ((i * k : ℕ) : ZMod p) = r then a i ^ k else 0

/-- `f₁, …, f_{p-1}` are dependent in the asker's sense: a vanishing combination with all
multipliers nonzero. -/
def Dependent (p : ℕ) (a : ℕ → ℤ) : Prop :=
  ∃ α : ℕ → ℤ, (∀ k ∈ Finset.Ico 1 p, α k ≠ 0) ∧ ∑ k ∈ Finset.Ico 1 p, α k • f p a k = 0

/-- Whether `f₁, …, f_{p-1}` are dependent depends on the coefficients `a`. -/
theorem main :
    (∃ p, p.Prime ∧ ∃ a : ℕ → ℤ, (∀ i ∈ Finset.Ico 1 p, a i ≠ 0) ∧ Dependent p a) ∧
    (∃ p, p.Prime ∧ ∃ a : ℕ → ℤ, (∀ i ∈ Finset.Ico 1 p, a i ≠ 0) ∧ ¬ Dependent p a) := by
  sorry

end OMA.S_mo_222198
