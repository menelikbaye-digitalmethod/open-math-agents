import Mathlib

/-!
# Non-negativity of the modified Fejér kernel for Bessel–Fourier series

Source: https://arxiv.org/abs/2410.17681, Section 4, Conjecture 1 (Ryan L. Acosta Babb, A
partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero)
Credit: @marcusbuffett

Let `J₀(x) = Σ_{k ≥ 0} (-x²/4)^k / (k!)²` be the Bessel function of the first kind of order
zero and `0 < j₁ < j₂ < ⋯` its positive zeros. The modified Fejér kernel of Section 3 is
`K^α_M(x) = Σ_{m=1}^{M} (1 - m/(M+1)) j_m^α J₀(j_m x)`, with `K^α_0 ≡ 1`. Conjecture 1 states
that `K^α_M(x) ≥ 0` for all `0 ≤ α ≤ 1/2`, `M ∈ ℕ` and `x ∈ [0, 1]`; the paper uses it to
strengthen Theorem 1.4 and to approach the case `α = 1/2`. The statement below asserts that
Conjecture 1 is false.
-/

namespace OMA.S_arxiv_2410_17681

/-- The Bessel function of the first kind of order zero, by its power series. -/
noncomputable def besselJ0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-(x ^ 2) / 4) ^ k / ((k.factorial : ℝ) ^ 2)

/-- The positive zeros `j₁ < j₂ < ⋯` of `J₀` in increasing order, indexed from one (index zero
is unused): `j_{m+1}` is the least zero of `J₀` greater than `j_m`. -/
noncomputable def j : ℕ → ℝ
  | 0 => 0
  | 1 => sInf {x : ℝ | 0 < x ∧ besselJ0 x = 0}
  | n + 2 => sInf {x : ℝ | 0 < x ∧ j (n + 1) < x ∧ besselJ0 x = 0}

/-- The modified Fejér kernel `K^α_M(x)`, with `K^α_0 ≡ 1`. -/
noncomputable def K (α : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  if M = 0 then 1 else
    ∑ m ∈ Finset.Icc 1 M, (1 - (m : ℝ) / ((M : ℝ) + 1)) * (j m) ^ α * besselJ0 (j m * x)

/-- Conjecture 1 of arXiv:2410.17681 is false: `K^α_M(x) < 0` for some `0 ≤ α ≤ 1/2`, some
`M` and some `x ∈ [0, 1]`. -/
theorem main : ¬ ∀ α : ℝ, 0 ≤ α → α ≤ (1 : ℝ) / 2 →
    ∀ M : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ K α M x := by
  sorry

end OMA.S_arxiv_2410_17681
