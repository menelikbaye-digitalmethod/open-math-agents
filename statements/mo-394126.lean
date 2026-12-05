import Mathlib

/-!
# Characterization of tempered distributions from tempered sequences

Source: https://mathoverflow.net/questions/394126
Credit: Sudharsan Rajendiran

The asker conjectures: a distribution `f ∈ 𝓓'(ℝ)` is tempered if and only if, for every test
function `φ ∈ 𝓓(ℝ)`, the sequence `(⟨f, φ(· - k)⟩)_{k ∈ ℤ}` is a tempered sequence, i.e. bounded
by a polynomial in `k` (the asker proved the forward implication).

Formalization conventions:
* Distributions are Mathlib's `𝓓'(⊤, ℂ)`: continuous linear maps on the space `𝓓(⊤, ℝ)` of real
  smooth compactly supported test functions on `ℝ`, with complex values (this covers the real case).
* Tempered: `f` is continuous for the Schwartz-space topology restricted to test functions, i.e.
  there are `C` and `N` with `‖f φ‖ ≤ C * M` whenever `|x| ^ i * |φ^(j)(x)| ≤ M` for all `x` and
  all `i, j ≤ N`. Since `𝓓(ℝ)` is dense in `𝓢(ℝ)`, this is equivalent to `f` extending to a
  tempered distribution.
* The translate `φ(· - k)` is any test function `ψ` with `ψ x = φ (x - k)` for all `x`
  (test functions are determined by their values, so this is the translate).
* A sequence `a : ℤ → ℂ` is tempered if `‖a k‖ ≤ C * (1 + |k|) ^ N` for some `C`, `N`.
-/

open TopologicalSpace
open scoped Distributions

namespace OMA.S_mo_394126

/-- `f` is tempered: it is bounded by finitely many Schwartz seminorms on test functions. -/
def IsTempered (f : 𝓓'((⊤ : Opens ℝ), ℂ)) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (M : ℝ),
    (∀ (x : ℝ) (i j : ℕ), i ≤ N → j ≤ N → |x| ^ i * |iteratedDeriv j φ x| ≤ M) →
      ‖f φ‖ ≤ C * M

/-- For every test function `φ`, the sequence `k ↦ ⟨f, φ(· - k)⟩` over `k ∈ ℤ` is polynomially
bounded. -/
def HasTemperedTranslateSequences (f : 𝓓'((⊤ : Opens ℝ), ℂ)) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), ∃ C : ℝ, ∃ N : ℕ, ∀ (k : ℤ) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)),
    (∀ x : ℝ, ψ x = φ (x - k)) → ‖f ψ‖ ≤ C * (1 + |(k : ℝ)|) ^ N

theorem main :
    ∀ f : 𝓓'((⊤ : Opens ℝ), ℂ), IsTempered f ↔ HasTemperedTranslateSequences f := by
  sorry

end OMA.S_mo_394126
