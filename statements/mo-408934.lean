import Mathlib

/-!
# Does convolution by a Schwartz function preserve symbol classes?

Source: https://mathoverflow.net/questions/408934
Credit: @lucataco

The asker fixes a Schwartz function `φ ∈ 𝓢(ℝⁿ)` and asks whether convolution `· * φ` preserves
the usual symbol spaces `S^m(ℝⁿ)` and the spaces `S^m_phg(ℝⁿ)` of classical (one-step
polyhomogeneous) symbols.

Status on the page: no answer. In a comment Yonah Borns-Weil remarks that differentiation commutes
with convolution, so only the `C⁰` symbol bound has to be checked.

What `main` states: the first of the two questions, for the full class `S^m`. For every
dimension `n`, every real order `m`, every Schwartz function `φ : ℝⁿ → ℂ` and every symbol
`a ∈ S^m(ℝⁿ)`, the convolution `ξ ↦ ∫ a(ξ - η) φ(η) dη` again lies in `S^m(ℝⁿ)`.

Conventions: `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure; symbols are complex
valued. `S^m(ℝⁿ)` (the Hörmander class `S^m_{1,0}` of symbols depending on `ξ` only) is the set
of smooth `a` such that for each order `k` there is `C` with `‖D^k a(ξ)‖ ≤ C (1 + |ξ|)^(m - k)`
for all `ξ`, where `D^k a` is the `k`-th Fréchet derivative (`iteratedFDeriv`). This is the
same class as the usual definition `|∂^α a(ξ)| ≤ C_α ⟨ξ⟩^(m - |α|)`: the operator norm of
`D^k a(ξ)` is comparable to the maximum of the `|∂^α a(ξ)|` with `|α| = k`, and
`⟨ξ⟩ ≤ 1 + |ξ| ≤ √2 ⟨ξ⟩`. The convolution is written as a Bochner integral.

Not stated here: the second question, about the classical symbol spaces `S^m_phg`.
The proof file proves `main`: derivatives fall on `a` under the integral sign, and Peetre's
inequality `(1 + |ξ - η|)^s ≤ (1 + |ξ|)^s (1 + |η|)^|s|` together with the decay of `φ`
gives the bounds.
-/

namespace OMA.S_mo_408934

open MeasureTheory
open scoped ContDiff

/-- The symbol class `S^m(ℝⁿ)` of complex valued symbols depending on `ξ` only. -/
def SymbolClass (n : ℕ) (m : ℝ) : Set (EuclideanSpace ℝ (Fin n) → ℂ) :=
  {a | ContDiff ℝ ∞ a ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ C * (1 + ‖ξ‖) ^ (m - k)}

theorem main : ∀ (n : ℕ) (m : ℝ) (φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (a : EuclideanSpace ℝ (Fin n) → ℂ),
    a ∈ SymbolClass n m → (fun ξ => ∫ η, a (ξ - η) * φ η) ∈ SymbolClass n m := by
  sorry

end OMA.S_mo_408934
