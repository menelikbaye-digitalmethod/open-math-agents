import Mathlib

/-! # How to construct Weil numbers in a given CM quartic field?
Source: https://mathoverflow.net/questions/111235

The answer is a complete characterization: the Weil `q`-numbers in a quartic
CM field are exactly the integral solutions of one relative norm equation,
namely `x * c x = q`, where `c` is CM conjugation.  Thus this theorem describes
all such numbers (and reduces their construction to solving that equation in
the real quadratic subfield).
-/
namespace OMA.S_mo_111235

/-- Integral Weil numbers of size `q`, with all complex embeddings included. -/
def WeilNumbers (K : Type*) [Field K] [NumberField K] (q : ℕ) : Set K :=
  {x | IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ^ 2 = (q : ℝ)}

/-- Integral solutions of the relative norm equation for CM conjugation. -/
def RelativeNormSolutions (K : Type*) [Field K] [NumberField K]
    [NumberField.IsCMField K] (q : ℕ) : Set K :=
  {x | IsIntegral ℤ x ∧
    x * NumberField.IsCMField.complexConj K x = (q : K)}

theorem main : ∀ (K : Type*) [Field K] [NumberField K] [NumberField.IsCMField K],
    Module.finrank ℚ K = 4 → ∀ (p n q : ℕ), Nat.Prime p → 0 < n → q = p ^ n →
    WeilNumbers K q = RelativeNormSolutions K q := by sorry

end OMA.S_mo_111235
