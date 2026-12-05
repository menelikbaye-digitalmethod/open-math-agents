import Mathlib

/-!
# Linear independence of approximate square roots

Source: https://mathoverflow.net/questions/335706
Credit: @marcusbuffett
-/

namespace OMA.S_mo_335706

open scoped BigOperators

def radicalProduct {k : ℕ} (x : Fin k → ℝ) (s : Finset (Fin k)) : ℝ :=
  ∏ i ∈ s, x i

noncomputable def boundedCombination {k : ℕ}
    (c : Finset (Fin k) → ℤ) (x : Fin k → ℝ) : ℝ :=
  ∑ s, (c s : ℝ) * radicalProduct x s

/-- Using the classical independence of the square-free products of the
radicals, every prescribed integer coefficient height has a positive
separation threshold. Rational approximations sufficiently close to the
radicals preserve that separation up to a positive constant. -/
theorem main :
    ∀ (k : ℕ) (p : Fin k → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
      let root : Fin k → ℝ := fun i => Real.sqrt (p i)
      LinearIndependent ℚ (radicalProduct root) →
      ∀ B : ℕ, ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
        ∀ a : Fin k → ℚ, (∀ i, |(a i : ℝ) - root i| < ε) →
          ∀ c : Finset (Fin k) → ℤ, c ≠ 0 →
            (∀ s, |c s| ≤ (B : ℤ)) →
            δ ≤ |boundedCombination c (fun i => a i)| := by
  sorry

end OMA.S_mo_335706
