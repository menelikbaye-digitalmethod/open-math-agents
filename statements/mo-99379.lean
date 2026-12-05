import Mathlib

namespace OMA.S_mo_99379

def risingFactorial (x : ℂ) (n : ℕ) : ℂ :=
  ∏ i : Fin n, (x + (i.1 : ℂ))

noncomputable def hypergeometricCoeff {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (w : ℂ) (n : ℕ) : ℂ :=
  (∏ i, risingFactorial (a i) n) * w ^ n /
    ((∏ j, risingFactorial (b j) n) * (Nat.factorial n : ℂ))

noncomputable def gaussianCoeff (a b c w : ℂ) (n : ℕ) : ℂ :=
  risingFactorial a n * risingFactorial b n * w ^ n /
    (risingFactorial c n * (Nat.factorial n : ℂ))

noncomputable def productExampleCoeff (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    gaussianCoeff 1 1 1 1 k * gaussianCoeff (-1) 1 2 1 (n - k)

theorem main :
    (∀ n : ℕ, productExampleCoeff n = if n = 0 then 1 else (2 : ℂ)⁻¹) ∧
      ¬ ∃ (p q : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (w : ℂ),
        ∀ n : ℕ, hypergeometricCoeff a b w n = productExampleCoeff n := by
  sorry

end OMA.S_mo_99379
