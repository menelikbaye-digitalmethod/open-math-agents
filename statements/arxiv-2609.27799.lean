import Mathlib

/-!
# Integral relations of the pentagon cone

Cristian Anghel, *Relative Logarithmic AKSZ Descent on Joyce Generalized Corners*,
Proposition 19.1.
https://arxiv.org/abs/2609.27799

The five primitive dual-ray vectors generate the ambient integral lattice.
Their integral relation lattice has the two displayed relation vectors as a basis,
so each relation has a unique expression as an integral combination of them.
-/

namespace OMA.S_arxiv_2609_27799

def q₁ : ℤ × ℤ × ℤ := (0, 1, 0)
def q₂ : ℤ × ℤ × ℤ := (-1, 1, 1)
def q₃ : ℤ × ℤ × ℤ := (-1, -1, 3)
def q₄ : ℤ × ℤ × ℤ := (1, -1, 1)
def q₅ : ℤ × ℤ × ℤ := (1, 0, 0)

def combination (a b c d e : ℤ) : ℤ × ℤ × ℤ :=
  a • q₁ + b • q₂ + c • q₃ + d • q₄ + e • q₅

theorem main :
    (∀ v : ℤ × ℤ × ℤ, ∃ a b c d e, combination a b c d e = v) ∧
    (2 • q₁ + q₃ = 2 • q₂ + q₄) ∧
    (2 • q₁ + q₄ = q₂ + 2 • q₅) ∧
    (∀ a b c d e : ℤ, combination a b c d e = 0 ↔
      ∃! coeff : ℤ × ℤ,
        a = 2 * coeff.1 + 2 * coeff.2 ∧
        b = -2 * coeff.1 - coeff.2 ∧
        c = coeff.1 ∧
        d = -coeff.1 + coeff.2 ∧
        e = -2 * coeff.2) := by
  sorry

end OMA.S_arxiv_2609_27799
