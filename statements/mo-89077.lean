import Mathlib

/-!
# An arithmetic criterion for the closure of polynomial roots
David Feldman, MathOverflow 89077 (2012), https://mathoverflow.net/q/89077,
CC BY-SA 3.0. Formalization: @AndrewG179. We use real coordinate pairs for
the usual topology of the complex plane. A zero of the zero polynomial is
any point; no nonzero or monic assumption is imposed. On the right all
quantifiers are over rational numbers or members of the input family of
integer polynomials. Rationals here encode ratios of pairs of integers.
-/
namespace OMA.S_mo_89077

abbrev RatI := QuadraticAlgebra ℚ (-1) 0

def qEval (p : Polynomial ℤ) (a b : ℚ) : RatI :=
  p.eval₂ (Int.castRingHom RatI) ⟨a,b⟩

def test (p : Polynomial ℤ) (a b r : ℚ) : Prop :=
  ∃ s : ℚ, 0 < s ∧ s < r ∧ ∀ ε : ℚ, 0 < ε → ∃ u v : ℚ,
    max |u-a| |v-b| < s ∧
    (qEval p u v).re ^ 2 + (qEval p u v).im ^ 2 < ε

def root (p : Polynomial ℤ) (x : ℝ × ℝ) : Prop :=
  (p.map (Int.castRingHom ℂ)).eval (⟨x.1, x.2⟩ : ℂ) = 0

theorem main : ∀ (S : Set (Polynomial ℤ)) (q : Polynomial ℤ),
    {x | root q x} ⊆ closure {x | ∃ p ∈ S, root p x} ↔
    ∀ a b r : ℚ, test q a b r → ∃ p ∈ S, test p a b r := by
  sorry

end OMA.S_mo_89077
