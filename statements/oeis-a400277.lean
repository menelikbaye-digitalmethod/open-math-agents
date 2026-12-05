import Mathlib

open Polynomial Filter Set
open scoped Polynomial.Bivariate
namespace OMA.S_oeis_a400277

/-- Sajid Khan Hussain's A400277. -/
def remainder (n : ℕ) : ℕ := n.totient ^ 2 % (n+1)

namespace Branches
/-- A relation valid on a real tail, with real coefficients. -/
def Curve (f : ℝ → ℝ) : Prop :=
  ∃ P : ℝ[X][Y], P≠0 ∧ ∀ᶠ x in atTop, P.evalEval x (f x)=0
end Branches

/-- An algebraic family means a continuous real algebraic branch on a tail
that takes integral values at all sufficiently large integer parameters and
is unbounded there. Its composite counterexamples contain a full progression. -/
def Statement : Prop :=
  (∀ f : ℝ → ℝ, Branches.Curve f → ∀ T : ℝ, ContinuousOn f (Ici T) →
    (∀ᶠ j : ℕ in atTop, ∃ z : ℤ, f j=(z:ℝ)) →
    (∀ b M : ℕ, ∃ j≥M, (b:ℝ)<f (j:ℕ)) →
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ n : ℕ,
      f ((a+d*k:ℕ):ℝ)=(n:ℝ) ∧ 1<n ∧ ¬n.Prime ∧ remainder n≠4) ∧
  (∀ P : ℚ[X], 0 < P.natDegree → 0 < P.leadingCoeff →
    (∀ j : ℕ, ∃ z : ℤ, P.eval (j:ℚ)=(z:ℚ)) →
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ n : ℕ,
      P.eval ((a+d*k:ℕ):ℚ)=(n:ℚ) ∧ 1<n ∧ ¬n.Prime ∧ remainder n≠4) ∧
  (∀ p q : ℕ, p.Prime → q.Prime → (remainder (p*q)=4 ↔ p*q=4 ∨ p*q=6))

theorem main : Statement := by sorry
end OMA.S_oeis_a400277
