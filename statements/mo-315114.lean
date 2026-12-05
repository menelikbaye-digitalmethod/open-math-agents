import Mathlib

/-!
# Legendre signs of semiprime values of quadratics

Source: https://mathoverflow.net/questions/315114/semi-primes-represented-by-quadratic-polynomials

Delmastro asks if both signs have positive density among semiprime values.
We order the distinct prime factors as p < q and take the symbol (p/q).
Density is relative to the inputs yielding such semiprimes, counted over
positive inputs up to N. Positive lower density expresses a uniform positive
proportion without requiring the proportion to have a limit.
-/

namespace OMA.S_mo_315114

def HasFactors (G : Polynomial ℤ) (n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ G.eval (n : ℤ) = (p : ℤ) * (q : ℤ)

noncomputable def countSemiprimes (G : Polynomial ℤ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => ∃ p q, HasFactors G n p q)).card

noncomputable def countSign (G : Polynomial ℤ) (sign : ℤ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n =>
    ∃ (p q : ℕ) (h : Fact q.Prime), HasFactors G n p q ∧
      @legendreSym q h (p : ℤ) = sign)).card

theorem main : ∀ G : Polynomial ℤ, G.natDegree = 2 → Irreducible G →
    0 < G.leadingCoeff → (∃ n : ℤ, ¬ (2 : ℤ) ∣ G.eval n) →
    Filter.Tendsto (countSemiprimes G) Filter.atTop Filter.atTop ∧
      ∀ sign : ℤ, (sign = -1 ∨ sign = 1) →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop,
          c * (countSemiprimes G N : ℝ) ≤ (countSign G sign N : ℝ) := by
  sorry

end OMA.S_mo_315114
