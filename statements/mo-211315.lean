import Mathlib

/-!
# Approximating a real by a ratio of primes

Source: https://mathoverflow.net/questions/211315
Credit: @strickvl

The bound is uniform over all closed intervals of the prescribed width whose
endpoints are strictly between zero and one. The exponent follows from Jia's
published short-interval theorem. The four finite values are the optimal
uniform bounds at the widths in the source.
-/

namespace OMA.S_mo_211315

def Covers (ε : ℝ) (Q : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → x + ε < 1 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Q ∧
      x ≤ (p : ℝ) / (q : ℝ) ∧ (p : ℝ) / (q : ℝ) ≤ x + ε

def Optimal (D Q : ℕ) : Prop :=
  IsLeast {N : ℕ | Covers ((1 : ℝ) / D) N} Q

theorem main :
    (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Q : ℕ,
        (Q : ℝ) ≤ C * ε ^ (-(20 / 19 : ℝ) - η) ∧ Covers ε Q) ∧
    Optimal 10000 20023 ∧ Optimal 100000 200383 ∧
    Optimal 1000000 2000083 ∧ Optimal 10000000 20000161 := by
  sorry

end OMA.S_mo_211315
