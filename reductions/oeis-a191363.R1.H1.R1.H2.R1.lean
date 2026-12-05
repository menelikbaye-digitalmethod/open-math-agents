import OMAReductions.R_oeis_a191363_R1_H1_R1
import Mathlib
/-!
# A191363, step `oeis-a191363.R1.H1.R1.H2`: the congruence modulo the special prime
Here `u = p^e w^2` with `p ∤ w`. Since `σ` is multiplicative and `σ(p^e) ≡ 1 (mod p)`,
`σ(u) ≡ σ(w^2) (mod p)`, while `σ(u) + 2 = 2u ≡ 0 (mod p)`. So the equation forces
`σ(w^2) + 2 ≡ 0 (mod p)`.
* `H1`: `σ(w^2) + 2 ≢ 0 (mod p)` (proved);
* `H2`: `σ(w^2) + 2 ≡ 0 (mod p)` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a191363_R1_H1_R1_H2_R1

open ArithmeticFunction

/-- The local congruence at `p` fails. -/
def H1 : Prop := ∀ u p e w : ℕ, 1 < u → Odd u →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q ^ f) →
    p.Prime → p % 8 = 3 → e % 4 = 1 → Nat.Coprime p w → u = p ^ e * w ^ 2 →
    (sigma 1 (w ^ 2) + 2) % p ≠ 0 →
    sigma 1 u + 2 ≠ 2 * u

/-- The local congruence at `p` holds. -/
def H2 : Prop := ∀ u p e w : ℕ, 1 < u → Odd u →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q ^ f) →
    p.Prime → p % 8 = 3 → e % 4 = 1 → Nat.Coprime p w → u = p ^ e * w ^ 2 →
    (sigma 1 (w ^ 2) + 2) % p = 0 →
    sigma 1 u + 2 ≠ 2 * u

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R1.H2 := by
  intro h1 h2 u p e w c1 c2 c3 c4 c5 c6 c7 c8
  by_cases h : (sigma 1 (w ^ 2) + 2) % p = 0
  · exact h2 u p e w c1 c2 c3 c4 c5 c6 c7 c8 h
  · exact h1 u p e w c1 c2 c3 c4 c5 c6 c7 c8 h

end OMA.R_oeis_a191363_R1_H1_R1_H2_R1
