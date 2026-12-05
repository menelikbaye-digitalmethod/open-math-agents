import OMAReductions.R_oeis_a191363_R1_H2_R1
import Mathlib
/-!
# Step `oeis-a191363.R1.H2.R1.H2`: the congruence modulo the special prime
Here `u = p^e w^2` with `p ∤ w`. Since `σ` is multiplicative and `σ(p^e) ≡ 1 (mod p)`,
`σ(u) ≡ σ(w^2) (mod p)`, while `σ(u) = u + b ≡ b (mod p)`. So `σ(u) = u + b` forces
`σ(w^2) ≡ b (mod p)`.
* `H1`: `σ(w^2) ≢ b (mod p)`;
* `H2`: `σ(w^2) ≡ b (mod p)` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a191363_R1_H2_R1_H2_R1

open ArithmeticFunction

/-- The local congruence at `p` fails. -/
def H1 : Prop := ∀ a u b p e w : ℕ, 0 < a → 1 < u → Odd u → 0 < b →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q ^ f) →
    (∀ q : ℕ, q.Prime → q ∣ u → 2 ^ (a + 1) < q) →
    u = (2 ^ (a + 1) - 1) * b + 2 →
    p.Prime → p % 4 = 1 → e % 4 = 1 → 5 ≤ e → Nat.Coprime p w → u = p ^ e * w ^ 2 →
    sigma 1 (w ^ 2) % p ≠ b % p →
    sigma 1 u ≠ u + b

/-- The local congruence at `p` holds. -/
def H2 : Prop := ∀ a u b p e w : ℕ, 0 < a → 1 < u → Odd u → 0 < b →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q ^ f) →
    (∀ q : ℕ, q.Prime → q ∣ u → 2 ^ (a + 1) < q) →
    u = (2 ^ (a + 1) - 1) * b + 2 →
    p.Prime → p % 4 = 1 → e % 4 = 1 → 5 ≤ e → Nat.Coprime p w → u = p ^ e * w ^ 2 →
    sigma 1 (w ^ 2) % p = b % p →
    sigma 1 u ≠ u + b

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H2_R1.H2 := by
  intro h1 h2 a u b p e w c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  by_cases h : sigma 1 (w ^ 2) % p = b % p
  · exact h2 a u b p e w c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 h
  · exact h1 a u b p e w c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 h

end OMA.R_oeis_a191363_R1_H2_R1_H2_R1
