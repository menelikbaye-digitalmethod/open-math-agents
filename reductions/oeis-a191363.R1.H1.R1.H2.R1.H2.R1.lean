import OMAReductions.R_oeis_a191363_R1_H1_R1_H2_R1

/-!
# Reduction oeis-a191363.R1.H1.R1.H2.R1.H2.R1: Euler exponent split

The parent is the remaining case of `σ(u) + 2 = 2u` in Euler form `u = p^e w^2`
with `p ≡ 3 (mod 8)` and the local congruence `σ(w^2) + 2 ≡ 0 (mod p)`.
The condition `e ≡ 1 (mod 4)` splits into the special exponent `e = 1` (H1)
and the exponents `e ≥ 5` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction

/-- Special exponent `e = 1`. -/
def H1 : Prop :=
  ∀ u p w : ℕ, 1 < u → Odd u →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q ^ f) →
    p.Prime → p % 8 = 3 → Nat.Coprime p w → u = p * w ^ 2 →
    (sigma 1 (w ^ 2) + 2) % p = 0 →
    sigma 1 u + 2 ≠ 2 * u

/-- Special exponent `e ≥ 5`, `e ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ u p e w : ℕ, 1 < u → Odd u →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q ^ f) →
    p.Prime → p % 8 = 3 → 5 ≤ e → e % 4 = 1 → Nat.Coprime p w → u = p ^ e * w ^ 2 →
    (sigma 1 (w ^ 2) + 2) % p = 0 →
    sigma 1 u + 2 ≠ 2 * u

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 u p e w hu hodd hnp hp hp8 he4 hcop huform hcong
  have hepos : 0 < e := by omega
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hepos) with he1 | _
  · have : e = 1 := by omega
    subst this
    rw [pow_one] at huform
    exact h1 u p w hu hodd hnp hp hp8 hcop huform hcong
  · have : 5 ≤ e := by omega
    exact h2 u p e w hu hodd hnp hp hp8 this he4 hcop huform hcong

end OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1
