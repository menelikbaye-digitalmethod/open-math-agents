import OMAReductions.R_oeis_a191363_R1_H2_R1_H2_R1

/-!
# Reduction oeis-a191363.R1.H2.R1.H2.R1.H2.R1: Euler exponent split

The parent already treats the Euler form `u = p^e w^2` with `p ≡ 1 (mod 4)`,
`e ≡ 1 (mod 4)` and `e ≥ 5`, in the case where the local congruence
`sigma(w^2) ≡ b (mod p)` holds. The congruence `e ≡ 1 (mod 4)` with `e ≥ 5`
leaves two families: the special exponent `e = 5` (H1) and the exponents
`e ≥ 9` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

/-- Euler form with special exponent `5`. -/
def H1 : Prop :=
  ∀ a u b p w : ℕ, 0 < a → 1 < u → Odd u → 0 < b →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q ^ f) →
    (∀ q : ℕ, q.Prime → q ∣ u → 2 ^ (a + 1) < q) →
    u = (2 ^ (a + 1) - 1) * b + 2 →
    p.Prime → p % 4 = 1 → Nat.Coprime p w → u = p ^ 5 * w ^ 2 →
    sigma 1 (w ^ 2) % p = b % p →
    sigma 1 u ≠ u + b

/-- Euler form with special exponent `e ≥ 9`, `e ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ a u b p e w : ℕ, 0 < a → 1 < u → Odd u → 0 < b →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q ^ f) →
    (∀ q : ℕ, q.Prime → q ∣ u → 2 ^ (a + 1) < q) →
    u = (2 ^ (a + 1) - 1) * b + 2 →
    p.Prime → p % 4 = 1 → 9 ≤ e → e % 4 = 1 → Nat.Coprime p w → u = p ^ e * w ^ 2 →
    sigma 1 (w ^ 2) % p = b % p →
    sigma 1 u ≠ u + b

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a u b p e w ha hu hodd hb hnpower hlarge hrel hp hp4 he4 hge5 hcop hform hcong
  have : e = 5 ∨ 9 ≤ e := by omega
  rcases this with he5 | hge9
  · subst he5
    exact h1 a u b p w ha hu hodd hb hnpower hlarge hrel hp hp4 hcop hform hcong
  · exact h2 a u b p e w ha hu hodd hb hnpower hlarge hrel hp hp4 hge9 he4 hcop hform hcong

end OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1
