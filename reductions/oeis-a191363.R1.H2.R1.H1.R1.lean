import OMAReductions.R_oeis_a191363_R1_H2_R1

/-!
# Reduction oeis-a191363.R1.H2.R1.H1.R1: local congruence at the special prime

The parent is the Euler form `u = p w^2` with `p ≡ 1 (mod 4)` and `p` prime to `w`.
Since `sigma` is multiplicative and `sigma(p) ≡ 1 (mod p)`, one has
`sigma(u) ≡ sigma(w^2) (mod p)`, while `u + b ≡ b (mod p)`. So `sigma(u) = u + b`
forces `sigma(w^2) ≡ b (mod p)`.

* H1: the local congruence fails;
* H2: the local congruence holds (the remaining core).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a191363_R1_H2_R1_H1_R1

open ArithmeticFunction

/-- The local congruence at `p` fails. -/
def H1 : Prop :=
  ∀ a u b p w : ℕ, 0 < a → 1 < u → Odd u → 0 < b →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q ^ f) →
    (∀ q : ℕ, q.Prime → q ∣ u → 2 ^ (a + 1) < q) →
    u = (2 ^ (a + 1) - 1) * b + 2 →
    p.Prime → p % 4 = 1 → Nat.Coprime p w → u = p * w ^ 2 →
    sigma 1 (w ^ 2) % p ≠ b % p →
    sigma 1 u ≠ u + b

/-- The local congruence at `p` holds. -/
def H2 : Prop :=
  ∀ a u b p w : ℕ, 0 < a → 1 < u → Odd u → 0 < b →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q ^ f) →
    (∀ q : ℕ, q.Prime → q ∣ u → 2 ^ (a + 1) < q) →
    u = (2 ^ (a + 1) - 1) * b + 2 →
    p.Prime → p % 4 = 1 → Nat.Coprime p w → u = p * w ^ 2 →
    sigma 1 (w ^ 2) % p = b % p →
    sigma 1 u ≠ u + b

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H2_R1.H1 := by
  intro h1 h2 a u b p w ha hu hodd hb hnpower hlarge hrel hp hp4 hcop hform
  by_cases h : sigma 1 (w ^ 2) % p = b % p
  · exact h2 a u b p w ha hu hodd hb hnpower hlarge hrel hp hp4 hcop hform h
  · exact h1 a u b p w ha hu hodd hb hnpower hlarge hrel hp hp4 hcop hform h

end OMA.R_oeis_a191363_R1_H2_R1_H1_R1
