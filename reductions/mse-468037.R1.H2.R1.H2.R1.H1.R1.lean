import OMAReductions.R_mse_468037_R1_H2_R1_H2_R1

/-!
# Reduction mse-468037.R1.H2.R1.H2.R1.H1.R1: Euler exponent split

The parent excludes a factor 101 in `sigma(q^k)` for an odd perfect number in Euler
form `q^k m^2` with `q ≡ k ≡ 1 (mod 4)` and an admissible residue of `q` modulo 101.
The congruence `k ≡ 1 (mod 4)` leaves two families: the special exponent `k = 1`
(H1) and the exponents `k ≥ 5` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction

/-- Euler form with special exponent `1`. -/
def H1 : Prop :=
  ∀ q m : ℕ, q.Prime → q % 4 = 1 → q.Coprime m →
    Odd (q * m ^ 2) → Nat.Perfect (q * m ^ 2) →
    (q : ZMod 101) ^ 50 = 1 → (q < 101 → q ∈ ([13, 17, 37, 97] : List ℕ)) →
    ¬ 101 ∣ sigma 1 q

/-- Euler form with special exponent `k ≥ 5`, `k ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ q k m : ℕ, q.Prime → q % 4 = 1 → 5 ≤ k → k % 4 = 1 → q.Coprime m →
    Odd (q ^ k * m ^ 2) → Nat.Perfect (q ^ k * m ^ 2) →
    (q : ZMod 101) ^ 50 = 1 → (q < 101 → q ∈ ([13, 17, 37, 97] : List ℕ)) →
    ¬ 101 ∣ sigma 1 (q ^ k)

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 q k m hq hq4 hk4 hcop hodd hperf hres hlist
  have : k = 1 ∨ 5 ≤ k := by omega
  rcases this with hk1 | hge5
  · subst hk1
    rw [pow_one] at hodd hperf ⊢
    exact h1 q m hq hq4 hcop hodd hperf hres hlist
  · exact h2 q k m hq hq4 hge5 hk4 hcop hodd hperf hres hlist

end OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1
