import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1

/-!
# Reduction OeisA17666.conjecture.R1.H2.R1.H2.R1.H2.R1: Euler exponent split

The parent already places an odd multiperfect number of index `k ≡ 2 (mod 4)` in Euler form
`n = p^e m^2` with `p ≡ e ≡ 1 (mod 4)`. The congruence `e ≡ 1 (mod 4)` leaves two families:
the special exponent `e = 1` (H1) and the exponents `e ≥ 5` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

/-- Euler form with special exponent `1`. -/
def H1 : Prop :=
  ∀ n k p m : ℕ, 1 < n → Odd n → 3 ≤ k → 7 ≤ n.primeFactors.card →
    k % 4 = 2 → p.Prime → p % 4 = 1 → p.Coprime m → n = p * m ^ 2 →
    sigma 1 n ≠ k * n

/-- Euler form with special exponent `e ≥ 5`, `e ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ n k p e m : ℕ, 1 < n → Odd n → 3 ≤ k → 7 ≤ n.primeFactors.card →
    k % 4 = 2 → p.Prime → p % 4 = 1 → 5 ≤ e → e % 4 = 1 → p.Coprime m →
    n = p ^ e * m ^ 2 → sigma 1 n ≠ k * n

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k hn1 hodd hk hω hk4 ⟨p, e, m, hp, hp4, he4, hcop, hnm⟩
  have hepos : 0 < e := by omega
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hepos) with he1 | hge
  · have : e = 1 := by omega
    subst this
    rw [pow_one] at hnm
    exact h1 n k p m hn1 hodd hk hω hk4 hp hp4 hcop hnm
  · have : 5 ≤ e := by omega
    exact h2 n k p e m hn1 hodd hk hω hk4 hp hp4 this he4 hcop hnm

end OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H2_R1
