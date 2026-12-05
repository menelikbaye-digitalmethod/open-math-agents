import OMAReductions.R_oeis_a191363_R1_H1_R1
import Mathlib
/-!
# A191363, step `oeis-a191363.R1.H1.R1.H1` (`u ≡ 1 (mod 4)`, not a square): a local congruence
Write `n = p^e m` with `p ∤ m` for a prime `p ∣ n`. Since `σ` is multiplicative and
`σ(p^e) = 1 + p + ⋯ + p^e ≡ 1 (mod p)`, `σ(n) ≡ σ(m) (mod p)`; and `σ(u) + 2 = 2u` with `p ∣ n` forces
`σ(m) + 2 ≡ 0 (mod p)`.
* `H1`: some prime `p ∣ n` fails this congruence (proved);
* `H2`: every prime `p ∣ n` satisfies it (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a191363_R1_H1_R1_H1_R1

open ArithmeticFunction

/-- Some prime factor fails the local congruence. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 < n → Odd n → (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ n = q ^ f) → n % 4 = 1 → ¬ IsSquare n →
    p.Prime → p ∣ n → (sigma 1 (n / p ^ n.factorization p) + 2) % p ≠ 0 →
    sigma 1 n + 2 ≠ 2 * n

/-- Every prime factor satisfies the local congruence. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ n = q ^ f) → n % 4 = 1 → ¬ IsSquare n →
    (∀ p : ℕ, p.Prime → p ∣ n → (sigma 1 (n / p ^ n.factorization p) + 2) % p = 0) →
    sigma 1 n + 2 ≠ 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R1.H1 := by
  intro h1 h2 n c0 c1 c2 c3 c4
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (sigma 1 (n / p ^ n.factorization p) + 2) % p ≠ 0
  · obtain ⟨p, hp, hpn, hne⟩ := h
    exact h1 n p c0 c1 c2 c3 c4 hp hpn hne
  · push_neg at h
    exact h2 n c0 c1 c2 c3 c4 h

end OMA.R_oeis_a191363_R1_H1_R1_H1_R1
