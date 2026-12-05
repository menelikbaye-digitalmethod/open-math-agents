import OMAReductions.R_oeis_a281622_R1
import Mathlib

/-!
# Step `oeis-a281622.R1.H1`: local congruences for `σ(σ(n)) = 2n`
Put `s = σ(n)`. For a prime `p ∣ s` write `s = p^e m` with `p ∤ m`; then `σ(s) = σ(p^e) σ(m)` and
`σ(p^e) ≡ 1 (mod p)`, so `σ(s) = 2n` forces `σ(s / p^(v_p s)) ≡ 2n (mod p)` for every prime `p ∣ σ(n)`.
* `H1`: some prime `p ∣ σ(n)` violates this congruence;
* `H2`: every prime `p ∣ σ(n)` satisfies it (the open core).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a281622_R1_H1_R1

open ArithmeticFunction

/-- Some prime fails the local congruence. -/
def H1 : Prop :=
  ∀ n p : ℕ, Odd n → p.Prime → p ∣ sigma 1 n →
    sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p ≠ (2 * n) % p →
    sigma 1 (sigma 1 n) ≠ 2 * n

/-- Every prime satisfies the local congruence (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n →
    (∀ p : ℕ, p.Prime → p ∣ sigma 1 n →
      sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p = (2 * n) % p) →
    sigma 1 (sigma 1 n) ≠ 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a281622_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ sigma 1 n ∧
      sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p ≠ (2 * n) % p
  · obtain ⟨p, hp, hps, hne⟩ := h
    exact h1 n p hn hp hps hne
  · push_neg at h
    exact h2 n hn h

end OMA.R_oeis_a281622_R1_H1_R1
