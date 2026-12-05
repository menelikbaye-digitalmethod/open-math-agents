import OMAReductions.R_OeisA76495_conjecture_R2
import Mathlib

/-!
# A076495, step `OeisA76495.conjecture.R2.H4` (even, `4 ∣ n`, odd `σ(n)`): local congruences
If `σ(n) ≡ 5 (mod n)` then `σ(n) ≡ 5 (mod p)` for every prime `p ∣ n`. Writing `n = p^e m` with
`p ∤ m`, `σ(n) = σ(p^e) σ(m)` and `σ(p^e) ≡ 1 (mod p)`, so `σ(m) ≡ 5 (mod p)`.
* `H1`: some prime `p ∣ n` has `σ(n / p^(v_p n)) ≢ 5 (mod p)`, contradicting this;
* `H2`: every prime `p ∣ n` has `σ(n / p^(v_p n)) ≡ 5 (mod p)` (the open core).
-/
-- Credit: @dogaozden

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1

open ArithmeticFunction

/-- Some prime fails the local congruence. -/
def H1 : Prop :=
  ∀ n p : ℕ, Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →
    p.Prime → p ∣ n → sigma 1 (n / p ^ n.factorization p) % p ≠ 5 % p →
    sigma 1 n % n ≠ 5

/-- Every prime satisfies the local congruence (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → sigma 1 (n / p ^ n.factorization p) % p = 5 % p) →
    sigma 1 n % n ≠ 5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2.H4 := by
  intro h1 h2 n c1 c2 c3 c4
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ sigma 1 (n / p ^ n.factorization p) % p ≠ 5 % p
  · obtain ⟨p, hp, hpn, hne⟩ := h
    exact h1 n p c1 c2 c3 c4 hp hpn hne
  · push_neg at h
    exact h2 n c1 c2 c3 c4 h

end OMA.R_OeisA76495_conjecture_R2_H4_R1
