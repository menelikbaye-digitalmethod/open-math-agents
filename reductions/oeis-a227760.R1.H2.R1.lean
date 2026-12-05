import OMAReductions.R_oeis_a227760_R1
import Mathlib

/-!
# Step `oeis-a227760.R1.H2`: local congruences for `σ(σ(n)) = σ(n) + n`

Put `s = σ(n)` and suppose `σ(s) = s + n`. For a prime `p ∣ s` write `s = p^e · m` with `p ∤ m`.
Then `σ(s) = σ(p^e) σ(m)` with `σ(p^e) ≡ 1 (mod p)`, so `σ(m) ≡ σ(s) = s + n ≡ n (mod p)`.
Hence `σ(s / p^{v_p(s)}) ≡ n (mod p)` for every prime `p ∣ σ(n)`.

* `H1`: some prime `p ∣ σ(n)` has `σ(σ(n) / p^{v_p(σ(n))}) ≢ n (mod p)`, contradicting this.
* `H2`: every prime `p ∣ σ(n)` satisfies the congruence (the open core).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a227760_R1_H2_R1

open ArithmeticFunction

/-- Some prime factor of `σ(n)` fails the local congruence. -/
def H1 : Prop :=
  ∀ n p : ℕ, 0 < n → ¬ n.Prime → p.Prime → p ∣ sigma 1 n →
    sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p ≠ n % p →
    sigma 1 (sigma 1 n) ≠ sigma 1 n + n

/-- Every prime factor of `σ(n)` satisfies the local congruence (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → p ∣ sigma 1 n →
      sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p = n % p) →
    sigma 1 (sigma 1 n) ≠ sigma 1 n + n

theorem main : H1 → H2 → OMA.R_oeis_a227760_R1.H2 := by
  intro h1 h2 n hn hnp
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ sigma 1 n ∧
      sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p ≠ n % p
  · obtain ⟨p, hp, hps, hne⟩ := h
    exact h1 n p hn hnp hp hps hne
  · push_neg at h
    exact h2 n hn hnp h

end OMA.R_oeis_a227760_R1_H2_R1
