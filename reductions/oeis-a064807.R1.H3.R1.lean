import OMAReductions.R_oeis_a064807_R1
import Mathlib

/-!
# Step `oeis-a064807.R1.H3`: local congruences for multiply-perfect `n`
If `n ∣ σ(n)` then `p ∣ σ(n)` for every prime `p ∣ n`. Writing `n = p^e m` with `p ∤ m`,
`σ(n) = σ(p^e) σ(m)` and `σ(p^e) ≡ 1 (mod p)`, so `p ∣ σ(n / p^(v_p n))`.
* `H1`: some prime `p ∣ n` has `p ∤ σ(n / p^(v_p n))` (then `n ∤ σ(n)`, so the claim holds vacuously);
* `H2`: every prime `p ∣ n` has `p ∣ σ(n / p^(v_p n))` (the open core).
-/
-- Credit: @dogaozden

namespace OMA.R_oeis_a064807_R1_H3_R1

open ArithmeticFunction

/-- Some prime fails the local congruence. -/
def H1 : Prop :=
  ∀ n p : ℕ, 0 < n → n ∣ ArithmeticFunction.sigma 1 n → (Odd n ∨ ArithmeticFunction.sigma 1 n ≠ 2 * n) →
    p.Prime → p ∣ n → ¬ p ∣ ArithmeticFunction.sigma 1 (n / p ^ n.factorization p) →
    (n % 9 = 5 → 5 ∣ n) ∧ (n % 9 = 7 → 7 ∣ n)

/-- Every prime satisfies the local congruence (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ∣ ArithmeticFunction.sigma 1 n → (Odd n ∨ ArithmeticFunction.sigma 1 n ≠ 2 * n) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∣ ArithmeticFunction.sigma 1 (n / p ^ n.factorization p)) →
    (n % 9 = 5 → 5 ∣ n) ∧ (n % 9 = 7 → 7 ∣ n)

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1.H3 := by
  intro h1 h2 n hn hd c1
  by_cases h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ∣ ArithmeticFunction.sigma 1 (n / p ^ n.factorization p)
  · obtain ⟨p, hp, hpn, hnd⟩ := h
    exact h1 n p hn hd c1 hp hpn hnd
  · push_neg at h
    exact h2 n hn hd c1 h

end OMA.R_oeis_a064807_R1_H3_R1
