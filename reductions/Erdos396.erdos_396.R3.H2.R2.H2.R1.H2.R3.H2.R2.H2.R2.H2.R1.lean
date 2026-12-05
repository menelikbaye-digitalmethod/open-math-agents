import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2

-- Reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R2.H2.R2.H2.R1 of step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R2.H2.R2.H2
-- Credit: @idyllize

/-!
Small/large prime split. Choose `n` with `(k+1)!^2 ∣ n + 1`.

`H1` (small primes, elementary): for `p ≤ k + 1`, `n ≡ -1 (mod p^e)` with `e = 2 v_p((k+1)!)`, so
`v_p(n - i) = v_p(i + 1)` for `i ≤ k`, the falling factorial has valuation `v_p((k+1)!)`, and the
positions `j = 1, ..., e` are all carry positions (`n % p^j = p^j - 1`).

`H2` (large primes): arbitrarily large `k` and some `n > k` with `(k+1)!^2 ∣ n + 1` satisfying the
carry bound for every factor `n - i` at every prime `p > k + 1` dividing it.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1

open Finset

/-- Small primes are handled by the divisibility `(k+1)!^2 ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → p ≤ k + 1 → k < n → (k + 1).factorial ^ 2 ∣ n + 1 →
    (Nat.descFactorial n (k + 1)).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Large primes, along `n` with `(k+1)!^2 ∣ n + 1`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hkn, hdiv, hbig⟩ := h2 K
  exact ⟨k, hK, n, hkn, fun p hp hpk => h1 p k n hp hpk hkn hdiv, hbig⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1
