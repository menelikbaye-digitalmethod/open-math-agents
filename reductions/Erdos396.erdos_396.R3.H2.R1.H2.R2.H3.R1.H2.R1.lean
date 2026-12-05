import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1
import Mathlib

/-!
# Small primes via `n + 1 ≡ 0` for `Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2`

The small-prime clause asks for exponents `L p` with `p ^ L p ∣ n + 1` bounding the total valuation `v_p(n) + v_p(n - 1) + ⋯ + v_p(n - k)`.
Take `L p = k + 1` for every small `p`. `H1` (unconditional, Legendre plus a congruence): if
`p ^ (k + 1) ∣ n + 1` then `n - i ≡ -(i + 1) (mod p ^ (k + 1))`, so `v_p(n - i) = v_p(i + 1)` for
`i ≤ k`, and the total is `v_p((k + 1)!) ≤ k + 1`.

`H2` is the remaining core with the small primes reduced to the congruence `p ^ (k + 1) ∣ n + 1`
(satisfiable by CRT); the large-prime clauses are unchanged.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1

open Finset

/-- `p ^ (k + 1) ∣ n + 1` bounds the small-prime valuation of `n (n - 1) ⋯ (n - k)` by `k + 1`. -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1

/-- Remaining core: `n + 1` divisible by `p ^ (k + 1)` for all small `p`, large primes unchanged. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ n →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hs, hl⟩ := h2 k
  exact ⟨k + 1, n, hkn, fun _ => k + 1,
    fun p hp hpB => ⟨hs p hp hpB, h1 p k n hp hkn (hs p hp hpB)⟩, hl⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1
