import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1
import Mathlib

/-!
# Small primes by congruence, large primes term by term, for `Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2`

Take `B = k + 1` and `L p = k + 1`.
* `H1` (Legendre): if `p ^ (k + 1) ∣ n + 1` then `∑_{i ≤ k} v_p(n - i) = v_p((k + 1)!) ≤ k + 1`.
* `H2` (window): a prime `p > k + 1` divides at most one of `n - k, …, n`, so a per-term bound
  bounds the window sum.
* `H3` is the remaining core: `p ^ (k + 1) ∣ n + 1` for small `p` (CRT) and the per-term carry
  bound for large `p`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3

open Finset

/-- Legendre bound for the window below `n + 1` when `p ^ (k + 1) ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1

/-- A prime above the window length divides at most one window term. -/
def H2 : Prop :=
  ∀ p k n B : ℕ, p.Prime → k + 1 < p → k < n → (∀ i ≤ k, padicValNat p (n - i) ≤ B) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ B

/-- Remaining core. -/
def H3 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 h3 K
  obtain ⟨k, hK, n, hkn, hs, hl⟩ := h3 K
  exact ⟨k, hK, k + 1, n, hkn, fun _ => k + 1,
    fun p hp hpB => ⟨hs p hp hpB, h1 p k n hp hkn (hs p hp hpB)⟩,
    fun p hp hBp => h2 p k n _ hp hBp hkn (hl p hp hBp)⟩

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3
