import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1
import Mathlib

/-!
# Small/large prime split for `Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2`

* `H1` (Legendre): if `p ^ (k + 1) ∣ n + 1` then `∑_{i ≤ k} v_p(n - i) = v_p((k + 1)!) ≤ k + 1`.
* `H2` (Kummer): `p ^ a ∣ n + 1` forces at least `a` carries in `n + n` base `p`.
* `H3` (window): a prime `p > k + 1` divides at most one of `n - k, …, n`, so the window sum is a
  single term.
* `H4` is the remaining core: `p ^ (k + 1) ∣ n + 1` for small `p` (CRT) and the per-term bound for
  large `p`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3

open Finset

/-- Legendre bound for the window below `n + 1` when `p ^ (k + 1) ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1

/-- Kummer: a prime-power divisor of `n + 1` is dominated by the carries of `n + n`. -/
def H2 : Prop :=
  ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- A prime above the window length divides at most one window term. -/
def H3 : Prop :=
  ∀ p k n B : ℕ, p.Prime → k + 1 < p → k < n → (∀ i ≤ k, padicValNat p (n - i) ≤ B) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ B

/-- Remaining core. -/
def H4 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4 K
  obtain ⟨k, hK, n, hkn, hsmall, hlarge⟩ := h4 K
  refine ⟨k, hK, n, hkn, ?_⟩
  intro p hp
  by_cases hpk : p ≤ k + 1
  · have hdv := hsmall p hp hpk
    exact (h1 p k n hp hkn hdv).trans (h2 p (k + 1) n hp (by omega) hdv)
  · exact h3 p k n _ hp (by omega) hkn (hlarge p hp (by omega))

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3
