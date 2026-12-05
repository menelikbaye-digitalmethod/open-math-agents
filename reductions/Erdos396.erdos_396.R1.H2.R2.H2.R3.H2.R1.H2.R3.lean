import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1
import Mathlib

/-!
# Small primes through the window sum for `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2`

* `H1`: `v_p((k+1)!) + v_p(C(n, k+1)) = ∑_{i ≤ k} v_p(n - i)` (descending factorial).
* `H2`: Legendre: if `p ^ (k + 1) ∣ n + 1` the window sum is `v_p((k+1)!) ≤ k + 1`.
* `H3`: Kummer: `p ^ a ∣ n + 1` forces `a` carries in `n + n` base `p`.
* `H4` is the remaining core: `p ^ (k + 1) ∣ n + 1` for small `p` (a CRT condition), large primes
  unchanged.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3

open Finset

def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → k + 1 ≤ n →
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p =
      ∑ i ∈ range (k + 1), padicValNat p (n - i)

def H2 : Prop :=
  ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1

def H3 : Prop :=
  ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Remaining core. -/
def H4 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p ^ (n - i).factorization p))),
          ((2 * ((n - i) / p ^ (n - i).factorization p)) / p ^ j -
            2 * (((n - i) / p ^ (n - i).factorization p) / p ^ j)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 k hk
  obtain ⟨n, hkn, hsmall, hmid, hbig⟩ := h4 k hk
  refine ⟨n, hkn, fun p hp hpk => ?_, hmid, hbig⟩
  have hdv := hsmall p hp hpk
  rw [h1 p k n hp hkn]
  exact (h2 p k n hp (by omega) hdv).trans (h3 p (k + 1) n hp (by omega) hdv)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3
