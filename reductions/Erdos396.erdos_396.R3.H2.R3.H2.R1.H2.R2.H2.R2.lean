import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2
import Mathlib

/-!
# Legendre, Kummer and window lemmas for `Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2`

* `H1`: Legendre: if `p ^ (k + 1) ∣ n + 1` then `∑_{i ≤ k} v_p(n - i) = v_p((k + 1)!) ≤ k + 1`.
* `H2`: Kummer: `p ^ a ∣ n + 1` forces `a ≤ v_p(C(2n, n))` (the low `a` digits of `n` are `p - 1`).
* `H3`: a prime `p > k + 1` divides at most one window term, so a per-term bound bounds the window sum.
* `H4`: the remaining core: `p ^ (k + 1) ∣ n + 1` for small `p` (CRT) and the per-term bound for large `p`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2

open Finset

def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1

def H2 : Prop :=
  ∀ p a n : ℕ, p.Prime → p ^ a ∣ n + 1 → a ≤ (Nat.centralBinom n).factorization p

def H3 : Prop :=
  ∀ p k n B : ℕ, p.Prime → k + 1 < p → k < n → (∀ i ≤ k, padicValNat p (n - i) ≤ B) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ B

/-- Remaining core. -/
def H4 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ n → ∀ i ≤ k,
      padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨n, hkn, hsmall, hlarge⟩ := h4 k
  refine ⟨n, hkn, fun p hp hpn => ?_⟩
  by_cases hpk : p ≤ k + 1
  · have hdv := hsmall p hp hpk
    exact (h1 p k n hp hkn hdv).trans (h2 p (k + 1) n hp hdv)
  · exact h3 p k n _ hp (by omega) hkn (hlarge p hp (by omega) hpn)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R2
