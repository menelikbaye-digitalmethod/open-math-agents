import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2

/-!
# Small primes via `n ≡ -1` modulo a high prime power (`R1.H2.R3.H2.R1.H2.R2.H3.R1.H2.R2.H2.R1`)

The step asks for `n > k` such that, for primes `p ≤ k`, the total valuation `∑_{i ≤ k} v_p (n - i)` is at
most the number of base-`p` carries of `n + n`, and for primes `p > k` each `v_p (n - i)` is.

`H1` (Kummer, elementary): if `p ^ L ∣ n + 1` then the lowest `L` base-`p` digits of `n` are `p - 1`, so every
position `1 ≤ j ≤ L` is a carry and there are at least `L` carries.

`H2` keeps only the large-prime condition and asks instead that `p ^ ((k+1)^2) ∣ n + 1` for every prime `p ≤ k`.

`main` does the small-prime part: if `p ^ ((k+1)^2) ∣ n + 1` then `v_p (n - i) ≤ k` for each `i ≤ k`
(otherwise `p ^ (k+1)` would divide `(n + 1) - (n - i) = i + 1 ≤ k + 1 < p ^ (k+1)`), so the sum is at most
`(k+1)^2`, hence `p ^ sum ∣ n + 1`, and `H1` bounds the sum by the carry count.
-/

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R1.H2.R2.H2.R1 of step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R1.H2.R2.H2
-- Credit: @idyllize

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1

open Finset

/-- If `p ^ L ∣ n + 1`, adding `n + n` in base `p` carries at least `L` times. -/
def H1 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- The step with the small-prime condition replaced by `n ≡ -1 (mod p ^ ((k+1)^2))` for primes `p ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → p ^ ((k + 1) * (k + 1)) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → padicValNat p (n - i) ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hn, hsmall, hlarge⟩ := h2 k hk
  refine ⟨n, hn, ?_, hlarge⟩
  intro p hp hpk
  have hdiv := hsmall p hp hpk
  have hv : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_contra hlt
    push_neg at hlt
    have hA : p ^ (k + 1) ∣ n - i :=
      (pow_dvd_pow p (Nat.succ_le_of_lt hlt)).trans pow_padicValNat_dvd
    have hB : p ^ (k + 1) ∣ n + 1 := (pow_dvd_pow p (by nlinarith)).trans hdiv
    have hC : p ^ (k + 1) ∣ i + 1 := by
      have h := Nat.dvd_sub hB hA
      rwa [show n + 1 - (n - i) = i + 1 by omega] at h
    have hD : i + 1 < p ^ (k + 1) :=
      calc i + 1 ≤ k + 1 := by omega
        _ < 2 ^ (k + 1) := Nat.lt_two_pow_self
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le _
    exact absurd (Nat.le_of_dvd (by omega) hC) (by omega)
  have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ (k + 1) * (k + 1) :=
    calc ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ ∑ _i ∈ Finset.range (k + 1), k :=
          Finset.sum_le_sum hv
      _ = (k + 1) * k := by simp
      _ ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
  exact h1 p n _ hp (by omega) ((pow_dvd_pow p hsum).trans hdiv)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1
