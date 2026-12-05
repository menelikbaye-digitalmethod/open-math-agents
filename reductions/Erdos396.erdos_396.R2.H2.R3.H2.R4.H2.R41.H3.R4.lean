import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41
import Mathlib

/-!
# Kummer Divisibility & Telescoping Depth-1 Band Budget (`R3`) for `Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H3`

We instantiate the digit-sieve depth at `R p := 1` and replace both the prime-band sum and
the higher-scale jump predicate by cleaner analytic forms:
1. (`H1`) Kummer higher-scale jump criterion: when `p` is prime, `2 * i < p`, `i ≤ n`,
   `p ∣ n - i`, and `p ∣ n.centralBinom`, there exists `j ≥ 2` with
   `2 * (n / p ^ j) < (2 * n) / p ^ j`.
2. (`H2`) Telescoping depth-1 prime-band bound: for `1 ≤ B` and any `Y, T`,
   `∑ p ∈ (Ioc B Y).filter Nat.Prime, (T / p ^ 2 + 1) * ((p + 1) / 2) ≤ ((Y + 1) / 2) * (T / B + (Y - B))`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4

open Finset

/-- Kummer higher-scale jump: if `p ∣ n - i`, `2 * i < p`, and `p ∣ C(2n, n)`, then
a Legendre quotient jump occurs at some scale `j ≥ 2`. -/
def H1 : Prop :=
  ∀ p n i : ℕ, p.Prime → 2 * i < p → i ≤ n → p ∣ n - i → p ∣ n.centralBinom →
    ∃ j : ℕ, 2 ≤ j ∧ 2 * (n / p ^ j) < (2 * n) / p ^ j

/-- Telescoping depth-1 prime-band bound on `(B, Y]`. -/
def H2 : Prop :=
  ∀ B Y T : ℕ, 1 ≤ B →
    ∑ p ∈ (Ioc B Y).filter Nat.Prime, (T / p ^ 2 + 1) * ((p + 1) / 2) ≤
      ((Y + 1) / 2) * (T / B + (Y - B))

/-- Open core: closed-form depth-1 digit-sieve budget with central-binomial divisibility
at large primes `p > max B Y`. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T Y : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) +
          (k + 1) * (((Y + 1) / 2) * (T / B + (Y - B))) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → Y < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ∣ (M * (t + 1) - 1).centralBinom

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41.H3 := by
  intro h1 h2 h3 k
  obtain ⟨B, hkB, hM_all⟩ := h3 k
  refine ⟨B, hkB, fun M hM hMsmooth => ?_⟩
  obtain ⟨T, Y, G, hGT, hcard, hcb⟩ := hM_all M hM hMsmooth
  refine ⟨T, Y, fun _ => 1, G, hGT, ?_, ?_⟩
  · have hband := h2 B Y T (by omega)
    have hmul : (k + 1) * ∑ p ∈ (Ioc B Y).filter Nat.Prime,
        (T / p ^ (1 + 1) + 1) * ((p + 1) / 2) ^ 1 ≤
        (k + 1) * (((Y + 1) / 2) * (T / B + (Y - B))) := by
      apply Nat.mul_le_mul_left
      simpa only [pow_one] using hband
    dsimp only
    omega
  · intro t htG p hp hpB hpY i hik hpdvd
    have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    exact h1 p (M * (t + 1) - 1) i hp (by omega) (by omega) hpdvd
      (hcb t htG p hp hpB hpY i hik hpdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4
