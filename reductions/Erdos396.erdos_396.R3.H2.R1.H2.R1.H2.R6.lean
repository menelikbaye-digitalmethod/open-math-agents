import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1

-- Reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R6 of step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2

/-!
# Factorial-Square Elimination and Shifted-Quotient Digit Transfer for `R3.H2.R1.H2.R1.H2` (`R6`)

Reduces `OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1.H2` into three distinct number-theoretic parts:
1. `H1`: Factorial-square small-prime elimination (`((k + 1)!) ^ 2 ∣ n + 1` satisfies the prefix
   obligation for all `p ≤ k + 1` with `L p = padicValNat p (k + 1)! + 1`) together with the
   base-`p` upper-half digit-to-carry injection into `Finset.Ico 1 (2 * n + 1)`.
2. `H2`: Single-divisor window collapse and cofactor-to-endpoint upper-half digit shift for primes
   `p > k + 1`: bounding `padicValNat p (n - i)` by the upper-half base-`p` digits of `(n - i) / p`
   implies `∑ i ∈ range (k + 1), padicValNat p (n - i)` is bounded by the upper-half digits of `n`.
3. `H3`: Remaining cofinal cofactor upper-half digit core on `((k + 1)!) ^ 2 ∣ n + 1`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6

open Finset

/-- Factorial-square prefix elimination for `p ≤ k + 1` and base-`p` upper-half digit injection
into `Finset.Ico 1 (2 * n + 1)` carries. -/
def H1 : Prop :=
  (∀ k n : ℕ, k < n → (k + 1).factorial ^ 2 ∣ n + 1 →
    ∀ p : ℕ, p.Prime → p ≤ k + 1 →
      p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 ∧
      ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ padicValNat p (k + 1).factorial + 1) ∧
  (∀ p n : ℕ, p.Prime →
    ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

/-- Single-divisor window collapse and cofactor-to-endpoint upper-half digit shift for `p > k + 1`. -/
def H2 : Prop :=
  ∀ k n p : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.range (Nat.log p ((n - i) / p) + 1)).filter
          (fun r => p ≤ 2 * ((((n - i) / p) / p ^ r) % p))).card) →
    ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
      ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card

/-- Remaining cofinal cofactor-digit core on the factorial-square progression `((k + 1)!) ^ 2 ∣ n + 1`. -/
def H3 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.range (Nat.log p ((n - i) / p) + 1)).filter
          (fun r => p ≤ 2 * ((((n - i) / p) / p ^ r) % p))).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 K
  obtain ⟨k, hkK, n, hkn, hdiv, hlarge⟩ := h3 K
  refine ⟨k, hkK, k + 1, n, hkn, fun p => padicValNat p (k + 1).factorial + 1,
    h1.1 k n hkn hdiv, fun p hp hpk => ?_⟩
  exact (h2 k n p hp hkn hpk (hlarge p hp hpk)).trans (h1.2 p n hp)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6
