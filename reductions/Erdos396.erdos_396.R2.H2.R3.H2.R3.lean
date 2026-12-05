import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3

/-!
# Kummer Digit-Sum Subadditivity Reduction for Erdős 396 (`R2.H2.R3.H2.R3`)

By Legendre's identity `(p - 1) * ∑_{j ≥ 1} ⌊m / p ^ j⌋ + s_p(m) = m`, where
`s_p(m) = (Nat.digits p m).sum` is the base-`p` digit sum, the doubling defect
`2 * s_p(n) - s_p(2 * n)` equals `(p - 1) * ∑_{j ≥ 1} (⌊2 * n / p ^ j⌋ - 2 * ⌊n / p ^ j⌋)`.
When the bottom digit satisfies `2 * (n % p) < p`, the `j = 1` term vanishes, so strict
digit-sum subadditivity `s_p(2 * n) < 2 * s_p(n)` holds if and only if `p ^ 2 ≤ 2 * n` and
some higher scale `j ≥ 2` satisfies `2 * (n / p ^ j) < (2 * n) / p ^ j`.

We split `OMA.R_Erdos396_erdos_396_R2_H2_R3.H2` into:
1. `H1` (Kummer base-`p` digit-sum equivalence): for any prime `p` and `n : ℕ` with
   `2 * (n % p) < p`, `(Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum` is equivalent to
   `p ^ 2 ≤ 2 * n` and `∃ j ≥ 2, 2 * (n / p ^ j) < (2 * n) / p ^ j`.
2. `H2` (Digit-sum subadditivity sieve): the equivalent sieve condition phrased directly via
   `(Nat.digits p (2 * (M * (t + 1) - 1))).sum < 2 * (Nat.digits p (M * (t + 1) - 1)).sum`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3

open Finset

/-- Kummer base-`p` digit-sum characterization of higher-scale Legendre quotient jumps. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 2 * (n % p) < p →
    ((Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum ↔
      p ^ 2 ≤ 2 * n ∧ ∃ j : ℕ, 2 ≤ j ∧ 2 * (n / p ^ j) < (2 * n) / p ^ j)

/-- Digit-sum subadditivity sieve reformulation of `OMA.R_Erdos396_erdos_396_R2_H2_R3.H2`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (Nat.digits p (2 * (M * (t + 1) - 1))).sum <
          2 * (Nat.digits p (M * (t + 1) - 1)).sum

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, hBM⟩ := h2 k
  refine ⟨B, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hBM M hkM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hdvd => ?_⟩
  have hMt : i ≤ M * (t + 1) - 1 := by
    have h1M : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    omega
  have hmod : (M * (t + 1) - 1) % p = i := by
    rcases hdvd with ⟨q, hq⟩
    have hn : M * (t + 1) - 1 = p * q + i := by omega
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsmall : 2 * ((M * (t + 1) - 1) % p) < p := by omega
  exact (h1 (M * (t + 1) - 1) p hp hsmall).mp (hG t ht p hp hBp i hik hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3
