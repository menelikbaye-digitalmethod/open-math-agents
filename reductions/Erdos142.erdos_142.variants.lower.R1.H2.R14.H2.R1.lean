import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14

/-!
# Dyadic-block and Finset formulation of witness scales for k >= 4

We decompose `R14.H2` into three clean, independent statements:
- `H1`: an elementary `Finset` characterization of `t * r k N ≤ N` via subsets of
  `Finset.Icc 1 N` avoiding positive-step arithmetic progressions of length `k`.
- `H2`: a purely analytic bound showing that `N ≤ exp (2 ^ (m * j))` with
  `(m + 1) * j ≤ i + m` forces `(log N) ^ c ≤ 2 ^ i` for `c > 1` and large `i`.
- `H3`: the combinatorial core at integer-exponent scales `2 ^ (m * j)` and
  dyadic density `2 ^ ((m + 1) * j)`, removing `sSup`, `IsAPOfLengthFree`, `log`,
  and real `rpow` exponents from the open problem.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1

open Erdos142 Filter Real

/-- Bounding `t * r k N ≤ N` reduces to bounding `t * S.card ≤ N` for finite subsets
`S ⊆ Finset.Icc 1 N` containing no positive-step `k`-term arithmetic progression. -/
def H1 : Prop :=
  ∀ k N t : ℕ, 1 < k →
    (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ S) → t * S.card ≤ N) →
    t * r k N ≤ N

/-- Purely analytic scale translation: for each positive integer `m`, there is `c > 1`
such that for all large `i`, any `N > 0` with `N ≤ exp (2 ^ (m * j))` and
`i ≤ (m + 1) * j ≤ i + m` satisfies `(log N) ^ c ≤ 2 ^ i`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ c : ℝ, 1 < c ∧ ∀ᶠ i : ℕ in atTop,
    ∀ j N : ℕ, 0 < N → i ≤ (m + 1) * j → (m + 1) * j ≤ i + m →
      (N : ℝ) ≤ Real.exp ((2 : ℝ) ^ (m * j)) →
      Real.log (N : ℝ) ^ c ≤ (2 : ℝ) ^ i

/-- Witness scales with integer-exponent thresholds `exp (2 ^ (m * j))` and `Finset`
arithmetic-progression-free density bounds at level `2 ^ ((m + 1) * j)`. -/
def H3 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ m : ℕ, 0 < m ∧ ∀ᶠ j : ℕ in atTop,
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((2 : ℝ) ^ (m * j)) ∧
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ t < k, a + t * d ∈ S) →
        2 ^ ((m + 1) * j) * S.card ≤ N

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14.H2 := by
  intro hFin hAna hCore k hk
  obtain ⟨m, hm, hjEv⟩ := hCore k hk
  obtain ⟨j0, hj0⟩ := eventually_atTop.mp hjEv
  obtain ⟨c, hc, hiEv⟩ := hAna m hm
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp hiEv
  refine ⟨c, hc, eventually_atTop.mpr ⟨max i0 ((m + 1) * j0), fun i hi => ?_⟩⟩
  let j := (i + m) / (m + 1)
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  have hjUpp : (m + 1) * j ≤ i + m := Nat.mul_div_le (i + m) (m + 1)
  have hjLow : i ≤ (m + 1) * j := by
    have hlt : i + m < (m + 1) * j + (m + 1) := by
      rw [← mul_add_one]
      exact Nat.lt_mul_div_succ (i + m) hm1
    omega
  have hj0le : j0 ≤ j := by
    have hmul : (m + 1) * j0 ≤ (m + 1) * j :=
      le_trans (le_trans (le_max_right i0 ((m + 1) * j0)) hi) hjLow
    exact Nat.le_of_mul_le_mul_left hmul hm1
  obtain ⟨N, hNpos, hNexp, hNcard⟩ := hj0 j hj0le
  have hrN : 2 ^ ((m + 1) * j) * r k N ≤ N := hFin k N (2 ^ ((m + 1) * j)) (by omega) hNcard
  have hpow : 2 ^ i ≤ 2 ^ ((m + 1) * j) := Nat.pow_le_pow_right (by decide) hjLow
  have hrNi : 2 ^ i * r k N ≤ N := le_trans (Nat.mul_le_mul_right (r k N) hpow) hrN
  have hlog : Real.log (N : ℝ) ^ c ≤ (2 : ℝ) ^ i :=
    hi0 i (le_trans (le_max_left i0 ((m + 1) * j0)) hi) j N hNpos hjLow hjUpp hNexp
  exact ⟨N, hNpos, hlog, hrNi⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1
