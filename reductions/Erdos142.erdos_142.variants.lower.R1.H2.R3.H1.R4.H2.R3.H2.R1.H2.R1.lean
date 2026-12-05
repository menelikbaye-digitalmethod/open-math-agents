import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R3.H2.R1.H2.R1
-- Credit: @muhuuh

/-!
# Halves and parity classes close the unbalanced tight-spanning case (k ≥ 5)

The target `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1.H2` asks for a
single-step density increment for tightly spanning `k`-AP-free sets `S ⊆ [1, N]`
(`k ≥ 5`, `2 k² ≤ N`, `1 ∈ S`, `N ∈ S`).

`main` closes every instance in which one of four explicit progressions carries a `(1 + c0)`
density excess: the two interval halves (`d = 1`, `M = N / 2`, starting at `0` and at `N / 2`)
and the two parity classes (`d = 2`, `M = N / 2` from `0` and `M = (N - 1) / 2` from `1`).
These progressions lie in `[1, N]`, and since `N ≥ 2 k² ≥ 50` their lengths beat the scale
`N / exp (A * log (4N/|S|)^B)` by the elementary bound `H1`.

1. `H1`: for `1 ≤ A`, `1 ≤ B` and nonempty `S ⊆ [1, N]` with `4 ≤ N`, we have
   `log (4N/|S|) ≥ log 4 > 1`, so `exp (A * log (4N/|S|)^B) ≥ 4` and
   `N / exp (A * log (4N/|S|)^B) ≤ (N - 1) / 2`.
2. `H2`: the density increment for tightly spanning sets that are balanced on both halves and
   on both parity classes.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1_H2_R1

/-- Scale bound: the quasi-polynomial scale is below `(N - 1) / 2` once `4 ≤ N`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (A B : ℝ), 1 ≤ A → 1 ≤ B → S ⊆ Finset.Icc 1 N → 0 < S.card →
    4 ≤ N →
    (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤
      (((N - 1) / 2 : ℕ) : ℝ)

/-- Density increment for tightly spanning `k`-AP-free sets (`k ≥ 5`) that are balanced on both
interval halves and both parity classes. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N →
        1 ∈ S → N ∈ S → (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
        (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
        (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
        (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1.H2 := by
  intro hscale hcore k hk
  obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := hcore k hk
  refine ⟨A, B, c0, hA, hB, hc0, ?_⟩
  intro N S hN hS h1 hNS hfree hpos hdens hexp
  have hk2 : 25 ≤ k ^ 2 := by nlinarith
  have hN50 : 50 ≤ N := by linarith
  have hlen : (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤
      (((N - 1) / 2 : ℕ) : ℝ) := hscale N S A B hA hB hS hpos (by omega)
  have hhalf : (((N - 1) / 2 : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_le_div_right (Nat.sub_le N 1)
  have hlen2 : (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤
      ((N / 2 : ℕ) : ℝ) := hlen.trans hhalf
  -- First half `[1, N / 2]`.
  by_cases e1 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ)
  · refine ⟨0, 1, N / 2, by norm_num, by omega, ?_, hlen2, e1⟩
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  -- Second half `[N / 2 + 1, 2 * (N / 2)]`.
  by_cases e2 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ)
  · refine ⟨N / 2, 1, N / 2, by norm_num, by omega, ?_, hlen2, e2⟩
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  -- Even numbers `2, 4, …, 2 * (N / 2)`.
  by_cases e3 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ)
  · refine ⟨0, 2, N / 2, by norm_num, by omega, ?_, hlen2, e3⟩
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  -- Odd numbers `3, 5, …, 1 + 2 * ((N - 1) / 2)`.
  by_cases e4 : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) ≤
      (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ)
  · refine ⟨1, 2, (N - 1) / 2, by norm_num, by omega, ?_, hlen, e4⟩
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  exact hstep N S hN hS h1 hNS hfree hpos hdens hexp
    (not_le.mp e1) (not_le.mp e2) (not_le.mp e3) (not_le.mp e4)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1_H2_R1
