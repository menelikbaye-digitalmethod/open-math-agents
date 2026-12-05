import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2

/-!
# Modulo-3 progression balance and 4-AP-free block density reduction for sparse 4-AP-free sets

Raising `A` to `A ≥ 4` (with `B ≥ 1`) forces `exp (A * log (4N / |S|)^B) > exp 4 > 48`, which
unconditionally yields `48 ≤ N` and ensures that all three modulo-3 progressions
(`0 + 3j`, `1 + 3j`, `2 + 3j`) satisfy the length bound `N / exp(...) ≤ (N - 2) / 3 ≤ M`.
Combined with the block-partition upper bound `4 * |S| ≤ 3 * (N + 3)` for 4-AP-free sets (`H2`)
and the modulo-3 containment and covering estimate (`H3`), any set with a `(1 + c0)` density
excess on a residue class modulo 3 immediately closes the density-increment step, leaving
only the modulo-3-balanced regime (`H4`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2

/-- Real-analytic threshold for `A ≥ 4`, `B ≥ 1`: forces `48 ≤ N` and length bound for `d = 3`. -/
def H1 : Prop :=
  ∀ (N s : ℕ) (A B : ℝ), 4 ≤ A → 1 ≤ B → 0 < s → s ≤ N →
    Real.exp (A * Real.log (4 * (N : ℝ) / (s : ℝ)) ^ B) ≤ (N : ℝ) →
    48 ≤ N ∧
      (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (s : ℝ)) ^ B) ≤ (((N - 2) / 3 : ℕ) : ℝ)

/-- Elementary block-partition upper bound for 4-AP-free subsets of `[1, N]`. -/
def H2 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree 4 → 4 * S.card ≤ 3 * (N + 3)

/-- Containment and residue-class covering bound for the three modulo-3 progressions in `[1, N]`. -/
def H3 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 6 ≤ N → S ⊆ Finset.Icc 1 N →
    (∀ r ∈ ({0, 1, 2} : Finset ℕ), ∀ j ∈ Finset.Icc 1 ((N - r) / 3),
      r + 3 * j ∈ Finset.Icc 1 N) ∧
    S.card ≤ ((Finset.Icc 1 (N / 3)).filter (fun j => 0 + 3 * j ∈ S)).card +
      ((Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card +
      ((Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card + 2

/-- Sparse 4-AP-free density increment restricted to `48 ≤ N`, `4|S| ≤ 3(N+3)`, and mod-3 balance. -/
def H4 : Prop :=
  ∃ A B c0 : ℝ, 4 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 48 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → S.card ^ 2 < N →
      4 * S.card ≤ 3 * (N + 3) →
      S.card ≤ ((Finset.Icc 1 (N / 3)).filter (fun j => 0 + 3 * j ∈ S)).card +
        ((Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card +
        ((Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card + 2 →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => N / 2 + 1 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 (N / 2)).filter (fun j => 0 + 2 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 ((N - 1) / 2)).filter (fun j => 1 + 2 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 2 : ℕ) : ℝ) →
      (((Finset.Icc 1 (N / 3)).filter (fun j => 0 + 3 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 3 : ℕ) : ℝ) →
      (((Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 3 : ℕ) : ℝ) →
      (((Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 2) / 3 : ℕ) : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.H2 := by
  intro h1 h2 h3 h4
  rcases h4 with ⟨A, B, c0, hA, hB, hc0, hmain⟩
  refine ⟨A, B, c0, by linarith, hB, hc0, ?_⟩
  intro N S hN16 hSsub hfree hSpos hSsq hexp hb1 hb2 hb3 hb4
  have hSleN : S.card ≤ N := by simpa using Finset.card_le_card hSsub
  obtain ⟨hN48, hlen2⟩ := h1 N S.card A B hA hB hSpos hSleN hexp
  have hdens : 4 * S.card ≤ 3 * (N + 3) := h2 N S hSsub hfree
  obtain ⟨hcont, hcov⟩ := h3 N S (by omega) hSsub
  by_cases hm0 :
      (((Finset.Icc 1 (N / 3)).filter (fun j => 0 + 3 * j ∈ S)).card : ℝ) <
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * ((N / 3 : ℕ) : ℝ)
  · by_cases hm1 :
        (((Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card : ℝ) <
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 1) / 3 : ℕ) : ℝ)
    · by_cases hm2 :
          (((Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card : ℝ) <
            (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (((N - 2) / 3 : ℕ) : ℝ)
      · exact hmain N S hN48 hSsub hfree hSpos hSsq hdens hcov hexp hb1 hb2 hb3 hb4 hm0 hm1 hm2
      · refine ⟨2, 3, (N - 2) / 3, by omega, by omega, hcont 2 (by simp), hlen2, le_of_not_gt hm2⟩
    · have hle1 : (((N - 2) / 3 : ℕ) : ℝ) ≤ (((N - 1) / 3 : ℕ) : ℝ) := by
        exact_mod_cast (show (N - 2) / 3 ≤ (N - 1) / 3 by omega)
      refine ⟨1, 3, (N - 1) / 3, by omega, by omega, hcont 1 (by simp), hlen2.trans hle1, le_of_not_gt hm1⟩
  · have hle0 : (((N - 2) / 3 : ℕ) : ℝ) ≤ ((N / 3 : ℕ) : ℝ) := by
      exact_mod_cast (show (N - 2) / 3 ≤ N / 3 by omega)
    refine ⟨0, 3, N / 3, by omega, by omega, hcont 0 (by simp), hlen2.trans hle0, le_of_not_gt hm0⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2
