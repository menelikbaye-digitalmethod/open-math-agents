import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R1
import Mathlib

-- Reduction Erdos1029.erdos_1029.R2.H1.R1.H2.R1 of step Erdos1029.erdos_1029.R2.H1.R1.H2
-- Credit: @alpofreely

/-!
# Stirling Binomial Bound and Uniform Per-Clique Probability Reduction for `R2.H1.R1.H2`

Reduces `Erdos1029.erdos_1029.R2.H1.R1.H2` (existence of a weighted graph ensemble on `2n`
vertices whose expected monochromatic `k`-clique count is at most `n`, for `k = 2t` and
`n = a * k * 2^t`) by separating out the analytic binomial estimate and linearity of expectation:

* `H1` (Stirling Binomial Upper Bound + Uniform Per-Clique Probability Aggregation, standalone
  provable theorem):
  (1) for all `M, k` with `1 ≤ k`, `M.choose k ≤ (e * M / k) ^ k`;
  (2) if every `k`-subset `S ⊆ Fin M` has monochromatic weight at most `p * ∑ ω, w ω` and
  `M.choose k * p ≤ B`, then the expected monochromatic `k`-clique weight is at most
  `B * ∑ ω, w ω`.
* `H2` (Super-Spencer Uniform Per-Clique Probability Ensemble):
  for every `a ≥ 1` and `K`, there exist `t ≥ max 1 K` (`k = 2t`, `n = a * k * 2^t`) and a
  weighted graph ensemble `(T, g, w)` on `Fin (2n)` where every `k`-subset has monochromatic
  probability at most `n / (2 * e * a * 2^t)^k`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1

open Finset SimpleGraph
open scoped BigOperators Classical

/-- Stirling Binomial Upper Bound and Uniform Per-Clique Probability Aggregation:
(1) `M.choose k ≤ (e * M / k)^k` for all `k ≥ 1`;
(2) uniform per-clique probability `p` with `M.choose k * p ≤ B` yields total expected
monochromatic `k`-clique weight at most `B * ∑ ω, w ω`. -/
def H1 : Prop :=
  (∀ M k : ℕ, 1 ≤ k →
    ((M.choose k : ℕ) : ℝ) ≤ (Real.exp 1 * (M : ℝ) / (k : ℝ)) ^ k) ∧
  (∀ (M k T : ℕ) (g : Fin T → SimpleGraph (Fin M)) (w : Fin T → ℝ) (p B : ℝ),
    (∀ ω, 0 ≤ w ω) → (0 < ∑ ω, w ω) →
    (∀ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin T =>
        (g ω).IsClique (S : Set (Fin M)) ∨ (g ω)ᶜ.IsClique (S : Set (Fin M))), w ω) ≤
        p * (∑ ω, w ω)) →
    ((M.choose k : ℕ) : ℝ) * p ≤ B →
    (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin T =>
        (g ω).IsClique (S : Set (Fin M)) ∨ (g ω)ᶜ.IsClique (S : Set (Fin M))), w ω) ≤
      B * (∑ ω, w ω))

/-- Super-Spencer Uniform Per-Clique Probability Ensemble:
for every `a ≥ 1` and `K`, there exist `t ≥ max 1 K` (`k = 2t`, `n = a * k * 2^t`) and a
weighted graph ensemble `(T, g, w)` on `Fin (2 * n)` such that every `k`-subset `S` has
monochromatic weight at most `(n / (2 * e * a * 2^t)^k) * ∑ ω, w ω`. -/
def H2 : Prop :=
  ∀ a K : ℕ, 1 ≤ a → ∃ t : ℕ, max 1 K ≤ t ∧
    let k := 2 * t
    let n := a * (k * 2 ^ t)
    ∃ (T : ℕ) (g : Fin T → SimpleGraph (Fin (2 * n))) (w : Fin T → ℝ),
      (∀ ω, 0 ≤ w ω) ∧ (0 < ∑ ω, w ω) ∧
      ∀ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k,
        (∑ ω ∈ Finset.univ.filter (fun ω : Fin T =>
          (g ω).IsClique (S : Set (Fin (2 * n))) ∨ (g ω)ᶜ.IsClique (S : Set (Fin (2 * n)))), w ω) ≤
          ((n : ℝ) / (2 * Real.exp 1 * (a : ℝ) * (2 : ℝ) ^ t) ^ k) * (∑ ω, w ω)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2_H1_R1.H2 := by
  rintro ⟨hStirling, hAgg⟩ hEns a K
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨max 1 K, le_max_right 1 K, ?_⟩
    dsimp only
    refine ⟨1, fun _ => ⊥, fun _ => 1, fun _ => by norm_num, by simp, ?_⟩
    have hempty : ((Finset.univ : Finset (Fin (2 * (0 * (2 * max 1 K * 2 ^ max 1 K))))).powersetCard
        (2 * max 1 K)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      have hcard : S.card = 2 * max 1 K := (Finset.mem_powersetCard.mp hS).2
      have hle : S.card ≤ 0 := by
        simpa using Finset.card_le_univ S
      omega
    rw [hempty, Finset.sum_empty]
    simp
  · obtain ⟨t, ht, T, g, w, hw, hpos, hprob⟩ := hEns a K ha
    refine ⟨t, le_trans (le_max_right 1 K) ht, T, g, w, hw, hpos, ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_left 1 K) ht
    let k := 2 * t
    let n := a * (k * 2 ^ t)
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hDpos : 0 < (2 * Real.exp 1 * (a : ℝ) * (2 : ℝ) ^ t) ^ k := by
      have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      positivity
    have hbase : Real.exp 1 * ((2 * n : ℕ) : ℝ) / (k : ℝ) =
        2 * Real.exp 1 * (a : ℝ) * (2 : ℝ) ^ t := by
      have hnR : ((2 * n : ℕ) : ℝ) = 2 * ((a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ t)) := by
        dsimp [n]
        push_cast
        ring
      rw [hnR]
      field_simp [hk0]
    have hch : (((2 * n).choose k : ℕ) : ℝ) ≤
        (2 * Real.exp 1 * (a : ℝ) * (2 : ℝ) ^ t) ^ k := by
      rw [← hbase]
      exact hStirling (2 * n) k hk1
    have hmul : (((2 * n).choose k : ℕ) : ℝ) *
        ((n : ℝ) / (2 * Real.exp 1 * (a : ℝ) * (2 : ℝ) ^ t) ^ k) ≤ (n : ℝ) := by
      have hratio_nonneg : 0 ≤ (n : ℝ) / (2 * Real.exp 1 * (a : ℝ) * (2 : ℝ) ^ t) ^ k :=
        div_nonneg (Nat.cast_nonneg n) hDpos.le
      calc
        (((2 * n).choose k : ℕ) : ℝ) *
            ((n : ℝ) / (2 * Real.exp 1 * (a : ℝ) * (2 : ℝ) ^ t) ^ k)
            ≤ (2 * Real.exp 1 * (a : ℝ) * (2 : ℝ) ^ t) ^ k *
              ((n : ℝ) / (2 * Real.exp 1 * (a : ℝ) * (2 : ℝ) ^ t) ^ k) :=
              mul_le_mul_of_nonneg_right hch hratio_nonneg
        _ = (n : ℝ) := mul_div_cancel₀ (n : ℝ) hDpos.ne'
    exact hAgg (2 * n) k T g w
      ((n : ℝ) / (2 * Real.exp 1 * (a : ℝ) * (2 : ℝ) ^ t) ^ k) (n : ℝ)
      hw hpos hprob hmul

end OMA.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1
