import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1.H2
-- Credit: @drdedge

/-!
# Linear sub-progression correlation reduction for quasipolynomial Gowers inverse (k >= 5)

Reduces the quasipolynomial Gowers `U^(k-1)` inverse-to-density-increment theorem (`H2` of
`R2.H1.R1.H2.R1`) to a linear correlation gain on a long arithmetic sub-progression (`H2`),
paired with a proved correlation-to-density-increment conversion lemma (`H1`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1

open Erdos142 Real

/-- Converting positive average excess of `(1_S - δ)` on a sub-progression into a multiplicative density increment. -/
def H1 : Prop :=
  ∀ (a d M : ℕ) (S : Finset ℕ) (δ η : ℝ), 1 ≤ M → 0 ≤ δ →
    (η * δ) * (M : ℝ) ≤ ∑ j ∈ Finset.Icc 1 M, ((if a + j * d ∈ S then (1 : ℝ) else 0) - δ) →
    δ * (1 + η) ≤ (((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).card : ℝ) / (M : ℝ)

/-- Quasipolynomial Gowers `U^(k-1)` inverse to sub-progression correlation for `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ K A B γ : ℝ, 1 ≤ K ∧ 1 ≤ A ∧ 0 ≤ B ∧ 0 < γ ∧
      ∀ (N p : ℕ) [NeZero p], p.Prime → k ≤ N → 2 * N < p → p ≤ 4 * N →
        ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → 0 < S.card →
          let δ : ℝ := (S.card : ℝ) / (N : ℝ)
          let g : ZMod p → ℝ := fun x =>
            (if x.val ∈ S then (1 : ℝ) else 0) -
              δ * (if 1 ≤ x.val ∧ x.val ≤ N then 1 else 0)
          (δ ^ k / (256 * (k : ℝ) ^ 2)) ^ (2 ^ (k - 1)) ≤
            (1 / (p : ℝ) ^ k) *
              ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
                ∏ ω : Fin (k - 1) → Bool,
                  g (x + ∑ j : Fin (k - 1), if ω j = true then h j else 0) →
          K * Real.log (3 / δ) ^ A + 1 ≤ Real.log (N : ℝ) →
          ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
            (∀ j ∈ Finset.Icc 1 M, a + j * d ∈ Finset.Icc 1 N) ∧
            (N : ℝ) * Real.exp (-K * Real.log (3 / δ) ^ A) ≤ (M : ℝ) ∧
            (γ / Real.log (3 / δ) ^ B * δ) * (M : ℝ) ≤
              ∑ j ∈ Finset.Icc 1 M, ((if a + j * d ∈ S then (1 : ℝ) else 0) - δ)

theorem prove_H1 : H1 := by
  intro a d M S δ η hM hδ hsum
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hcard_eq : (Finset.Icc 1 M).card = M := by simp
  have hsum_eq : ∑ j ∈ Finset.Icc 1 M, ((if a + j * d ∈ S then (1 : ℝ) else 0) - δ) =
      (((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).card : ℝ) - δ * (M : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, hcard_eq, nsmul_eq_mul]
    ring
  rw [hsum_eq] at hsum
  have hmul : δ * (1 + η) * (M : ℝ) ≤
      (((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).card : ℝ) := by
    linarith
  exact (le_div_iff₀ hMpos).mpr hmul

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨K, A, B, γ, hK, hA, hB, hγ, hcorr⟩ := h2 k hk
  refine ⟨K, A, B, γ, hK, hA, hB, hγ, ?_⟩
  intro N p _ hp hkN h2Np hp4N S hS hSpos δ g hg hlog
  obtain ⟨a, d, M, hd, hM, hsub, hlen, hsum⟩ := hcorr N p hp hkN h2Np hp4N S hS hSpos hg hlog
  refine ⟨a, d, M, hd, hM, hsub, hlen, ?_⟩
  exact h1 a d M S δ (γ / Real.log (3 / δ) ^ B) hM (by positivity) hsum

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1
