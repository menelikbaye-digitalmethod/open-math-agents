import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2 of step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3
-- Credit: @aribradshaw
-- Four-point lines of slope 2 and of slope 1/2 are packed by disjointness.
-- The remaining lines keep the same incidence bound.

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - 2 * p 0 = q 1 - 2 * q 0) →
    A.card ≤ S.card / 4

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - 2 * p 1 = q 0 - 2 * q 1) →
    A.card ≤ S.card / 4

def H3 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
        (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ d) →
        (∀ p ∈ S, ∃ G ∈ C, eval (fun i => p i) G = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (∀ G ∈ C, ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) G ≠ 0) ∧
            (∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
            ¬ (∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - 2 * p 0 = q 1 - 2 * q 0) ∧
            ¬ (∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - 2 * p 1 = q 0 - 2 * q 1)) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1.H3 := by
  intro h1 h2 h3
  intro d ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨N, hN⟩ := h3 d (ε / 2) hε2
  refine ⟨max N (max 1 (Nat.ceil (1 / ε))), ?_⟩
  intro n hn S hSn h5 C hC hdeg hcover A hA
  have hNle : N ≤ n := (le_max_left _ _).trans hn
  have h1le : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hceil : Nat.ceil (1 / ε) ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let A2 := A.filter (fun L =>
    ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - 2 * p 0 = q 1 - 2 * q 0)
  let Ah := A.filter (fun L =>
    ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - 2 * p 1 = q 0 - 2 * q 1)
  let Ar := A.filter (fun L =>
    ¬ (∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - 2 * p 0 = q 1 - 2 * q 0) ∧
    ¬ (∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - 2 * p 1 = q 0 - 2 * q 1))
  have hA2 : ∀ L ∈ A2, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - 2 * p 0 = q 1 - 2 * q 0 := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    exact ⟨(hA L hLA).1, (Finset.mem_filter.mp hL).2⟩
  have hAh : ∀ L ∈ Ah, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - 2 * p 1 = q 0 - 2 * q 1 := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    exact ⟨(hA L hLA).1, (Finset.mem_filter.mp hL).2⟩
  have hc2 : A2.card ≤ n / 4 := (h1 S A2 hA2).trans (Nat.div_le_div_right hSn)
  have hch : Ah.card ≤ n / 4 := (h2 S Ah hAh).trans (Nat.div_le_div_right hSn)
  have hc2n : A2.card * 4 ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left 4 hc2).trans (Nat.mul_div_le n 4)
  have hchn : Ah.card * 4 ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left 4 hch).trans (Nat.mul_div_le n 4)
  have hc2r : (A2.card : ℝ) ≤ (n : ℝ) / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast hc2n
  have hchr : (Ah.card : ℝ) ≤ (n : ℝ) / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast hchn
  have hsub : A ⊆ A2 ∪ Ah ∪ Ar := by
    intro L hL
    by_cases htwo : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - 2 * p 0 = q 1 - 2 * q 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, htwo⟩))
    by_cases hhalf : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - 2 * p 1 = q 0 - 2 * q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hhalf⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, htwo, hhalf⟩)
  have hcard : A.card ≤ A2.card + Ah.card + Ar.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le A2 Ah) _))
  have hArr : (Ar.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    refine hN n hNle S hSn h5 C hC hdeg hcover Ar ?_
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    obtain ⟨h4, hG, hxy⟩ := hA L hLA
    exact ⟨h4, hG, hxy, (Finset.mem_filter.mp hL).2.1, (Finset.mem_filter.mp hL).2.2⟩
  have hhalf : (n : ℝ) / 2 ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    have hge : 1 / ε ≤ (n : ℝ) := (Nat.ceil_le).1 hceil
    have hone : (1 : ℝ) ≤ n * ε := (div_le_iff₀ hε).1 hge
    have hnpos : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
    have hsq : (n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
      calc (n : ℝ) = n * 1 := by ring
        _ ≤ n * (n * ε) := mul_le_mul_of_nonneg_left hone hnpos
        _ = ε * n ^ 2 := by ring
    calc (n : ℝ) / 2 ≤ (ε * (n : ℝ) ^ 2) / 2 := by gcongr
      _ = (ε / 2) * (n : ℝ) ^ 2 := by ring
  calc (A.card : ℝ)
      ≤ (A2.card + Ah.card + Ar.card : ℕ) := by exact_mod_cast hcard
    _ = (A2.card : ℝ) + (Ah.card : ℝ) + (Ar.card : ℝ) := by simp [Nat.cast_add]
    _ ≤ (n : ℝ) / 4 + (n : ℝ) / 4 + (ε / 2) * (n : ℝ) ^ 2 := by
        gcongr
    _ = (n : ℝ) / 2 + (ε / 2) * (n : ℝ) ^ 2 := by ring
    _ ≤ (ε / 2) * (n : ℝ) ^ 2 + (ε / 2) * (n : ℝ) ^ 2 := by gcongr
    _ = ε * (n : ℝ) ^ 2 := by ring

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2
