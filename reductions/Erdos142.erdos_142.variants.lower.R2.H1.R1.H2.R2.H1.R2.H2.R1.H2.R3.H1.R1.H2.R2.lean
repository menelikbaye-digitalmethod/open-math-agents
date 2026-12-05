import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R2

open Finset Erdos142
open scoped BigOperators

def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 144 ∣ p.2)).card →
    ∃ a ∈ A, 11 ≤ ((Finset.Icc 1 N).filter
      (fun d => a + d ∈ A ∧ a + 2 * d ∈ A ∧ 144 ∣ d)).card

def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (r : Fin 12), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card →
    (∃ a₀ ∈ A, 11 ≤ ((Finset.Icc 1 N).filter
      (fun d => a₀ + d ∈ A ∧ a₀ + 2 * d ∈ A ∧ 144 ∣ d)).card) →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    (Erdos142.r 3 N) ^ 2 < N * A.card →
    4 * ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card <
      (A.filter (fun x => x % 12 = r.val)).card * A.card →
    40 * N < A.card ^ 2 →
    (∀ d ∈ Finset.Icc 1 N,
      A.card ^ 3 ≤ 4 * N * (A.filter (fun a => a + d ∈ A)).card ^ 2 →
      4 * (A.filter (fun a => a + d ∈ A)).card <
        (((A.filter (fun a => a + d ∈ A)) ×ˢ Finset.Icc 1 N).filter
          (fun p => p.1 + p.2 ∈ A.filter (fun a => a + d ∈ A) ∧
            p.1 + 2 * p.2 ∈ A.filter (fun a => a + d ∈ A) ∧ 12 ∣ p.2)).card) →
    (∀ d ∈ Finset.range (N+1),
      let U := A.filter (fun x => x+d ∈ A)
      let E := ((U ×ˢ Finset.Icc 1 N).filter
        (fun e => e.1 + e.2 ∈ U ∧ e.1 + 2*e.2 ∈ U ∧ 12 ∣ e.2))
      (N:ℝ)*(∑ x ∈ U, (Real.sqrt (max 1 ((E.filter (fun e => x = e.1 ∨ x = e.1 + e.2 ∨ x = e.1 + 2*e.2)).card) : ℕ))⁻¹)^2 < (A.card:ℝ)^3) →
    A.card^3*(A.card.choose 2)^2 < 4*N*(∑ d ∈ Finset.Icc 1 N, (A.filter fun x => x+d ∈ A).card^2)^2 →
    (∃ d ∈ Finset.Icc 1 N, A.card^3 ≤ 4*N*(A.filter fun x => x+d ∈ A).card^2) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12 ^ k ∧
      A.card ^ 3 * 9 ^ k * (B.card + ((B ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2)).card) ≤ L * N * B.card ^ 3

theorem prove_H1 : H1 := by
  intro N A hA hlt
  classical
  have hAN : A.card ≤ N := (Finset.card_le_card hA).trans_eq (by simp)
  have hsplit : ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 144 ∣ p.2)).card =
      ∑ a ∈ A, ((Finset.Icc 1 N).filter
        (fun d => a + d ∈ A ∧ a + 2 * d ∈ A ∧ 144 ∣ d)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  by_contra! h
  have hle : ∑ a ∈ A, ((Finset.Icc 1 N).filter
      (fun d => a + d ∈ A ∧ a + 2 * d ∈ A ∧ 144 ∣ d)).card ≤ ∑ _a ∈ A, 10 :=
    Finset.sum_le_sum (fun a ha => by have := h a ha; omega)
  rw [Finset.sum_const, smul_eq_mul, ← hsplit] at hle
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1.H2 := by
  intro hH1 hH2
  rcases hH2 with ⟨L, hstep⟩
  refine ⟨L, fun N A r hN hsub hfree hflat h12 h144 hsum hbeh h4 h40 hder hdeg hsm hex => ?_⟩
  exact hstep N A r hN hsub hfree hflat h12 (hH1 N A hsub h144) hsum hbeh h4 h40 hder hdeg hsm hex

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R2
