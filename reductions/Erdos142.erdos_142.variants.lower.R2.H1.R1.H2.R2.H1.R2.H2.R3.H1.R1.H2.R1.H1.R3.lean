import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H1_R3

open Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ),
    4 * S.card < ((S ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card →
    ∃ a ∈ S, 5 ≤ ((Finset.Icc 1 N).filter (fun d => a + d ∈ S ∧ a + 2 * d ∈ S)).card

def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    (∃ a₀ ∈ A, 5 ≤ ((Finset.Icc 1 N).filter (fun d => a₀ + d ∈ A ∧ a₀ + 2 * d ∈ A)).card) →
    let F (D : Finset ℕ) (t : ℕ) := A.filter (fun a => ∃ b ∈ D, a+b=t)
    let E (D : Finset ℕ) := ∑ t ∈ Icc 2 (2*N), (F D t).card^3
    let Q (U : Finset ℕ) (d : ℕ) := (U.filter (fun a => a+d ∈ U ∧ a+2*d ∈ U)).card
    let R (D : Finset ℕ) := ∑ d ∈ Icc 1 N, Q A d * Q D d
    A.card^5 ≤ N*E A → A.card^3*R A ≤ K*N*E A

theorem prove_H1 : H1 := by
  intro N S hlt
  have hsplit : ((S ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card =
      ∑ a ∈ S, ((Finset.Icc 1 N).filter (fun d => a + d ∈ S ∧ a + 2 * d ∈ S)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  by_contra! h
  have hle : ∑ a ∈ S, ((Finset.Icc 1 N).filter (fun d => a + d ∈ S ∧ a + 2 * d ∈ S)).card ≤
      ∑ _a ∈ S, 4 :=
    Finset.sum_le_sum (fun a ha => by have := h a ha; omega)
  rw [Finset.sum_const, smul_eq_mul, ← hsplit] at hle
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1.H1 := by
  intro hH1 hH2
  rcases hH2 with ⟨K, hstep⟩
  refine ⟨K, fun N A hN hsub hfree hflat hN3 h4N hsum hN2 hroth hexp hEA => ?_⟩
  have hAN : A.card ≤ N := (Finset.card_le_card hsub).trans_eq (by simp)
  have h4A : 4 * A.card <
      ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card := by
    omega
  exact hstep N A hN hsub hfree hflat hN3 h4N hsum hN2 hroth hexp (hH1 N A h4A) hEA

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1_H1_R3
