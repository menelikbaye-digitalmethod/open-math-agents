import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 144 ∣ p.2)).card →
    ∃ a ∈ A, 11 ≤ ((Finset.Icc 1 N).filter
      (fun d => a + d ∈ A ∧ a + 2 * d ∈ A ∧ 144 ∣ d)).card

def H2 : Prop :=
  ∃ C : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (r : Fin 12),
  let I := Icc 1 N
  let U := fun d => A.filter fun x => x+d ∈ A
  let T := fun (X : Finset ℕ) (m : ℕ) => (X ×ˢ I).filter fun p =>
    p.1+p.2 ∈ X ∧ p.1+2*p.2 ∈ X ∧ m ∣ p.2
  let S := fun e => A.filter fun x => x+e ∈ A ∧ x+2*e ∈ A
  let D := I.filter fun d => (U d).Nonempty
  let J := I.filter (12 ∣ ·)
  0 < N → A ⊆ I → (A : Set ℕ).IsAPOfLengthFree 4 →
  (∀ t M : ℕ, 0 < M → M < N →
    N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
  (∃ a₀ ∈ A, 11 ≤ (I.filter (fun d => a₀ + d ∈ A ∧ a₀ + 2 * d ∈ A ∧ 144 ∣ d)).card) →
  (Erdos142.r 3 N)^2 < N*A.card →
  40*N < A.card^2 →
  (∀ d ∈ I, A.card^3 ≤ 4*N*(U d).card^2 → 4*(U d).card < (T (U d) 12).card) →
  4*(T A 12).card < (A.filter fun x => x%12 = r.val).card*A.card →
  10*N < (T A 12).card → N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
  (∀ d ∈ range (N+1), let V := U d; let E := T V 12
    (N:ℝ)*(∑ x ∈ V, (Real.sqrt (max 1 ((E.filter fun p =>
      x=p.1 ∨ x=p.1+p.2 ∨ x=p.1+2*p.2).card) : ℕ))⁻¹)^2 < (A.card:ℝ)^3) →
  A.card^3*(A.card.choose 2)^2 < 4*N*(∑ d ∈ I, (U d).card^2)^2 →
  216*N*(∑ d ∈ D, (U d).card^3) <
    A.card^3*9*((∑ d ∈ D, (U d).card) + ∑ e ∈ J, (S e).card.choose 2) →
  (∀ e ∈ J, N*(S e).card^2 < A.card^3) →
  ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
    let rank := fun i => (((A.filter fun x => x%m=i).powerset.filter
      fun B => (T B m).card = 0).sup Finset.card)
    A.card^3*9^k ≤ C*N*(∑ i ∈ range m, rank i)^2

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
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro hH1 hH2
  rcases hH2 with ⟨C, hstep⟩
  refine ⟨C, fun N A r hN hsub hfree hflat h144 hbeh h40 hder h4 h12 hsum hdeg hsm hpair he => ?_⟩
  exact hstep N A r hN hsub hfree hflat (hH1 N A hsub h144) hbeh h40 hder h4 h12 hsum hdeg hsm hpair he

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1
