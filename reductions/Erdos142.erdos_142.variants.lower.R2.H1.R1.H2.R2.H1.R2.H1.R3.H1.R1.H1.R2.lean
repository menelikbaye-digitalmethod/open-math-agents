import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1_H1_R2

open Finset Erdos142

def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ),
    4 * S.card < ((S ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card →
    ∃ a ∈ S, 5 ≤ ((Finset.Icc 1 N).filter (fun d => a + d ∈ S ∧ a + 2 * d ∈ S)).card

def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (t : ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ u M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (u + 1) (u + M)).card ^ 3 < M * A.card ^ 3) →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card →
    4 * N < A.card ^ 3 →
    A.card ^ 7 ≤ N * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
    (Erdos142.r 3 N) ^ 2 < N * A.card →
    t ∈ Finset.Icc 1 N →
    A.card ^ 3 < 4 * N * (A.filter (fun a => a + t ∈ A)).card ^ 2 →
    (∀ a ∈ A.filter (fun a => a + t ∈ A),
      a + 2 * t ∉ A.filter (fun a => a + t ∈ A)) →
    4 * (A.filter (fun a => a + t ∈ A)).card <
      (((A.filter (fun a => a + t ∈ A)) ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A.filter (fun a => a + t ∈ A) ∧
          p.1 + 2 * p.2 ∈ A.filter (fun a => a + t ∈ A))).card →
    (∃ a₀ ∈ A.filter (fun a => a + t ∈ A),
      5 ≤ ((Finset.Icc 1 N).filter (fun d => a₀ + d ∈ A.filter (fun a => a + t ∈ A) ∧
        a₀ + 2 * d ∈ A.filter (fun a => a + t ∈ A))).card) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a s : ℕ, 0 < s → a ∈ B → a + s ∈ B → a + 2 * s ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * s) i = 2 * φ (a + s) i) → (a, s) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card) ≤
        K * N * B.card ^ 3

theorem prove_H1 : H1 := by
  intro N S hlt
  classical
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
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1.H1 := by
  intro hH1 hH2
  rcases hH2 with ⟨K, hstep⟩
  refine ⟨K, fun N A t hN hsub hfree hflat h10 hs hc h7 hbeh ht hder hno2 hrich => ?_⟩
  exact hstep N A t hN hsub hfree hflat h10 hs hc h7 hbeh ht hder hno2 hrich (hH1 N (A.filter (fun a => a + t ∈ A)) hrich)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1_H1_R2
