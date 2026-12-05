import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1
import Mathlib

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R2

open Finset

def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ),
    2 * (A.filter (fun x => A.card * ((Finset.Icc 1 N).filter (fun s => x + s ∈ A ∧ x + 2 * s ∈ A)).card ≤ N)).card < A.card →
    A.card < 2 * (A.filter (fun x => N < A.card * ((Finset.Icc 1 N).filter (fun s => x + s ∈ A ∧ x + 2 * s ∈ A)).card)).card

def H2 : Prop := by
  classical
  exact
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    let tail := fun (B : Finset ℕ) (m r : ℕ) =>
      ∑ i ∈ range (N+1), ∑ j ∈ range (B.card/3),
        (((Icc 1 N).filter fun s => Nat.log 3 s = i ∧
          j < (if m ∣ s then (B.filter fun x => x+s ∈ B ∧ x+2*s ∈ B).card else 0)).card - r)
    N < tail A 1 1 →
    2*(A.filter (fun x => A.card * ((Icc 1 N).filter fun s => x+s ∈ A ∧ x+2*s ∈ A).card ≤ N)).card < A.card →
    A.card < 2*(A.filter (fun x => N < A.card * ((Icc 1 N).filter fun s => x+s ∈ A ∧ x+2*s ∈ A).card)).card →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k r : ℕ, 0 < m ∧ m ≤ 12^k ∧
      A.card^3 * 9^k * 16^r * (B.card + tail B m r) ≤ L*N*B.card^3

theorem prove_H1 : H1 := by
  intro N A hlt
  have hcov : A ⊆
      A.filter (fun x => A.card * ((Finset.Icc 1 N).filter (fun s => x + s ∈ A ∧ x + 2 * s ∈ A)).card ≤ N) ∪
      A.filter (fun x => N < A.card * ((Finset.Icc 1 N).filter (fun s => x + s ∈ A ∧ x + 2 * s ∈ A)).card) := by
    intro x hx
    rw [Finset.mem_union]
    by_cases h : A.card * ((Finset.Icc 1 N).filter (fun s => x + s ∈ A ∧ x + 2 * s ∈ A)).card ≤ N
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hx, not_le.mp h⟩)
  have hc := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro hH1 hH2
  rcases hH2 with ⟨L, hstep⟩
  refine ⟨L, fun N A hN hsub hfree hflat h10 hsum htail hlow => ?_⟩
  exact hstep N A hN hsub hfree hflat h10 hsum htail hlow (hH1 N A hlow)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R2
