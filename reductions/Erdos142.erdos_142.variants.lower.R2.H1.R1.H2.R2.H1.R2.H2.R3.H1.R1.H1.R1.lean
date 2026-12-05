import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1

open Finset

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R1

/-!
A growth-anchor split of the literal small-sumset leaf of @cbastean's #51046.
The anchor branch is discharged separately by midpoint and endpoint witness cover,
Plünnecke–Ruzsa from X+S, and the prior absolute linear bound on minimizing-core triples.
The remaining branch has no nonempty X⊆S passing the anchor gate.
The finite sampling input builds on @archodev's #51046 comment and the author's
independent checked sharpening. This file makes no claim about the high branch.
-/

def H1 : Prop :=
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
    let P (U : Finset ℕ) := (U ×ˢ Finset.Icc 1 N).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
    ∀ S ⊆ A, S.Nonempty →
      (∀ T ⊆ A, T.Nonempty → (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3) →
      (∀ x ∈ S, S.card*((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card
        ≤ 3*(P S).card+2*S.card) →
      ((S ×ˢ S).image (fun w => w.1+w.2)).card^2 ≤ N*S.card →
      (∃ X ⊆ S, X.Nonempty ∧
        ((X ×ˢ S).image (fun w => w.1+w.2)).card^9 ≤ N*S.card^2*X.card^6) →
      ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ A.card^3 ≤ K*N*U.card^2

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
    let P (U : Finset ℕ) := (U ×ˢ Finset.Icc 1 N).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
    ∀ S ⊆ A, S.Nonempty →
      (∀ T ⊆ A, T.Nonempty → (S.card+(P S).card)*T.card^3 ≤ (T.card+(P T).card)*S.card^3) →
      (∀ x ∈ S, S.card*((P S).filter (fun w => x=w.1 ∨ x=w.1+w.2 ∨ x=w.1+2*w.2)).card
        ≤ 3*(P S).card+2*S.card) →
      ((S ×ˢ S).image (fun w => w.1+w.2)).card^2 ≤ N*S.card →
      (¬ (∃ X ⊆ S, X.Nonempty ∧
        ((X ×ˢ S).image (fun w => w.1+w.2)).card^9 ≤ N*S.card^2*X.card^6)) →
      ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ A.card^3 ≤ K*N*U.card^2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1.H1 := by
  rintro ⟨K₁,h₁⟩ ⟨K₂,h₂⟩
  refine ⟨max K₁ K₂,?_⟩
  intro N A hN hA hfree hflat hsize ht hsum hdens hroth hbehr
  dsimp only
  intro S hSA hS ho hdeg hdoubling
  by_cases h : ∃ X ⊆ S, X.Nonempty ∧
        ((X ×ˢ S).image (fun w => w.1+w.2)).card^9 ≤ N*S.card^2*X.card^6
  · obtain ⟨U,hUS,hU,hUf,hu⟩ :=
      h₁ N A hN hA hfree hflat hsize ht hsum hdens hroth hbehr S hSA hS ho hdeg hdoubling h
    exact ⟨U,hUS,hU,hUf,hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _)))⟩
  · obtain ⟨U,hUS,hU,hUf,hu⟩ :=
      h₂ N A hN hA hfree hflat hsize ht hsum hdens hroth hbehr S hSA hS ho hdeg hdoubling h
    exact ⟨U,hUS,hU,hUf,hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R1
