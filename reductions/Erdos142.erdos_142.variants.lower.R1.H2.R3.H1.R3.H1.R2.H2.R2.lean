import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R2

open Filter Finset Real
open scoped Classical

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t

def H3 : Prop :=
  ∀ᶠ L : ℕ in Filter.atTop, ∀ X : Finset ℕ, X ⊆ Finset.Icc 1 L → (X : Set ℕ).IsAPOfLengthFree 4 → ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (4 * L) ∧ (Z : Set ℕ).IsAPOfLengthFree 4 ∧ Erdos142.r 4 L + X.card ≤ Z.card ∧ 4 * L < Z.card ^ 2

def H4 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ)) →
  (∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t) →
  (∀ᶠ L : ℕ in Filter.atTop, ∀ X : Finset ℕ, X ⊆ Finset.Icc 1 L → (X : Set ℕ).IsAPOfLengthFree 4 → ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (4 * L) ∧ (Z : Set ℕ).IsAPOfLengthFree 4 ∧ Erdos142.r 4 L + X.card ≤ Z.card ∧ 4 * L < Z.card ^ 2) →
  ∀ (C₁ : ℝ) (K : ℕ), 2 ≤ C₁ → 1 ≤ K →
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ (K : ℝ) * ε < 1 ∧
  ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] (A : Finset (ZMod p)),
  let α : ℝ := (A.card : ℝ) / (p : ℝ)
  let f : ZMod p → ℝ := fun x => (if x ∈ A then (1 : ℝ) else 0) - α
  let δ : ℝ := α ^ 4 / 4
  (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) < (A.card : ℝ) →
  (∃ (L : ℕ) (q : ZMod p) (θ φ : ZMod p → ℝ),
  q ≠ 0 ∧ exp (log (p : ℝ) / (C₁ * log (3 / δ) ^ K)) ≤ (L : ℝ) ∧ L ≤ p ∧
  (p : ℝ) * (L : ℝ) * exp (-C₁ * log (3 / δ) ^ K) ≤
  ∑ a : ZMod p,
  ‖∑ j ∈ range L, (f (a + (j : ZMod p) * q) : ℂ) *
  Complex.exp (2 * Real.pi * Complex.I *
  (((θ a * ((j : ℝ) ^ 2) + φ a * (j : ℝ)) : ℝ) : ℂ))‖) →
  ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R2
