import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R2

open Erdos142 Filter Real
open scoped BigOperators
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
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
  ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ m) → (S : Set ℕ).IsAPOfLengthFree 4 →
  S.card < 2 * ((S ×ˢ Finset.Icc 1 (4 ^ m)).filter
  (fun p : ℕ × ℕ => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card →
  (S.card : ℝ) ≤ C * ((4 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R2
