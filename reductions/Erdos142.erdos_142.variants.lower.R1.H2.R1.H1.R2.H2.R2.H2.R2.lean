import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2_H2_R2

open Filter Real Finset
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
  ∃ D L₀ T₀ : ℝ, 0 < D ∧ ∀ (N : ℕ) (S : Finset ℕ),
  2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
  let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
  T₀ < p → L₀ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
  (∃ (q : ℕ) (_ : Fact q.Prime), 2 * N < q ∧ q ≤ 4 * N ∧
  let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  let δ : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
  let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
  let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
  let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
  let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
  (q : ℝ) ^ 6 * (δ ^ 6 / 12) ^ 32 ≤
  ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
  g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)) →
  ∃ a r M : ℕ, 0 < r ∧ 2 ≤ M ∧
  (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
  let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * r ∈ S)
  let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
  0 < U.card ∧ p' ≤ p / 2 ∧
  Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D * Real.sqrt p

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2_H2_R2
