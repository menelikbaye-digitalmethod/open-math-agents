import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R3

open Filter Finset Real
open scoped Classical

def H1 : Prop :=
  ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → E.card ≤ Erdos142.r k p

def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t

def H3 : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k → 2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1) → ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3

def H4 : Prop :=
  (∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → E.card ≤ Erdos142.r k p) →
  (∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t) →
  (∀ (S : Finset ℕ) (k : ℕ), 0 < k → 2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1) → ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧ ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) →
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

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2_H2_R3
