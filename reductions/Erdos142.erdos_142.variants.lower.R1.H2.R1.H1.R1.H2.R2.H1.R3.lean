import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R3

open Finset Filter Real Erdos142
open scoped Topology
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
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
  ∀ S : Finset (ZMod p),
  let α : ℝ := (S.card : ℝ) / (p : ℝ)
  let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
  (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (S.card : ℝ) →
  (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
  ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
  ∏ ω : Fin (k - 1) → Bool,
  f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) →
  ∃ x d : ZMod p, d ≠ 0 ∧ ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ S

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R2_H1_R3
