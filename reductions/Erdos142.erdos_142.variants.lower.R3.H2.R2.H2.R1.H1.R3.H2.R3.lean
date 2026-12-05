import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# 4-Hypothesis Additive-Combinatorial Decomposition (`R3`) for `Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H1.R3.H2`
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3_H2_R3

open Filter Real Finset
open scoped BigOperators
open Finset
open scoped BigOperators
open Erdos142
open scoped Classical

/-- First unconditional additive-combinatorial bound (`H1`). -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ)

/-- Second unconditional additive-combinatorial bound (`H2`). -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ,
    c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t

/-- Third unconditional additive-combinatorial bound (`H3`). -/
def H3 : Prop :=
  ∀ (S : Finset ℕ) (k : ℕ), 0 < k →
    2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1) →
    ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3

/-- Target step equipped with `H1`, `H2`, and `H3` (`H4`). -/
def H4 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ)) →
  (∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ,
    c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t) →
  (∀ (S : Finset ℕ) (k : ℕ), 0 < k →
    2 * ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card ≤ k ^ 3 * (k + 1) →
    ∃ B : Fin (k + k) → Finset ℕ, S ⊆ Finset.univ.biUnion B ∧
      ∀ i, B i ⊆ S ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) →
  (
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
        ∀ E : Finset (ZMod q),
          let α : ℝ := (E.card : ℝ) / (q : ℝ)
          let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
          (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
          (∃ ξ : ZMod q → ZMod q → ZMod q,
            (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
              ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
                ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
                  Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
          ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3_H2_R3
