import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic

/-!
For the high-density parallel-triple leaf, separate the finite certificate transfer
from inputs without such a certificate. The modeled families may supply all of the
original richness: their bad pairs on safe residue classes are charged to actual
exceptional endpoints. The remaining families are averaged only over those safe
positive physical shifts, with a factor two from increasing pairs.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2
open Erdos142 Finset

/-- Finite transfer from a dominant-family residue-gap certificate. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (Q : ℕ) (Z : ℝ),
    let T := fun s : ℕ => A.filter fun x => x+s∈A ∧ x+2*s∈A
    (∃ (q : ℕ) (G S : Finset ℕ) (R : ℕ → Finset ℕ),
    0<q ∧ q≤Q ∧ G⊆range q ∧ G.Nonempty ∧ 1≤Z ∧
    (∀ s∈S, (1+(2*((T s).filter fun x => x%q∉R s).card : ℕ) : ℝ) ≤ Z) ∧
    (∀ d ∈ (Icc 1 Q).filter (fun d => (d-1)%q∈G), ∀ s∈S, ∀ a∈R s, (a+d)%q ∉ R s) ∧
    (∑ s ∈ Icc 1 4 \ S, ((((T s).card)^2 : ℕ):ℝ)) ≤
      2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1)) →
    ∃ d : ℕ, 0<d ∧ d≤Q ∧ ∀ s : ℕ, 0<s → s≤4 →
      1+(A.filter (fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧
        x+d+s∈A ∧ x+d+2*s∈A)).card ≤ Z

/-- Only the exact live high-density leaf without a dominant-family residue-gap
certificate remains. Its large modeled families are exempt from the unmodeled
pair-square budget. -/
def H2 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ m n : ℕ, 2000000 ≤ n →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
      n ^ 2 ≤ 4 * A.card ^ 3 →
      4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) <
        ((n / 1000000 + ∑ i ∈ Icc 1 4,
          ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) →
      let Q := n / 1000000
      let Z := D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)
      let T := fun s : ℕ => A.filter fun x => x+s∈A ∧ x+2*s∈A
      ¬ (∃ (q : ℕ) (G S : Finset ℕ) (R : ℕ → Finset ℕ),
    0<q ∧ q≤Q ∧ G⊆range q ∧ G.Nonempty ∧ 1≤Z ∧
    (∀ s∈S, (1+(2*((T s).filter fun x => x%q∉R s).card : ℕ) : ℝ) ≤ Z) ∧
    (∀ d ∈ (Icc 1 Q).filter (fun d => (d-1)%q∈G), ∀ s∈S, ∀ a∈R s, (a+d)%q ∉ R s) ∧
    (∑ s ∈ Icc 1 4 \ S, ((((T s).card)^2 : ℕ):ℝ)) ≤
      2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1)) →
      ∃ d : ℕ, 0 < d ∧ d ≤ n / 1000000 ∧
        ∀ s : ℕ, 0 < s → s ≤ 4 →
        (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1.H1 := by
  classical
  rintro hf ⟨δ,D,hδ,hD,h⟩
  refine ⟨δ,D,hδ,hD,?_⟩
  intro m n hlarge hcross hfirst A hA hfree hdense hrich
  let Q := n / 1000000
  let Z := D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)
  let T := fun s : ℕ => A.filter fun x => x+s∈A ∧ x+2*s∈A
  by_cases hc : ∃ (q : ℕ) (G S : Finset ℕ) (R : ℕ → Finset ℕ),
    0<q ∧ q≤Q ∧ G⊆range q ∧ G.Nonempty ∧ 1≤Z ∧
    (∀ s∈S, (1+(2*((T s).filter fun x => x%q∉R s).card : ℕ) : ℝ) ≤ Z) ∧
    (∀ d ∈ (Icc 1 Q).filter (fun d => (d-1)%q∈G), ∀ s∈S, ∀ a∈R s, (a+d)%q ∉ R s) ∧
    (∑ s ∈ Icc 1 4 \ S, ((((T s).card)^2 : ℕ):ℝ)) ≤
      2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1)
  · exact hf A (n/1000000) _ hc
  · exact h m n hlarge hcross hfirst A hA hfree hdense hrich hc
end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2
