import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2
import Mathlib

/-! The positive-probability step for perfectly friendly cuts, reduced to finite
overlap counts and an asymptotic estimate on those counts. The cuts are oriented.
Credit: @Stefan2git. Reference: Minzer, Sah and Sawhney, Sections 3 and 7,
https://arxiv.org/abs/2305.03543. -/
namespace OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1
open Green91 Finset Filter
open scoped Classical

/-- Finite second moment. Use one fixed cut and one representative for each overlap. -/
def H1 : Prop :=
  ∀ (m : ℕ) (h : ℝ), ∃ (s : Finset (Fin (2*m))) (t : ℕ → Finset (Fin (2*m))),
    s.card = m ∧ (∀ k ≤ m, (t k).card = m ∧ (t k ∩ s).card = k) ∧
    ∀ C : ℝ, 0 < C →
    (
      let good := fun (G : SimpleGraph (Fin (2*m))) (u : Finset (Fin (2*m))) =>
        ∀ v, h ≤ (friendliness G u v : ℝ)
      let F : ℝ := ((univ.filter fun G : SimpleGraph (Fin (2*m)) => good G s).card : ℕ)
      let J := fun k : ℕ => (((univ.filter fun G : SimpleGraph (Fin (2*m)) =>
        good G (t k) ∧ good G s).card : ℕ) : ℝ)
      (2 : ℝ)^((2*m).choose 2) * (∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * J k) <
        C * ((2*m).choose m : ℝ) * F^2) →
    ENNReal.ofReal C⁻¹ ≤ prob (2*m) (fun G => ∃ u : Finset (Fin (2*m)), u.card = m ∧
      ∀ v, h ≤ (friendliness G u v : ℝ))

/-- The outstanding estimate is between cardinalities of graphs friendly for one
or two prescribed cuts. The middle overlaps and the two endpoints are included. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (s : Finset (Fin (2*m))) (t : ℕ → Finset (Fin (2*m))), s.card = m →
    (∀ k ≤ m, (t k).card = m ∧ (t k ∩ s).card = k) →
    let h := c * Real.sqrt m
    let good := fun (G : SimpleGraph (Fin (2*m))) (u : Finset (Fin (2*m))) =>
      ∀ v, h ≤ (friendliness G u v : ℝ)
    let F : ℝ := ((univ.filter fun G : SimpleGraph (Fin (2*m)) => good G s).card : ℕ)
    let J := fun k : ℕ => (((univ.filter fun G : SimpleGraph (Fin (2*m)) =>
      good G (t k) ∧ good G s).card : ℕ) : ℝ)
    (2 : ℝ)^((2*m).choose 2) * (∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * J k) <
      C * ((2*m).choose m : ℝ) * F^2

theorem main : H1 → H2 → OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2.H1 := by
  intro finite estimates
  obtain ⟨c,hc,C,hC,he⟩ := estimates
  refine ⟨c,hc,ENNReal.ofReal C⁻¹,ENNReal.ofReal_pos.mpr (inv_pos.mpr hC),?_⟩
  filter_upwards [he] with m hm
  obtain ⟨s,t,hs,ht,bound⟩ := finite m (c * Real.sqrt m)
  exact bound C hC (hm s t hs ht)

end OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R1
