import OMAReductions.R_Erdos352_erdos_352_R1
import Mathlib

/-! Erdős 352, residual H1. The remaining finite problem concerns sparse integer
sets having a determinant above the target. H2 bounds all clouds on the low
side. H3 transfers a measurable counterexample to a cloud with an explicit
determinant margin. H4 counts the translations of a three-point pattern lost
to holes in a rectangular window, following the g4 array argument. -/

open MeasureTheory Affine EuclideanGeometry
open scoped ENNReal EuclideanGeometry

namespace OMA.R_Erdos352_erdos_352_R1_H1_R1

def H1 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  ∃ B : ℕ, ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) →
    (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, 2*(m:ℤ)^2 < det p q r) →
    (∀ (lo hi u v : ℤ × ℤ), |u.1*v.2-u.2*v.1-2*(m:ℤ)^2| ≤ span u →
      let W := Finset.Icc lo hi
      (W.filter (fun x => x+u ∈ W ∧ x+v ∈ W)).card ≤ 3*(W \ S).card) →
    S.card ≤ B*m^2

def H2 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) →
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, det p q r ≤ 2*(m:ℤ)^2) →
    S.card ≤ 16*m^2

def H3 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  ∀ A : Set ℝ², MeasurableSet A → ¬ (∃ t : Affine.Triangle ℝ ℝ², (∀ i : Fin 3, t.points i ∈ A) ∧
      triangle_area (t.points 0) (t.points 1) (t.points 2) = 1) →
    ∀ B : ℕ, (B : ℝ≥0∞) < volume A →
    ∃ m : ℕ, 0 < m ∧ ∃ S : Finset (ℤ × ℤ), B*m^2 < S.card ∧ (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|)

def H4 : Prop :=
  let det := fun (p q r : ℤ × ℤ) =>
    (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let span := fun (u : ℤ × ℤ) => max |u.1| |u.2|
  ∀ (m : ℕ), 0 < m → ∀ S : Finset (ℤ × ℤ), (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, span (q-p) < |det p q r - 2*(m:ℤ)^2|) → (∀ (lo hi u v : ℤ × ℤ), |u.1*v.2-u.2*v.1-2*(m:ℤ)^2| ≤ span u →
      let W := Finset.Icc lo hi
      (W.filter (fun x => x+u ∈ W ∧ x+v ∈ W)).card ≤ 3*(W \ S).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos352_erdos_352_R1.H1 := by
  classical
  intro h1 h2 h3 h4
  obtain ⟨b, bound⟩ := h1
  let B := max b 16
  refine ⟨(B:ℝ)+1, by positivity, ?_⟩
  intro A meas _ _ avoids
  have cap : volume A ≤ (B : ℝ≥0∞) := by
    by_contra! big
    obtain ⟨m,hm,S,card,gap⟩ := h3 A meas avoids B big
    by_cases high : ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, 2*(m:ℤ)^2 <
      (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
    · exact card.not_ge ((bound m hm S gap high (h4 m hm S gap)).trans
        (Nat.mul_le_mul_right _ (le_max_left b 16)))
    · push_neg at high
      exact card.not_ge ((h2 m hm S gap high).trans
        (Nat.mul_le_mul_right _ (le_max_right b 16)))
  have lt : (B:ℝ) < (B:ℝ)+1 := by linarith
  apply lt_of_le_of_lt (EReal.coe_ennreal_le_coe_ennreal_iff.mpr cap)
  convert EReal.coe_lt_coe_iff.mpr lt using 1 <;> norm_cast

end OMA.R_Erdos352_erdos_352_R1_H1_R1
