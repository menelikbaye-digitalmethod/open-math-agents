import Mathlib

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_286718

def bit (a : Bool) : ℝ := if a then 1 else 0

noncomputable def normalized (a b : Bool) : ℝ × ℝ :=
  if bit a + bit b = 0 then (0,0)
  else (bit a / (bit a + bit b), bit b / (bit a + bit b))

def orClosure {X : Type*} (H : Set (X → Bool)) : Set (X → Bool) :=
  Set.image2 (fun f g x => f x || g x) H H

def trace {X : Type*} {m : ℕ} (x : Fin m → X) (h : X → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => h (x i) = true)

noncomputable def traces {X : Type*} {m : ℕ} (H : Set (X → Bool)) (x : Fin m → X) :
    Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter (fun t => ∃ h ∈ H, trace x h = t)

noncomputable def deviation {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Measure X) (x : Fin m → X) (f : X → ℝ) : ℝ :=
  (∫ y, f y ∂μ) - (∑ i, f (x i)) / (m : ℝ)

theorem main :
    (∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ}
      (x : Fin m → X) (H : Set (X → Bool)) (ε : ℝ),
      (∀ h ∈ H, Measurable h) →
      (∀ h ∈ H, |deviation μ x (fun y => bit (h y))| < ε/2) →
      (∀ w ∈ orClosure H, |deviation μ x (fun y => bit (w y))| < ε) →
      ∀ h ∈ H, ∀ k ∈ H,
        |deviation μ x (fun y => (normalized (h y) (k y)).1)| +
        |deviation μ x (fun y => (normalized (h y) (k y)).2)| < ε) ∧
    (∀ (X : Type*) {m : ℕ} (H : Set (X → Bool)) (x : Fin m → X) (d : ℕ),
      (traces H x).vcDim ≤ d →
      (traces (orClosure H) x).card ≤ (∑ k ∈ Finset.Iic d, m.choose k)^2) := by
  sorry

end OMA.S_mo_286718
