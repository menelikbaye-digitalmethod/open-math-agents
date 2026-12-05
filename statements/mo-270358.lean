import Mathlib

/-!
# Intersection probability for two periodic rectangular pulses

Dudi Frid asks for the probability, over a uniform phase in [0,T], of an
interval of length at least k on which both pulses are on. Periodic extension
of the closed on-segment [0,a] gives the union of all its period translates.
The source also writes a closed *fundamental* interval [0,T]. Requiring its
right endpoint to be off conflicts with periodicity when a < T. The final
two equivalences identify exactly when that literal condition is consistent.
Source: https://mathoverflow.net/questions/270358/
-/

namespace OMA.S_mo_270358

open Set MeasureTheory

structure Window where
  left : ℝ
  right : ℝ

/-- A closed pulse of width w repeated with period p. -/
def pulse (w p x : ℝ) : Prop :=
  ∃ j : ℤ, (j : ℝ) * p ≤ x ∧ x ≤ (j : ℝ) * p + w

/-- The additional endpoint convention literally printed in the question. -/
def literalPulse (w p : ℝ) (f : ℝ → Prop) : Prop :=
  Function.Periodic f p ∧ ∀ x ∈ Icc 0 p, (f x ↔ x ∈ Icc 0 w)

/-- Favourable phases of the original uniform experiment. -/
def favourable (k a b T S : ℝ) : Set ℝ :=
  {r | r ∈ Icc 0 T ∧ ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ T ∧ k ≤ y - x ∧
    ∀ z ∈ Icc x y, pulse a T (z + r) ∧ pulse b S z}

/-- On-windows up to R. A full-duty pulse stays on across period boundaries. -/
noncomputable def windows (w p R : ℝ) : List Window :=
  if w = p then [⟨0, R⟩] else
    (List.range (⌊R / p⌋₊ + 1)).map fun i : ℕ =>
      ⟨(i : ℝ) * p, min R ((i : ℝ) * p + w)⟩

/-- Phase interval where the two specified windows overlap by at least K.
An inverted interval represents the empty set. -/
noncomputable def phases (K : ℝ) (u v : Window) : Window :=
  if u.left + K ≤ u.right ∧ v.left + K ≤ v.right then
    ⟨u.left - v.right + K, u.right - v.left - K⟩
  else ⟨1, 0⟩

def meet (u v : Window) : Window :=
  ⟨max u.left v.left, min u.right v.right⟩

/-- Finite inclusion-exclusion for the union length inside a clipping window. -/
noncomputable def unionLength : List Window → Window → ℝ
  | [], _ => 0
  | u :: rest, c =>
    let v := meet c u
    max (v.right - v.left) 0 + unionLength rest c - unionLength rest v

/-- Explicit calculation using floors, arithmetic, minima and maxima. -/
noncomputable def overlapProbability (k a b T S : ℝ) : ℝ :=
  let candidates := (windows a T (2 * T)).flatMap fun u =>
    (windows b S T).map fun v => phases (max k 0) u v
  unionLength candidates ⟨0, T⟩ / T

theorem main : ∀ k a b T S : ℝ, 0 < T → 0 < S → 0 ≤ a → a ≤ T → 0 ≤ b → b ≤ S →
    volume.real (favourable k a b T S) / T = overlapProbability k a b T S ∧
    ((∃ f : ℝ → Prop, literalPulse a T f) ↔ a = T) ∧
    ((∃ f : ℝ → Prop, literalPulse b S f) ↔ b = S) := by
  sorry

end OMA.S_mo_270358
