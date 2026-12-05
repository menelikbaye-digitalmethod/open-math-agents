import Mathlib

/-!
# Minimum number of straight-edge triangulations of planar point sets

Source: https://oeis.org/A063544.
See also https://doi.org/10.1016/j.comgeo.2004.02.003, Section 1,
for the even double-circle count. A triangulation is a maximal
noncrossing set of straight edges on the given points. The even
case states that the known double-circle count is the minimum.
The asymptotic conjecture applies to all sizes.
-/

namespace OMA.S_oeis_a063544

abbrev Plane := ℝ × ℝ
abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def GeneralPosition {n : ℕ} (p : Fin n → Plane) : Prop :=
  Function.Injective p ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ¬ Collinear ℝ ({p i, p j, p k} : Set Plane)

def Noncrossing {n : ℕ} (p : Fin n → Plane) (S : Finset (Edge n)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f →
    Disjoint (openSegment ℝ (p e.val.1) (p e.val.2))
      (openSegment ℝ (p f.val.1) (p f.val.2))

noncomputable def triangleCount {n : ℕ} (p : Fin n → Plane) : ℕ :=
  Nat.card {S : Finset (Edge n) // Noncrossing p S ∧
    ∀ T : Finset (Edge n), S ⊆ T → Noncrossing p T → S = T}

noncomputable def minimum (n : ℕ) : ℕ :=
  sInf {t | ∃ p : Fin n → Plane, GeneralPosition p ∧ t = triangleCount p}

def doubleCircleCount (h : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (h + 1), (-1 : ℤ)^(h - i) * (h.choose i : ℤ) *
    (catalan (h - 2 + i) : ℤ)

theorem main :
    (∀ h : ℕ, 3 ≤ h → (minimum (2 * h) : ℤ) = doubleCircleCount h) ∧
    (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        (Real.sqrt 12) ^ ((n : ℝ) - C * Real.log n) ≤ (minimum n : ℝ) ∧
        (minimum n : ℝ) ≤ (Real.sqrt 12) ^ ((n : ℝ) - c * Real.log n)) := by
  sorry

end OMA.S_oeis_a063544
