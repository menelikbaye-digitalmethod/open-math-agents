import Mathlib

/-!
# Connected components of ordered configurations in the plane

Source: https://mathoverflow.net/questions/275675/how-many-components-are-there-in-the-space-of-generic-planar-n-gons-mnevs-r
Credit: @romechenko

The component count is the sum over labeled order-type realization spaces.
The small counts use the isotopy results of Richter and Sturmfels and
Richter's nine-point extension, together with Rote's order-type counts by
symmetry group (arXiv:2503.02336). The upper bound uses Barone and Basu's
sign-condition bound (arXiv:1104.0636).
-/

namespace OMA.S_mo_275675

open scoped BigOperators

abbrev Point := ℝ × ℝ

def areaDet (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

abbrev IncreasingTriple (n : ℕ) :=
  {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

def GeneralPosition {n : ℕ} (p : Fin n → Point) : Prop :=
  ∀ t : IncreasingTriple n, areaDet (p t.val.1) (p t.val.2.1) (p t.val.2.2) ≠ 0

abbrev Configuration (n : ℕ) := {p : Fin n → Point // GeneralPosition p}
abbrev OrientationPattern (n : ℕ) := IncreasingTriple n → Bool

noncomputable def orientationPattern {n : ℕ} (p : Fin n → Point) : OrientationPattern n :=
  fun t => decide (0 < areaDet (p t.val.1) (p t.val.2.1) (p t.val.2.2))

def realization {n : ℕ} (s : OrientationPattern n) : Set (Fin n → Point) :=
  {p | GeneralPosition p ∧ orientationPattern p = s}

noncomputable def componentCount (n : ℕ) : ℕ :=
  Nat.card (ConnectedComponents (Configuration n))

noncomputable def labeledTypeCount (n : ℕ) : ℕ :=
  Nat.card {s : OrientationPattern n // (realization s).Nonempty}

theorem main :
    (∀ n : ℕ, Finite (ConnectedComponents (Configuration n)) ∧
      componentCount n =
        ∑ s : OrientationPattern n, Nat.card (ConnectedComponents (realization s))) ∧
    (∀ (n : ℕ) (s : OrientationPattern n), n ≤ 9 →
      (realization s).Nonempty → IsPathConnected (realization s)) ∧
    (componentCount 3 = 2 ∧ componentCount 4 = 14 ∧ componentCount 5 = 264 ∧
      componentCount 6 = 11904 ∧ componentCount 7 = 1198560 ∧
      componentCount 8 = 257847120 ∧ componentCount 9 = 114950747520) ∧
    (∀ n : ℕ, 2 ≤ n →
      (1 + n.choose 2 + n * (n - 2) + 3 * n.choose 4) * labeledTypeCount n ≤
        labeledTypeCount (n + 1)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      |Real.log (componentCount n : ℝ) - 4 * (n : ℝ) * Real.log n| ≤ C * n) := by
  sorry

end OMA.S_mo_275675
