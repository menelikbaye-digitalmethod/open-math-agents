import Mathlib
/-! # Toric Kahler Manifolds
https://mathoverflow.net/questions/67078

We test the proposed necessity on the subclass of connected flat Kähler curves
C/L, with their descended Euclidean Kähler structure. Deck translations are
holomorphic Euclidean isometries. In period-one logarithmic coordinates the
complexified circle is C/Z (via z ↦ exp(2πiz)), and its real circle is R/Z.
The lifted action is translation by a*z. -/
namespace OMA.S_mo_67078

def periods : AddSubgroup ℂ := AddSubgroup.zmultiples 1

noncomputable def translate (L : AddSubgroup ℂ) (a : ℂ) (z : ℂ) (p : ℂ ⧸ L) : ℂ ⧸ L :=
  QuotientAddGroup.mk (a*z) + p

theorem main : ∀ (L : AddSubgroup ℂ) (_ : DiscreteTopology L) (a : ℂ),
    (∀ z ∈ periods, a*z ∈ L) →
    (∀ t : ℝ, a*(t:ℂ) ∈ L → (t:ℂ) ∈ periods) →
    ∃ p : ℂ ⧸ L, (∀ z : ℂ, translate L a z p = p → z ∈ periods) ∧
      IsOpen (Set.range (fun z => translate L a z p)) ∧
      Dense (Set.range (fun z => translate L a z p)) := by sorry
end OMA.S_mo_67078
