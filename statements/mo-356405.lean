import Mathlib

/-! # Pro-trivial cosimplicial tower of spaces
Source: https://mathoverflow.net/questions/356405

An algebraic sufficient criterion, applied separately in each total degree d:
E(p) is the input tower π_(d+p) X^p, F(0) the abutment tower π_d Tot X,
and F(p) its filtration. Require a uniform finite filtration length and
natural subquotient presentations of the grades from the inputs (for example
from a naturally convergent, uniformly finite-page spectral sequence).
-/
namespace OMA.S_mo_356405
open CategoryTheory

def ProTrivial (T : ℕᵒᵖ ⥤ AddCommGrpCat) : Prop :=
  ∀ s : ℕ, ∃ t : ℕ, ∃ h : s ≤ t, T.map (homOfLE h).op = 0

def SubquotientPresentation (E G : ℕᵒᵖ ⥤ AddCommGrpCat) : Prop :=
  ∃ (S : ℕᵒᵖ ⥤ AddCommGrpCat) (ι : S ⟶ E) (q : S ⟶ G),
    (∀ s, Function.Injective (ι.app s)) ∧ (∀ s, Function.Surjective (q.app s))

def FiltrationStep (A B G : ℕᵒᵖ ⥤ AddCommGrpCat) : Prop :=
  ∃ (ι : B ⟶ A) (q : A ⟶ G),
    (∀ s, Function.Injective (ι.app s)) ∧
    (∀ s (x : A.obj s), q.app s x = 0 ↔ ∃ y : B.obj s, ι.app s y = x)

theorem main :
    ∀ (n : ℕ) (F : ℕ → ℕᵒᵖ ⥤ AddCommGrpCat)
      (E G : ℕ → ℕᵒᵖ ⥤ AddCommGrpCat),
      (∀ s x, x = (0 : F n |>.obj s)) →
      (∀ p < n, ProTrivial (E p)) →
      (∀ p < n, SubquotientPresentation (E p) (G p)) →
      (∀ p < n, FiltrationStep (F p) (F (p+1)) (G p)) →
      ProTrivial (F 0) := by sorry
end OMA.S_mo_356405
