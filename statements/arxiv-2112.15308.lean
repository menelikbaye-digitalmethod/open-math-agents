import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.UpperLower.Basic

/-!
# Gorenstein braid cones and crepant resolutions

Source: https://arxiv.org/abs/2112.15308, Conjecture 7.3.
Credit: @marcusbuffett

By Lemma 2.2 and Proposition 2.5, the conjecture is equivalent to saying
that a connected finite poset with an r-Gorenstein labeling for some positive
integer r admits a 1-Gorenstein labeling. Its ray upsets are precisely those
with both shores connected. On an upset or downset, comparability and Hasse
edges give the same connected components, since a comparable pair can be
joined by a saturated chain within that set.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2112_15308

def comparability (P : Type) [PartialOrder P] : SimpleGraph P where
  Adj x y := x < y ∨ y < x
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h.elim (lt_irrefl _) (lt_irrefl _)

noncomputable def sumOn {P : Type} [Fintype P] (φ : P → ℤ) (s : Set P) : ℤ :=
  ∑ x ∈ s.toFinite.toFinset, φ x

def Labeling {P : Type} [Fintype P] [PartialOrder P] (r : ℤ) (φ : P → ℤ) : Prop :=
  (∑ x, φ x) = 0 ∧
    ∀ s : Set P, IsUpperSet s → ((comparability P).induce s).Connected →
      ((comparability P).induce sᶜ).Connected → sumOn φ s = r

theorem main :
    ∀ (P : Type) [Fintype P] [PartialOrder P], (comparability P).Connected →
      ((∃ φ : P → ℤ, Labeling 1 φ) ↔ (∃ r : ℤ, 0 < r ∧ ∃ φ : P → ℤ, Labeling r φ)) := by
  sorry

end OMA.S_arxiv_2112_15308
