import Mathlib
/-! # How to promote a blog?
https://mathoverflow.net/questions/301079

One offer by the focal blog, unanimous consent, refusal giving the original shares. Invitees accept weak improvements (indifference permits consent). Outside blogs' audiences do not change. -/
namespace OMA.S_mo_301079
open Finset
variable {B : Type*} [Fintype B] [DecidableEq B]
def mass (k : B → ℝ) (s : Finset B) := ∑ j ∈ s, k j
def total (k : B → ℝ) := ∑ j, k j
/-- Each of the ten audiences supplies r times its size to nine others; this is the resulting share for a participant. -/
noncomputable def share (k : B → ℝ) (r : ℝ) (s : Finset B) (j : B) :=
 (k j + r * (mass k s - k j)) / (total k + 9*r*mass k s)
def offer (i : B) (s : Finset B) := i ∈ s ∧ s.card = 10
noncomputable def willing (k : B → ℝ) (r : ℝ) (s : Finset B) := ∀ j ∈ s, k j / total k ≤ share k r s j
/-- Screen coalitions by an audience cap, then maximize combined readership among survivors. If none survive, no unanimously acceptable agreement improves the proposer's share. -/
theorem main : ∀ {B : Type} [Fintype B] [DecidableEq B] (i : B) (k : B → ℝ), (∀ j, 0 ≤ k j) → 0 < total k → ∀ r : ℝ, 0 < r →
 (∀ s : Finset B, willing k r s ↔ ∀ j ∈ s, k j * (total k + 9 * mass k s) ≤ total k * mass k s) ∧
 (∀ s t, offer i s → willing k r s → offer i t → willing k r t → (share k r t i ≤ share k r s i ↔ mass k t ≤ mass k s)) ∧
 ((¬ ∃ s, offer i s ∧ willing k r s) ∨ ∃ s, offer i s ∧ willing k r s ∧
  ∀ t, offer i t → willing k r t → mass k t ≤ mass k s ∧ share k r t i ≤ share k r s i) := by sorry
end OMA.S_mo_301079
