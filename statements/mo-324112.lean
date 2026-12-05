import Mathlib
/-!
# Finding Laguerre weights for a prescribed mass vector
Source: https://mathoverflow.net/questions/324112
Credit: @RGerhardt-Pressmind
The measure formulation includes all smooth probability densities in the question.
Subtracting the unweighted envelope inside the dual avoids a moment hypothesis.
-/
namespace OMA.S_mo_324112
open MeasureTheory
noncomputable section
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev W (n : ℕ) := Fin n → ℝ
structure Instance (d n : ℕ) where
  site : Fin n → E d
  distinct : Function.Injective site
  μ : Measure (E d)
  prob : IsProbabilityMeasure μ
  ac : μ ≪ volume
  α : W n
  positive : ∀ i, 0 < α i
  total : ∑ i, α i = 1
def cell {d n} (P : Instance d n) (w : W n) (i : Fin n) : Set (E d) :=
  {x | ∀ j, dist x (P.site i)^2 - w i ≤ dist x (P.site j)^2-w j}
def mass {d n} (P : Instance d n) (w : W n) (i : Fin n) := P.μ.real (cell P w i)
def profile {d n} (P : Instance d n) (w : W n) (i : Fin n) (s : ℝ) :=
  mass P (Function.update w i s) i
def balanced {d n} (P : Instance d n) (w : W n) : Prop := ∀ i, mass P w i=P.α i
def lowerEnvelope {d n} (P : Instance d n) (w : W n) (x : E d) :=
  ⨅ i : Fin n, dist x (P.site i)^2-w i
def dual {d n} (P : Instance d n) (w : W n) :=
  (∑ i, P.α i*w i) + ∫ x, lowerEnvelope P w x - lowerEnvelope P 0 x ∂P.μ
def optimum {d n} (P : Instance d n) (w : W n) : Prop := ∀ v, dual P v ≤ dual P w
def loss {d n} (P : Instance d n) (w : W n) (i : Fin n) (s : ℝ) :=
  ∫ u in (w i)..s, profile P w i u-P.α i
theorem main :
  ∀ (d n : ℕ), 0 < d → 1 < n → ∀ P : Instance d n,
  (∃ w, optimum P w ∧ balanced P w) ∧ (∀ w, optimum P w → balanced P w) ∧
  (∀ w, balanced P w ↔ ∀ i s, 0 ≤ loss P w i s) := by
  sorry
end
end OMA.S_mo_324112
