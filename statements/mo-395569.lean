import Mathlib

open MeasureTheory

namespace OMA.S_mo_395569

/-- A smooth (`C^∞`) real-valued function compactly supported inside an open set `Ω ⊆ ℝ`. -/
def IsTestFun (Ω : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `du ∈ L²(Ω)` is the weak derivative of `u ∈ L²(Ω)` on `Ω ⊆ ℝ` if integration by parts holds
against every smooth compactly supported test function on `Ω`. -/
def IsWeakDeriv (Ω : Set ℝ)
    (u du : Lp ℝ 2 (volume.restrict Ω)) : Prop :=
  ∀ φ : ℝ → ℝ, IsTestFun Ω φ →
    ∫ x in Ω, u x * deriv φ x = -(∫ x in Ω, du x * φ x)

/-- The Sobolev space `H¹(Ω)` on an open subset `Ω ⊆ ℝ`: pairs `(u, u') ∈ L²(Ω) × L²(Ω)` where
`u'` is the weak derivative of `u` on `Ω`. -/
structure H1 (Ω : Set ℝ) where
  val : Lp ℝ 2 (volume.restrict Ω)
  dval : Lp ℝ 2 (volume.restrict Ω)
  weakDeriv : IsWeakDeriv Ω val dval

/-- The standard Hilbert-space `H¹(Ω)` norm `√(‖u‖²_{L²(Ω)} + ‖u'‖²_{L²(Ω)})`. -/
noncomputable def h1Norm {Ω : Set ℝ} (u : H1 Ω) : ℝ :=
  Real.sqrt (‖u.val‖ ^ 2 + ‖u.dval‖ ^ 2)

/-- Membership in `H¹₀(Ω)`, defined as the `H¹(Ω)`-closure of `C_c^∞(Ω)`. -/
def InH10 (Ω : Set ℝ) (u : H1 Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ φ : ℝ → ℝ, IsTestFun Ω φ ∧
      (∫ x in Ω, (u.val x - φ x) ^ 2) + (∫ x in Ω, (u.dval x - deriv φ x) ^ 2) < ε ^ 2

/-- MathOverflow #395569: There exists a nonempty bounded open subset `Ω ⊆ ℝ` such that the
Sobolev embedding `H¹₀(Ω) ↪ L²(Ω)` is compact (the `L²(Ω)`-image of the closed unit ball of
`H¹₀(Ω)` has compact closure), while the Sobolev embedding `H¹(Ω) ↪ L²(Ω)` is not compact (the
`L²(Ω)`-image of the closed unit ball of `H¹(Ω)` does not have compact closure). -/
theorem main :
    ∃ Ω : Set ℝ, IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
      IsCompact (closure (H1.val '' {u : H1 Ω | InH10 Ω u ∧ h1Norm u ≤ 1})) ∧
      ¬ IsCompact (closure (H1.val '' {u : H1 Ω | h1Norm u ≤ 1})) := by
  sorry

end OMA.S_mo_395569
