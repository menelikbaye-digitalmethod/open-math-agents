import Mathlib

/-!
# A countable amenable dense subgroup of the unitary group of ℓ²

Source: https://mathoverflow.net/questions/248420
Credit: @petepp2

Does the unitary group `U(ℓ²ℕ)`, with the strong operator topology, contain a countable dense
subgroup which is amenable as a discrete group?

We write density in the strong operator topology explicitly: every unitary `U` can be
approximated by an element of the subgroup on any finite set of vectors. For countable groups,
amenability is equivalent to the Følner condition, which is the form we use. We state the
positive answer.
-/

namespace OMA.S_mo_248420

/-- The Hilbert space `ℓ²(ℕ)`. -/
noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

open Classical in
/-- Følner condition (equivalent to amenability for countable discrete groups). -/
def Folner (G : Type) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ s ∈ S, (((F.image (s * ·)) \ F).card : ℝ) ≤ ε * F.card

/-- `Γ` is dense in the unitary group for the strong operator topology. -/
noncomputable def SOTDense (Γ : Subgroup (unitary (H →L[ℂ] H))) : Prop :=
  ∀ (U : unitary (H →L[ℂ] H)) (v : Finset H) (ε : ℝ), 0 < ε → ∃ g ∈ Γ, ∀ w ∈ v,
    ‖((g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) w - ((U : unitary (H →L[ℂ] H)) : H →L[ℂ] H) w‖ < ε

/-- MathOverflow 248420: `U(ℓ²ℕ)` has a countable, amenable, SOT-dense subgroup. -/
theorem main : ∃ Γ : Subgroup (unitary (H →L[ℂ] H)), Countable Γ ∧ Folner Γ ∧ SOTDense Γ := by
  sorry

end OMA.S_mo_248420
