import Mathlib

noncomputable section
namespace OMA.S_mo_473254

/-- The modular group in its faithful projective action on the upper half-plane. -/
abbrev Modular := (MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin 2) ℤ)
  UpperHalfPlane).range

/-- The image of the integral translation by one. -/
def translation : Modular :=
  ⟨MulAction.toPermHom _ _ ModularGroup.T, ⟨ModularGroup.T, rfl⟩⟩

def cusp (Γ : Subgroup Modular) : Subgroup Γ :=
  (Subgroup.zpowers translation).comap Γ.subtype

noncomputable def pTerm (Γ : Subgroup Modular) (o : UpperHalfPlane) (s : ℝ) (g : Γ) : ℝ :=
  Real.exp (-s * dist o (g.val.val o))

/-- Use inverses on right-multiplication classes, i.e. evaluate on the
corresponding left-multiplication classes, on which the height is invariant. -/
noncomputable def qTerm (Γ : Subgroup Modular) (o : UpperHalfPlane) (s : ℝ)
    (g : Γ ⧸ cusp Γ) : ℝ :=
  ((g.out⁻¹ : Γ).val.val o).im ^ s

noncomputable def abscissa {ι : Type*} (f : ℝ → ι → ℝ) : EReal :=
  sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ Summable (f s)}

/-- Critical exponent for groups with parabolics.
Source: https://mathoverflow.net/questions/473254

The proposed equality of abscissae and agreement of convergence at the
critical exponent, for subgroups of the modular group. -/
theorem main : ∀ (Γ : Subgroup Modular) (o : UpperHalfPlane),
    abscissa (pTerm Γ o) = abscissa (qTerm Γ o) ∧
    ∀ δ : ℝ, abscissa (pTerm Γ o) = (δ : EReal) →
      (Summable (pTerm Γ o δ) ↔ Summable (qTerm Γ o δ)) := by
  sorry

end OMA.S_mo_473254
