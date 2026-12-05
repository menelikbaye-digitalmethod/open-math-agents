import Mathlib

/-!
# Groups with many representations but no unitary ones

Source: https://mathoverflow.net/questions/506981
Credit: @petepp2

Is there an infinite finitely presented group `Γ` with both of the following properties?
- `Γ` has a non-rigid representation into `GL_n(ℂ)` for some `n`.
- Every finite-dimensional unitary representation of `Γ` has finite image.

A representation `ρ` is non-rigid if it can be deformed continuously through representations that
are not conjugate to `ρ`. We encode this by a family `ρ_t`, `t ∈ ℝ`, depending continuously on `t`
for each group element, with `ρ_0 = ρ` and `ρ_t` not conjugate to `ρ` for arbitrarily small `t`.
We state the positive answer.
-/

namespace OMA.S_mo_506981

/-- `ρ` can be deformed through non-conjugate representations. -/
def NonRigid {Γ : Type} [Group Γ] {n : ℕ} (ρ : Γ →* GL (Fin n) ℂ) : Prop :=
  ∃ r : ℝ → (Γ →* GL (Fin n) ℂ), r 0 = ρ ∧
    (∀ g : Γ, Continuous fun t => ((r t g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, |t| < ε ∧
      ¬ ∃ P : GL (Fin n) ℂ, ∀ g : Γ, r t g = P * ρ g * P⁻¹

/-- MathOverflow 506981: such a group exists. -/
theorem main : ∃ (Γ : Type) (_ : Group Γ), Infinite Γ ∧ Group.IsFinitelyPresented Γ ∧
    (∃ (n : ℕ) (ρ : Γ →* GL (Fin n) ℂ), NonRigid ρ) ∧
    ∀ (m : ℕ) (σ : Γ →* Matrix.unitaryGroup (Fin m) ℂ), (Set.range σ).Finite := by
  sorry

end OMA.S_mo_506981
