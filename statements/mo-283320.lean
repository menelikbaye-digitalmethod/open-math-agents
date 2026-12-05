import Mathlib

/-!
# Representation theory of SU(2) as a discrete group

Source: https://mathoverflow.net/questions/283320
Credit: @pankajarm

What is stated: question (1), answered yes. There is a group homomorphism rho from SU(2), taken as
an abstract group (no topology is used), to SL_2(C) which is injective and which is not conjugate
to the inclusion: there is no invertible complex 2 x 2 matrix P with rho(g) = P g P^(-1) for all g
in SU(2).
Reading choices: SU(2) is Matrix.specialUnitaryGroup (Fin 2) C and a 2-dimensional representation
into SL_2(C) is a monoid (equivalently group) homomorphism into Matrix.SpecialLinearGroup (Fin 2) C;
no continuity is imposed, which is the point of the discrete group. Conjugate means conjugate by an
element of GL_2(C) (this is the same as conjugacy by SL_2(C), since scalars act trivially). The
trivial representation would already be a literal example, so the statement asks in addition that
rho be injective (faithful), which is the non-degenerate reading of the question.
Asks left out: questions (2) (conditions forcing continuity) and (3) (description of all
irreducible representations of the discrete group).
How it is settled: proved in the proof file; rho applies entrywise a field automorphism of C sending
sqrt 2 to - sqrt 2, and the trace sqrt 2 of diag(e^(i pi/4), e^(-i pi/4)) is not preserved.
-/

namespace OMA.S_mo_283320

theorem main : ∃ ρ : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
    Function.Injective ρ ∧
    ¬ ∃ P : GL (Fin 2) ℂ, ∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        (P : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) *
          ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by sorry

end OMA.S_mo_283320
