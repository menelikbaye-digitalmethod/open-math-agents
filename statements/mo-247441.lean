import Mathlib

/-!
# Class of the locus where two sections are proportional
Source: https://mathoverflow.net/questions/247441

Counterexample in the codimension-zero summand of the Chow ring. Work on
complex projective 3-space, with the product bundle with fiber `ℂ²`. Its
constant sections are global regular sections and generate every fiber.
Fix the projective section given by the first coordinate line. Both the
bundle and the pulled-back O(1) are trivial (the latter is the dual of the
constant line), independently of which vector section is considered.
-/
namespace OMA.S_mo_247441

abbrev X := Projectivization ℂ (Fin 4 → ℂ)
abbrev V := Fin 2 → ℂ

noncomputable def mu (_ : X) : Projectivization ℂ V :=
  Projectivization.mk ℂ ![1, 0] (by intro h; have := congrFun h 0; simp at this)

/-- Adjoining the section vector does not enlarge the given line. -/
def locus (s : X → V) : Set X := {x | s x ∈ (mu x).submodule}

/-- Coefficient of [P³] in the fundamental cycle of a reduced closed locus.
By irreducibility the only codimension-zero component possible is P³ itself,
and in that case its multiplicity is one. There are no rational equivalences
in this top dimension. -/
noncomputable def coeff (Z : Set X) : ℤ := by
  classical
  exact if Z = Set.univ then 1 else 0

/-- With the bundle and projective section fixed, even the codimension-zero
part of the locus class is not constant among the constant global sections.
Thus it cannot be computed from those fixed characteristic data. -/
theorem main : ¬ ∃ a : ℤ, ∀ v : V, coeff (locus (fun _ => v)) = a := by
  sorry

end OMA.S_mo_247441
