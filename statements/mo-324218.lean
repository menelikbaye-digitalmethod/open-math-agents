import Mathlib

/-! # Decomposition of the group of Bogoliubov transformations
https://mathoverflow.net/questions/324218

Counterexample with one complex mode. In the vacuum/occupied basis C and D are creation and annihilation. On the doubled one-particle space the real structure is conjugation followed by interchange of coordinates. A section would be a multiplicative unitary lift intertwining both field operators. -/
namespace OMA.S_mo_324218
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def C : M := !![0,0;1,0]
def D : M := !![0,1;0,0]
def good (A : M) : Prop := A * A.conjTranspose = 1 ∧ A 1 1 = star (A 0 0) ∧ A 1 0 = star (A 0 1)
theorem main : ¬ ∃ s : M → M, (∀ A, good A → s A * (s A).conjTranspose = 1) ∧
    (∀ A B, good A → good B → s (A * B) = s A * s B) ∧
    (∀ A, good A → s A * C = (A 0 0 • C + A 1 0 • D) * s A ∧
      s A * D = (A 0 1 • C + A 1 1 • D) * s A) := by sorry
end OMA.S_mo_324218
