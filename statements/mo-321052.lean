import Mathlib
/-! # The symmetric power of a tensor product
https://mathoverflow.net/questions/321052

Necessary well-definedness of the proposed final map, for its (2,1) component.
Use basis coordinates on the third tensor powers of two copies of ℚ³.
-/
namespace OMA.S_mo_321052
abbrev I := Fin 3
abbrev Word := I → I
abbrev P := Equiv.Perm I
abbrev V := I → ℚ
abbrev T := Word → Word → ℚ
def pureCoord (v : I → V) (p : P) (a : Word) : ℚ := ∏ i, v (p i) (a i)
def diagonal (v w : I → V) : T := fun a b => (∑ p : P, pureCoord v p a * pureCoord w p b) / 6
/-- Row symmetrization and column antisymmetrization for the tableau 01/2. -/
def young (v : I → V) (a : Word) : ℚ :=
  pureCoord v 1 a + pureCoord v (Equiv.swap 0 1) a - pureCoord v (Equiv.swap 0 2) a - pureCoord v ((Equiv.swap 0 1) * (Equiv.swap 0 2)) a
 theorem main : ∃ F : T → T, ∀ v w : I → V, F (diagonal v w) = fun a b => young v a * young w b := by sorry
end OMA.S_mo_321052
