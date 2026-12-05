import Mathlib

/-! Original question: https://mathoverflow.net/questions/336712 -/
namespace OMA.S_mo_336712

/-- A fixed nonzero nilpotent matrix of Jordan type (2,1). -/
def target (F : Type*) [Field F] : Matrix (Fin 3) (Fin 3) F := !![0,0,1; 0,0,0; 0,0,0]

/-- The affine coordinates on its square-root fiber. -/
def root {F : Type*} [Field F] (u : Fˣ) (z : F) : Matrix (Fin 3) (Fin 3) F :=
  !![0,(u : F),z; 0,0,((u⁻¹ : Fˣ) : F); 0,0,0]

theorem main : ∀ (F : Type) [Field F] (A : Matrix (Fin 3) (Fin 3) F),
  A^2 = target F ↔ ∃! p : Fˣ × F, A = root p.1 p.2 := by
  sorry

end OMA.S_mo_336712
