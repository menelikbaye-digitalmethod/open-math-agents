import Mathlib

/-!
# Conjugacy class of semisimple elements

Source: https://mathoverflow.net/questions/188769
Credit: @pankajarm

What is stated: the answer is no. Take G = SL_6(C) (complex simple; conjugation by it on
sl_6 is the adjoint action, which factors through the adjoint group PGL_6) and G_1 the image
of the faithful representation rho of SL_3(C) on C^3 + (C^3)^*, rho(b) = diag(b, (b^{-1})^T),
a complex simple subgroup with Lie algebra g_1 = drho(sl_3), drho(X) = diag(X, -X^T).
With the traceless diagonal (hence semisimple) matrices D1 = diag(1,1,-2) and
D2 = diag(-1,-1,2), the elements H_1 = drho(D1) and H_2 = drho(D2) of g_1 satisfy:
(1) some alpha in G has alpha H_1 alpha^{-1} = H_2;
(2) no beta in G_1 (that is, no rho(b) with b in SL_3(C)) has beta H_1 beta^{-1} = H_2.
Reading choices: matrices over Fin 3 + Fin 3 are written in block form; the groups are taken
as SL_6 and SL_3 rather than their adjoint quotients, which changes nothing since the adjoint
action on the Lie algebra factors through the adjoint group (the asker's remark that one may
assume adjoint type); rho (b^{-1}) is the inverse of rho b.
Asks left out: none (the question is a single yes/no question; this is a counterexample).
How it is settled: refuted by the explicit counterexample; (1) by a block anti-diagonal
matrix of determinant one, (2) by comparing determinants of the upper left blocks.
-/

namespace OMA.S_mo_188769

open Matrix

/-- The representation of SL_3(C) on C^3 + (C^3)^*. -/
def rho (b : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  fromBlocks (b : Matrix (Fin 3) (Fin 3) ℂ) 0 0
    ((b⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)ᵀ

/-- Its differential on sl_3(C). -/
def drho (X : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  fromBlocks X 0 0 (-Xᵀ)

def D1 : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 1, -2]

def D2 : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![-1, -1, 2]

theorem main :
    (∃ a : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ,
      (a : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) * drho D1 *
        ((a⁻¹ : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ) :
          Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) = drho D2) ∧
    ¬ ∃ b : Matrix.SpecialLinearGroup (Fin 3) ℂ, rho b * drho D1 * rho b⁻¹ = drho D2 := by sorry

end OMA.S_mo_188769
