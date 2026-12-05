import Mathlib

/-!
# Trace-zero proportion in the mod-five matrix group

Luís Dieulefait, Josep González, and Joan-C. Lario,
*Modular forms of CM type mod ℓ*, Remark 7.4.
https://arxiv.org/abs/2505.16529

Three quarters of the elements in the concrete matrix group of Section 7 have trace
zero. The generators have orders eight and two, so their nonnegative words give
the same subgroup of invertible matrices as words allowing inverses.
-/

namespace OMA.S_arxiv_2505_16529

abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 5)

def a : Mat := !![0, 1; 2, 0]
def b : Mat := !![4, 0; 0, 1]

def G : Submonoid Mat := Submonoid.closure {a, b}

theorem main :
    4 * {m ∈ (G : Set Mat) | Matrix.trace m = 0}.ncard = 3 * (G : Set Mat).ncard := by
  sorry

end OMA.S_arxiv_2505_16529
