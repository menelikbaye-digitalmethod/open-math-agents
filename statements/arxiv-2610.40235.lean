import Mathlib

/-!
# Laurent matrix identity for the chiral Pauli construction

Bowen Yang, *Three-dimensional QCA that are not stably circuits*,
the two-sided product identity in Lemma 6.3, equations (4)–(5).
https://arxiv.org/abs/2610.40235

The explicit two-by-two Laurent polynomial matrices N and N′ multiply to
four times the identity in both orders. This is the algebraic identity
used to construct the inverse of the chiral matrix M.
-/

noncomputable section

namespace OMA.S_arxiv_2610_40235

abbrev Laurent (p : ℕ) := AddMonoidAlgebra (ZMod p) (ℤ × ℤ)

def monomial (p : ℕ) (i j : ℤ) : Laurent p :=
  AddMonoidAlgebra.single (i, j) 1

def chiral (p : ℕ) : Matrix (Fin 2) (Fin 2) (Laurent p) :=
  let x := monomial p 1 0
  let xInv := monomial p (-1) 0
  let y := monomial p 0 1
  let yInv := monomial p 0 (-1)
  !![y - yInv, xInv * y + xInv + y - 1;
     -(x * yInv) - x - yInv + 1, xInv - x]

def chiralAdjugate (p : ℕ) : Matrix (Fin 2) (Fin 2) (Laurent p) :=
  let x := monomial p 1 0
  let xInv := monomial p (-1) 0
  let y := monomial p 0 1
  let yInv := monomial p 0 (-1)
  !![xInv - x, -(xInv * y + xInv + y - 1);
     x * yInv + x + yInv - 1, y - yInv]

theorem main :
    ∀ (p : ℕ) (_hp : p.Prime) (_hodd : Odd p),
      chiral p * chiralAdjugate p = 4 • (1 : Matrix (Fin 2) (Fin 2) (Laurent p)) ∧
      chiralAdjugate p * chiral p = 4 • (1 : Matrix (Fin 2) (Fin 2) (Laurent p)) := by
  sorry

end OMA.S_arxiv_2610_40235
