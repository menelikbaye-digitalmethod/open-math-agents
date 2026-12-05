import Mathlib

/-!
# Block decomposition of the diagonal spin R-matrix

Chenwei Ruan, *Freidel-Maillet type equations on fused K-matrices over the
positive part of $U_q(\widehat{\mathfrak{sl}}_2)$*, Proposition 5.1 and Equation (25).
https://arxiv.org/abs/2512.00819

The diagonal matrix from Definition 3.4 splits into blocks indexed by the
first spin weight, each an integer matrix power of the second spin matrix.
Here m and n are twice the positive half-integral spins, qHalf is q^(1/2),
and the second-spin coordinate comes first in Mathlib's block indexing.
-/

namespace OMA.S_arxiv_2512_00819

def twiceWeight (n : ℕ) (i : Fin (n + 1)) : ℤ :=
  (n : ℤ) - 2 * (i.val : ℤ)

def rHat {F : Type*} [Field F] (qHalf : Fˣ) (m n : ℕ) :
    Matrix (Fin (n + 1) × Fin (m + 1)) (Fin (n + 1) × Fin (m + 1)) F :=
  Matrix.diagonal fun i => (↑(qHalf ^ (twiceWeight m i.2 * twiceWeight n i.1)) : F)

def diagonalWeights {F : Type*} [Field F] (qHalf : Fˣ) (n : ℕ) :
    (Fin (n + 1) → F)ˣ where
  val := fun i => ↑(qHalf ^ twiceWeight n i)
  inv := fun i => ↑((qHalf ^ twiceWeight n i)⁻¹)
  val_inv := by
    ext i
    simp [zpow_ne_zero _ (Units.ne_zero qHalf)]
  inv_val := by
    ext i
    simp [zpow_ne_zero _ (Units.ne_zero qHalf)]

def omega {F : Type*} [Field F] (qHalf : Fˣ) (n : ℕ) :
    (Matrix (Fin (n + 1)) (Fin (n + 1)) F)ˣ :=
  Units.map (Matrix.diagonalRingHom (Fin (n + 1)) F).toMonoidHom (diagonalWeights qHalf n)

theorem main : ∀ {F : Type*} [Field F] [CharZero F]
    (hquadratic : ∀ a : F, ∃ b : F, b ^ 2 = a)
    (q qHalf : Fˣ) (hsqrt : qHalf ^ 2 = q)
    (hroot : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n),
    rHat qHalf m n =
      Matrix.blockDiagonal fun i => ↑(omega qHalf n ^ twiceWeight m i) := by
  sorry

end OMA.S_arxiv_2512_00819
