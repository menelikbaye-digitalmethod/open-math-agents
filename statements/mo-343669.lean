import Mathlib

/-! Differential graded Lie algebra over an ordinary Lie algebra.
Source: https://mathoverflow.net/questions/343669
We use the under-category meaning of “over”: a map from g concentrated
in degree zero to L. Such a map is precisely a Lie map g → L⁰ whose
image consists of cycles. The theorem identifies these with maps to Z⁰(L).
The ordinary Lie structures on nonzero graded pieces are auxiliary and unused:
they can always be taken to have zero bracket. Only the homogeneous `bracket`
below is the dg Lie bracket. This convention keeps the additive structures coherent.
-/

namespace OMA.S_mo_343669

universe u v w

/-- The Koszul sign (-1)^(ij), equal to +1 for even ij. -/
def koszul (R : Type u) [CommRing R] (i j : ℤ) : R := if (i*j)%2 = 0 then 1 else -1

structure DGLie (R : Type u) [CommRing R] (A : ℤ → Type v)
    [∀ n, LieRing (A n)] [∀ n, LieAlgebra R (A n)] where
  bracket : ∀ i j : ℤ, A i →ₗ[R] A j →ₗ[R] A (i + j)
  d : ∀ i : ℤ, A i →ₗ[R] A (i + 1)
  bracket_zero : ∀ x y : A 0, (by simpa only [zero_add] using bracket 0 0 x y : A 0) = ⁅x, y⁆
  square_zero : ∀ i (x : A i), d (i + 1) (d i x) = 0
  /-- [x,y] = -(-1)^(ij)[y,x], hence ordinary antisymmetry in degree zero. -/
  skew : ∀ i j (x : A i) (y : A j),
    bracket i j x y = (-koszul R i j) •
      (by simpa only [add_comm j i] using bracket j i y x : A (i + j))
  jacobi : ∀ i j k (x : A i) (y : A j) (z : A k),
    bracket i (j + k) x (bracket j k y z) =
      (by simpa only [add_assoc] using bracket (i + j) k (bracket i j x y) z : A (i + (j + k))) +
      koszul R i j •
        (by simpa only [add_left_comm j i k] using bracket j (i + k) y (bracket i k x z) : A (i + (j + k)))
  leibniz : ∀ i j (x : A i) (y : A j),
    d (i + j) (bracket i j x y) =
      (by simpa only [add_assoc, add_comm (1 : ℤ) j] using bracket (i + 1) j (d i x) y : A (i + j + 1)) +
      koszul R i 1 •
        (by simpa only [add_assoc] using bracket i (j + 1) x (d j y) : A (i + j + 1))

theorem main : ∀ (R : Type u) [CommRing R] (A : ℤ → Type v)
    [∀ n, LieRing (A n)] [∀ n, LieAlgebra R (A n)] (L : DGLie R A)
    (g : Type w) [LieRing g] [LieAlgebra R g],
    ∃ Z : LieSubalgebra R (A 0), (∀ x : A 0, x ∈ Z ↔ L.d 0 x = 0) ∧
      ∃ e : {f : g →ₗ⁅R⁆ A 0 // ∀ x, L.d 0 (f x) = 0} ≃ (g →ₗ⁅R⁆ Z),
        ∀ f x, ((e f x : Z) : A 0) = f.val x := by sorry

end OMA.S_mo_343669
