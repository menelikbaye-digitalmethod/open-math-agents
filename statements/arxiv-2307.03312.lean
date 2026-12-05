import Mathlib

/-!
# The homogenized slowness polynomial in two dimensions

Maarten V. de Hoop, Joonas Ilmavirta, Matti Lassas, and Anthony Várilly-Alvarado,
*Reconstruction of anisotropic stiffness tensors from partial data around one polarization*,
equations (11) and (14).
https://arxiv.org/abs/2307.03312

The six Voigt parameters define a symmetric Christoffel matrix. Its homogenized
slowness polynomial is the determinant after subtracting the square of the
homogenizing variable from each diagonal entry. The identity gives all nine
terms of its quartic expansion and applies in particular to the universal
polynomial ring in the parameters and coordinates.
-/

namespace OMA.S_arxiv_2307_03312

theorem main : ∀ {R : Type*} [CommRing R]
    (b11 b12 b13 b22 b23 b33 p0 p1 p2 : R),
    (!![b11 * p1 ^ 2 + 2 * b13 * p1 * p2 + b33 * p2 ^ 2,
         b13 * p1 ^ 2 + (b33 + b12) * p1 * p2 + b23 * p2 ^ 2;
         b13 * p1 ^ 2 + (b33 + b12) * p1 * p2 + b23 * p2 ^ 2,
         b33 * p1 ^ 2 + 2 * b23 * p1 * p2 + b22 * p2 ^ 2] -
       p0 ^ 2 • (1 : Matrix (Fin 2) (Fin 2) R)).det =
      (b11 * b33 - b13 ^ 2) * p1 ^ 4 +
      2 * (b11 * b23 - b12 * b13) * p1 ^ 3 * p2 +
      (b11 * b22 - b12 ^ 2 - 2 * b12 * b33 + 2 * b13 * b23) * p1 ^ 2 * p2 ^ 2 -
      (b11 + b33) * p1 ^ 2 * p0 ^ 2 +
      2 * (b13 * b22 - b12 * b23) * p1 * p2 ^ 3 -
      2 * (b13 + b23) * p1 * p2 * p0 ^ 2 +
      (b22 * b33 - b23 ^ 2) * p2 ^ 4 -
      (b22 + b33) * p2 ^ 2 * p0 ^ 2 + p0 ^ 4 := by
  sorry

end OMA.S_arxiv_2307_03312
