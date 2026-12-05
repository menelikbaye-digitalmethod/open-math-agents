import Mathlib

/-!
# Questions related to determinants of polynomials in terms of cross-ratios of their roots

Source: https://mathoverflow.net/questions/488028
Credit: @zarnab222-dev

The asker defines, for points psi_ij of CP^1 (i, j distinct, psi_ij different from psi_ji), the linear forms
p_ij(t) = u t - v for psi_ij = [u : v], the products p_i = prod_(j /= i) p_ij and p~_i = prod_(j /= i) p_ji, the
matrices A, A~ whose j-th columns hold the coefficients of p_j, p~_j, the normalisations D = det A / beta and
D~ = det A~ / beta~, and the cross-ratios C_(ij,kl). The source says: For example, if n = 4, I conjecture the
following formula, D + D~ = (a sum of ten products of three cross-ratios). This file states exactly that n = 4
formula. Conventions: indices are 0-based (Lean index i is the source index i + 1); a point is given by any
homogeneous coordinates (u i j, v i j); det(p, q) is the 2 by 2 determinant with columns the coefficient vectors
(u, -v) of p and q; the row k of A holds the coefficient of t^k (the source does not fix the row order, and
reversing the four rows does not change a 4 by 4 determinant). The diagonal values u i i, v i i are unused.
The hypothesis psi_ij /= psi_ji is det(p_ij, p_ji) /= 0.
-/

namespace OMA.S_mo_488028

open Polynomial

/-- The linear form `u t - v` attached to the point `psi_ij = [u i j : v i j]`. -/
noncomputable def lin (u v : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) : ℂ[X] := C (u i j) * X - C (v i j)

/-- `p_i = prod over j /= i of p_ij`. -/
noncomputable def pp (u v : Fin 4 → Fin 4 → ℂ) (i : Fin 4) : ℂ[X] :=
  ∏ j : Fin 4, if j = i then 1 else lin u v i j

/-- `p~_i = prod over j /= i of p_ji`. -/
noncomputable def pt (u v : Fin 4 → Fin 4 → ℂ) (i : Fin 4) : ℂ[X] :=
  ∏ j : Fin 4, if j = i then 1 else lin u v j i

/-- The matrix `A`: column `j` holds the coefficients of `p_j`, row `k` the coefficient of `t ^ k`. -/
noncomputable def A (u v : Fin 4 → Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun k j => (pp u v j).coeff k

/-- The matrix `A~`: column `j` holds the coefficients of `p~_j`. -/
noncomputable def At (u v : Fin 4 → Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun k j => (pt u v j).coeff k

/-- `det(p_ij, p_kl)`: the 2 by 2 determinant with columns `(u i j, -v i j)` and `(u k l, -v k l)`. -/
noncomputable def dt (u v : Fin 4 → Fin 4 → ℂ) (i j k l : Fin 4) : ℂ := u i j * (-v k l) - u k l * (-v i j)

/-- `beta = prod over i < j of det(p_ij, p_ji)`. -/
noncomputable def beta (u v : Fin 4 → Fin 4 → ℂ) : ℂ := ∏ i : Fin 4, ∏ j : Fin 4, if i < j then dt u v i j j i else 1

/-- `beta~ = prod over i < j of det(p_ji, p_ij)`. -/
noncomputable def betat (u v : Fin 4 → Fin 4 → ℂ) : ℂ := ∏ i : Fin 4, ∏ j : Fin 4, if i < j then dt u v j i i j else 1

/-- `D = det A / beta`. -/
noncomputable def D (u v : Fin 4 → Fin 4 → ℂ) : ℂ := (A u v).det / beta u v

/-- `D~ = det A~ / beta~`. -/
noncomputable def Dt (u v : Fin 4 → Fin 4 → ℂ) : ℂ := (At u v).det / betat u v

/-- The cross-ratio `C_(ij,kl) = det(p_ij,p_kl) det(p_ji,p_lk) / (det(p_ij,p_ji) det(p_kl,p_lk))`. -/
noncomputable def Cr (u v : Fin 4 → Fin 4 → ℂ) (i j k l : Fin 4) : ℂ :=
  dt u v i j k l * dt u v j i l k / (dt u v i j j i * dt u v k l l k)

theorem main : ∀ u v : Fin 4 → Fin 4 → ℂ, (∀ i j : Fin 4, i ≠ j → dt u v i j j i ≠ 0) →
    D u v + Dt u v =
        (Cr u v 1 0 0 2) * (Cr u v 2 1 1 3) * (Cr u v 0 3 3 2)
        + (Cr u v 1 0 0 2) * (Cr u v 1 2 2 3) * (Cr u v 0 3 3 1)
        + (Cr u v 1 0 0 3) * (Cr u v 2 1 1 3) * (Cr u v 0 2 2 3)
        + (Cr u v 1 0 0 3) * (Cr u v 0 2 2 1) * (Cr u v 1 3 3 2)
        + (Cr u v 2 0 0 3) * (Cr u v 0 1 1 2) * (Cr u v 1 3 3 2)
        + (Cr u v 2 0 0 3) * (Cr u v 0 1 1 3) * (Cr u v 1 2 2 3)
        + (Cr u v 0 1 1 2) * (Cr u v 0 2 2 3) * (Cr u v 0 3 3 1)
        + (Cr u v 0 1 1 3) * (Cr u v 0 2 2 1) * (Cr u v 0 3 3 2)
        - (Cr u v 0 1 2 3) * (Cr u v 1 2 0 3) * (Cr u v 2 0 1 3)
        - (Cr u v 0 1 3 2) * (Cr u v 1 2 3 0) * (Cr u v 2 0 3 1) := by
  sorry

end OMA.S_mo_488028
