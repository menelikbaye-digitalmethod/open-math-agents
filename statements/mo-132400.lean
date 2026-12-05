import Mathlib

/-!
# when upper triangular matrix modulo prime ideals implies upper triangular?

Source: https://mathoverflow.net/questions/132400
Credit: @marcusbuffett

A sufficient condition on the residue matrix is that it be similar to an
upper triangular matrix with pairwise distinct diagonal entries. In that case the original
matrix is even diagonalizable. The coefficient algebra in the question
is a special case of the complete local rings used here.
-/

namespace OMA.S_mo_132400

open IsLocalRing

def Triangularizable {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ P : (Matrix (Fin n) (Fin n) R)ˣ,
    ((P⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ).val * M * P.val).IsUpperTriangular

theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsReduced R] [IsNoetherianRing R]
      [IsAdicComplete (maximalIdeal R) R] (n : ℕ) (M : (Matrix (Fin n) (Fin n) R)ˣ),
      (∀ p : Ideal R, p.IsPrime → p.height = 1 →
        Triangularizable (M.val.map (Ideal.Quotient.mk p))) →
      (∃ (P : (Matrix (Fin n) (Fin n) (ResidueField R))ˣ)
        (U : Matrix (Fin n) (Fin n) (ResidueField R)),
        U.IsUpperTriangular ∧ Function.Injective (fun i => U i i) ∧
          (residue R).mapMatrix M.val = P.val * U * (P⁻¹).val) →
      ∃ (Q : (Matrix (Fin n) (Fin n) R)ˣ) (r : Fin n → R),
        M.val = Q.val * Matrix.diagonal r * (Q⁻¹).val := by
  sorry

end OMA.S_mo_132400
