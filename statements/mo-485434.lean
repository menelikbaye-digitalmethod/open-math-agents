import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Rat.Cast.Defs

/-!
# Monic recurrences for characteristic polynomials of circular graphs

The (k)-th term is the characteristic polynomial of (k+3) cyclically
arranged blocks. The symmetric integer matrix A gives each diagonal block.
The integer matrix B goes forward one block and its transpose goes backward.
For ordinary bracelet graphs both matrices have entries zero and one and the
diagonal of A is zero. The theorem allows arbitrary integer weights.

The recurrence order is at most three to the rank of B over the rationals.
Source: https://mathoverflow.net/questions/485434.
-/

namespace OMA.S_mo_485434

open Matrix

def circularMatrix {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ) (k : ℕ) :
    Matrix (Fin (k + 3) × Fin d) (Fin (k + 3) × Fin d) ℤ :=
  Matrix.of fun i j =>
    (if j.1 = i.1 then A i.2 j.2 else 0) +
      (if j.1 = i.1 + 1 then B i.2 j.2 else 0) +
      (if i.1 = j.1 + 1 then B j.2 i.2 else 0)

noncomputable def sequence {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ) (k : ℕ) :
    Polynomial ℤ :=
  (circularMatrix A B k).charpoly

def FollowsRecurrence (s : ℕ → Polynomial ℤ) (r : ℕ)
    (coeff : Fin r → Polynomial ℤ) : Prop :=
  ∀ k : ℕ, s (k + r) = ∑ i : Fin r, coeff i * s (k + i.val)

theorem main :
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℤ), A.IsSymm →
      ∃ (r : ℕ) (coeff : Fin r → Polynomial ℤ),
        0 < r ∧ r ≤ 3 ^ (B.map (Int.castRingHom ℚ)).rank ∧
          FollowsRecurrence (sequence A B) r coeff := by
  sorry

end OMA.S_mo_485434

