import Mathlib

/-!
# Apparent absence of roots of weight enumerator of random binary codes near x=i

Source: https://mathoverflow.net/questions/513649
Credit: @zarnab222-dev

For m a multiple of 4 the source considers the [2m, m] binary code with generator matrix
[A_m, I_m], where A_m is the all-ones m x m matrix except for zeros in the first 3 entries of the
first row and in the last m-3 entries of the second row, and asserts: The weight enumerator is
p(x) = 1/2 (((1+x)^(m-2) + (1-x)^(m-2)) (1+x^4+x^(m-2)+x^(m+2))
           + ((1+x)^(m-2) - (1-x)^(m-2)) (x^2+x^4+x^(m-2)+x^m)).
This states that formula for every positive multiple m of 4, as an identity in Q[X]. The code
is the set of products c G (row vector c in (ZMod 2)^m times the generator matrix G, whose
columns 0..m-1 form A_m and columns m..2m-1 form I_m), and the weight enumerator is the sum over
codewords w of X^(number of nonzero coordinates of w). The source's further assertion about a
root near i is not part of this statement.
-/

namespace OMA.S_mo_513649

open Polynomial

/-- The generator matrix [A_m, I_m]. -/
def G (m : ℕ) : Matrix (Fin m) (Fin (m + m)) (ZMod 2) := fun r j =>
  if j.val < m then
    (if r.val = 0 then (if j.val < 3 then 0 else 1)
     else if r.val = 1 then (if j.val < 3 then 1 else 0) else 1)
  else (if j.val = m + r.val then 1 else 0)

/-- Hamming weight. -/
def weight {n : ℕ} (w : Fin n → ZMod 2) : ℕ := (Finset.univ.filter (fun j => w j ≠ 0)).card

/-- The code spanned by the rows of `G m`. -/
def code (m : ℕ) : Finset (Fin (m + m) → ZMod 2) :=
  Finset.univ.image (fun c : Fin m → ZMod 2 => Matrix.vecMul c (G m))

/-- The weight enumerator of the code. -/
noncomputable def weightEnum (m : ℕ) : ℚ[X] := ∑ w ∈ code m, X ^ weight w

theorem main : ∀ m : ℕ, 0 < m → 4 ∣ m →
    weightEnum m = C (1 / 2 : ℚ) *
      (((1 + X) ^ (m - 2) + (1 - X) ^ (m - 2)) * (1 + X ^ 4 + X ^ (m - 2) + X ^ (m + 2)) +
        ((1 + X) ^ (m - 2) - (1 - X) ^ (m - 2)) * (X ^ 2 + X ^ 4 + X ^ (m - 2) + X ^ m)) := by
  sorry

end OMA.S_mo_513649
