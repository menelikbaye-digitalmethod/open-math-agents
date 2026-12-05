import Mathlib

/-!
# A361087: Maximum squared inverse distance from the origin to the hyperplane defined by
hypercube points

Source: https://oeis.org/A361087
Credit: @trnorga

For an `n x n` matrix `M` with entries `-1` or `+1`, a nonzero determinant, and `e` the
all-ones vector, the vector `M^(-1) e` is normal to the hyperplane through the `n` hypercube
vertices given by the rows of `M`, so `||M^(-1) e||^2` is the squared inverse distance from the
origin to that hyperplane (up to an overall factor 4, which multiplies every value by the same
constant and so is irrelevant for the conjecture).

The entry's formula is
  a(n) = max_(m in M_n) ||m^(-1) e||^2, where M_n is the set of n x n nonsingular matrices
  with -1/+1 elements and e is the vector of all 1's,
and, because it is not known whether these squared distances are always integers, the sequence
lists their numerators (all known denominators are 1).

The first five terms are a(1), ..., a(5) = 1, 1, 3, 7, 19.

CONJECTURE (Veit Elser, OEIS A361087): the next two terms are 59 and 203, i.e. a(6) = 59 and
a(7) = 203.  Terms 6 and 7 are the only conjectural values in the entry.

Conventions:
- Matrices with entries `-1`/`+1` are indexed by their sign pattern `Fin n × Fin n → Bool`
  (`true` is `+1`), so the maximum below ranges over a finite type and is attained.
- `val M` is `0` on a singular `M`; every nonsingular `M` has `val M > 0` (the identity matrix
  already gives `val = n`), so including the singular patterns does not change the maximum.
- `a n` is the numerator of that maximum, exactly as in the entry.
-/

namespace OMA.S_oeis_a361087

/-- The `n x n` matrix over `ℚ` with entries `1` where the sign pattern is `true` and `-1`
where it is `false`. -/
def matOf {n : ℕ} (f : Fin n × Fin n → Bool) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if f (i, j) then 1 else -1

/-- The matrix obtained from `M` by replacing column `i` with the all-ones vector: the numerator
matrix of Cramer's rule for the solution of `M x = e`. -/
def withColOnes {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  fun r c => if c = i then 1 else M r c

/-- Squared inverse distance `||M^(-1) e||^2`, computed by Cramer's rule as
`sum_i (det (M with column i replaced by ones) / det M)^2`; the value `0` assigned to a singular
`M` is never the maximum. -/
noncomputable def val {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  if M.det = 0 then 0
  else ∑ i : Fin n, ((withColOnes M i).det / M.det) ^ 2

/-- A361087(n): the numerator of the maximum squared inverse distance
`max_(m in M_n) ||m^(-1) e||^2` over the `n x n` matrices with `-1`/`+1` entries. -/
noncomputable def a (n : ℕ) : ℤ :=
  (Finset.max'
      ((Finset.univ : Finset (Fin n × Fin n → Bool)).image (fun f => val (matOf f)))
      (Finset.Nonempty.image Finset.univ_nonempty (fun f => val (matOf f)))).num

/-- Conjecture (OEIS A361087): the next two terms are `59` and `203`. -/
theorem main : a 6 = 59 ∧ a 7 = 203 := by
  sorry

end OMA.S_oeis_a361087
