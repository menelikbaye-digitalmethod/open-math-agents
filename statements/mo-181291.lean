import Mathlib
/-! # Testing membership in a cluster algebra
https://mathoverflow.net/questions/181291

Rank-one partial test. The only exchange is x ↔ (1+y)/x, so these two variables generate the algebra over ℤ[y]. For a single negative Laurent term the test is exact.
-/
namespace OMA.S_mo_181291
abbrev R := Polynomial ℤ
abbrev L := LaurentPolynomial R
noncomputable def q : R := 1 + Polynomial.X
noncomputable def cluster : Subalgebra R L := Algebra.adjoin R {AddMonoidAlgebra.single 1 1, AddMonoidAlgebra.single (-1) q}
theorem main : ∀ (n : ℕ) (a : R), AddMonoidAlgebra.single (-(n : ℤ)) a ∈ cluster ↔ q ^ n ∣ a := by sorry
end OMA.S_mo_181291
