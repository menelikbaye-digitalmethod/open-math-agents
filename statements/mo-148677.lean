import Mathlib

/-!
# Fully Homomorphic Error Correction?

Source: https://mathoverflow.net/questions/148677
Credit: @xor2k

The question reads:
  Consider a field F. Suppose we have two vectors a,b in F^n, and an invertible matrix G in
  F^(n x n). Let c in F^n be the point-wise product of a and b, that is, c_i=a_ib_i. Let x=Ga,
  y=Gb, and z=Gc (so x,y,z in F^n).
  Let D in F^(n x n) be the outer product of x and y, that is D_(i,j)=x_iy_j.
  Question: Can the z_i be expressed as a linear combination of the D_(i,j)?
  If it helps, feel free to assume the field F is finite.

The context of the post (multiplicatively homomorphic codes with generator matrix G) makes clear
that the coefficients of the linear combination may depend on G (and on i) but not on the
message vectors a and b. What is stated: the answer yes, for every field F (finite or not),
every n and every invertible G there are coefficients lam i j k in F such that for all a, b and
all i, z_i is the sum over j, k of lam i j k * D_(j,k).

Conventions:
* Vectors in F^n are functions `Fin n → F`, matrices are `Matrix (Fin n) (Fin n) F`;
  `G.mulVec a` is the matrix-vector product G a and `a * b` the point-wise product.
* Invertible means `IsUnit G`.
-/

namespace OMA.S_mo_148677

/-- For every invertible `G` there are coefficients, independent of the vectors `a` and `b`,
expressing each entry of `z = G (a * b)` as a linear combination of the entries
`D j k = x j * y k` of the outer product of `x = G a` and `y = G b`. -/
theorem main :
    ∀ (F : Type) [Field F] (n : ℕ) (G : Matrix (Fin n) (Fin n) F), IsUnit G →
      ∃ lam : Fin n → Fin n → Fin n → F, ∀ (a b : Fin n → F) (i : Fin n),
        G.mulVec (a * b) i = ∑ j, ∑ k, lam i j k * (G.mulVec a j * G.mulVec b k) := by
  sorry

end OMA.S_mo_148677
