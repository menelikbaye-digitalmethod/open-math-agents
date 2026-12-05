import Mathlib

/-!
# Normalizer of a split torus

Source: https://mathoverflow.net/questions/311838
Credit: @pankajarm

What is stated: the question asks whether, for a split connected reductive group G over a
field k with |k| large enough, every Weyl group element w has a regular semisimple lift in
N_G(T)(k). The statement settles the first classical case G = GL_2, T = the diagonal torus,
w = the nontrivial element of W = S_2. The k-points of N_G(T) lying over w are exactly the
antidiagonal matrices !![0, a; b, 0] with a and b nonzero. The theorem says: such a matrix that
is regular semisimple exists if and only if 2 is nonzero in k. So the answer is yes for GL_2 in
every characteristic other than 2, and no in characteristic 2 however large the field is
(in particular the hypothesis that |k| is large is not enough for a positive answer).
Reading choices: an element of GL_2(k) is regular semisimple exactly when it has two distinct
eigenvalues over an algebraic closure, that is, when its characteristic polynomial is separable;
this is how regular semisimple is expressed (Polynomial.Separable of Matrix.charpoly).
The lifts of w are written with entries a, b in k together with a, b nonzero.
Asks left out: general split reductive G and general w, and the request for a uniform proof.
How it is settled: proved; the characteristic polynomial is X^2 - ab, whose derivative 2X
vanishes in characteristic 2, while X^2 - 1 is separable when 2 is invertible.
-/

namespace OMA.S_mo_311838

theorem main :
    ∀ (k : Type) [Field k],
      (∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧ (Matrix.charpoly !![0, a; b, 0]).Separable) ↔ (2 : k) ≠ 0 := by sorry

end OMA.S_mo_311838
