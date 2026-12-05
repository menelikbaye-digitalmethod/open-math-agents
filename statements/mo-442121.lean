import Mathlib

/-!
# Finite algebras with finitely many automorphisms

Source: https://mathoverflow.net/questions/442121
Credit: @pankajarm

What is stated: for a field K and a commutative K-algebra A that is finite dimensional over K
and reduced (no nonzero nilpotent elements), the group of K-algebra automorphisms of A is finite.
Equivalently: every finite algebra over a field with infinitely many automorphisms (such as the
dual numbers over an infinite field, the example of the question) is non-reduced. This answers
yes to the question whether the examples with infinite automorphism group must all involve some
non-reducedness of the rings.
Reading choices: the base B is a field K, which is the case of the fibres and of all the examples
in the question (Galois field extensions, dual numbers over an infinite field k); finite locally
free over a field is finite dimensional; the automorphism group is the abstract group of
K-algebra automorphisms `A ≃ₐ[K] A`, as in the example of the dual numbers over an infinite
field; non-reducedness is `¬ IsReduced A`, stated here in the contrapositive form.
Asks left out: the general characterisation of when the automorphism group (scheme) of a finite
locally free algebra over a general base is finite or unramified, the description of the locus in
the base, and the moduli stack of stable algebras. (For the automorphism group scheme one has to
replace reduced by geometrically reduced; that refinement is not treated.)
How it is settled: proved in the proof file. A is Artinian and reduced, so it embeds in the finite
product of its residue fields; hence a nonzero polynomial over K has finitely many roots in A,
and an automorphism is determined by the images of a basis, each a root of a minimal polynomial.
-/

namespace OMA.S_mo_442121

theorem main : ∀ (K : Type*) [Field K] (A : Type*) [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [IsReduced A], Finite (A ≃ₐ[K] A) := by sorry

end OMA.S_mo_442121
