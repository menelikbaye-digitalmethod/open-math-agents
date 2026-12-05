import Mathlib

/-!
# Parametrizing polynomials with given Galois group

Source: https://mathoverflow.net/questions/455832
Credit: @pankajarm

What is stated: for a subgroup G of S_n the question takes the set E of polynomials of degree n
in K[x] with Galois group contained in G, views E inside K^(n+1) through the n+1 coefficients,
and first asks: is the Zariski closure of E always of dimension n+1? The answer is yes, in the
strong form that E is Zariski dense in K^(n+1): `main` says that for every infinite field K,
every n and every subgroup G of S_n, a polynomial F in n+1 variables that vanishes at the
coefficient vector (p_0, ..., p_n) of every p in E is the zero polynomial. So the Zariski
closure of E is all of K^(n+1), of dimension n+1.
Reading choices: `E K n G` is the set of p with natDegree p = n, p separable, such that for
some labelling r of the n roots of p in its splitting field by Fin n, every element of the
Galois group of p acts on the labels by a permutation lying in G (so the Galois group, as a
permutation group of the roots, is contained in G for a suitable numbering of the roots, the
usual meaning of Galois group contained in G for G given up to conjugacy). Separability is
required so that there are n distinct roots to permute; a reading that also admits inseparable
polynomials only enlarges E, so density still holds. K is any infinite field (the question
asks at least for finite extensions of Q; for a finite field E is finite and the claim fails).
G is any subgroup, transitive or not. The polynomial p is not assumed monic, as in the
question, where the parameter space is K^(n+1).
Asks left out: the second question, whether a surjective rational map from K^(n+1) onto E
exists, and the cases D_5 and D_7.
How it is settled: proved; E contains every c (x - a_1) ... (x - a_n) with c nonzero and the
a_i distinct in K (trivial Galois group), and these are already Zariski dense, as one sees by
passing to an algebraic closure where every polynomial of degree n has this shape.
-/

namespace OMA.S_mo_455832

/-- Polynomials of degree `n` over `K` whose Galois group, as a permutation group of the roots
(numbered by `Fin n` in a suitable way), is contained in `G`. -/
def E (K : Type*) [Field K] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) : Set (Polynomial K) :=
  {p | p.natDegree = n ∧ p.Separable ∧
    ∃ r : Fin n ≃ p.rootSet p.SplittingField,
      ∀ σ : p.Gal, ∃ g ∈ G, ∀ i : Fin n,
        σ (r i : p.SplittingField) = (r (g i) : p.SplittingField)}

theorem main : ∀ (K : Type*) [Field K] [Infinite K] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (F : MvPolynomial (Fin (n + 1)) K),
    (∀ p ∈ E K n G, MvPolynomial.eval (fun i : Fin (n + 1) => p.coeff (i : ℕ)) F = 0) →
    F = 0 := by sorry

end OMA.S_mo_455832
