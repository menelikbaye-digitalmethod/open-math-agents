import Mathlib

/-!
# Symmetrizing with respect to Galois Group: Trace and Norm

Source: https://mathoverflow.net/questions/268090
Credit: @xor2k

The question (MathOverflow 268090) reads, in part:
  For a Galois extension K/F with K=F[alpha] the trace of alpha is an element of K. If alpha is
  of degree n, trace is of degree 1.
  If I take sum of conjugates of alpha over a subgroup of index m in the Galois group, and their
  product there seems to be asymmetry. The elements obtained are in different fields (that is
  their degrees are unequal.
  [...]
  I have three questions (at least for F the field of rational numbers).
  [...]
  (2) Are there examples where product over the (relative) conjugates giving rise to a higher
  degree element than the sum?

What is stated: the answer YES to question (2), for F the field of rational numbers: there are
a finite Galois extension K of the rationals, an element alpha with K = Q[alpha] and a subgroup H
of the Galois group such that the product of the conjugates h(alpha), h in H, has a larger degree
over Q than their sum. Questions (1) and (3) are not stated: (1) asks whether a phenomenon occurs
only in a certain kind of extension and (3) asks for a classification, neither is a precise claim
with a stated candidate.

Conventions:
* K = F[alpha] is `Algebra.adjoin ℚ {α} = ⊤`.
* The (relative) conjugates of alpha over a subgroup H are the elements h(alpha) for h in H; the
  sum and the product are taken over the elements of H (a finite group, as K is finite over Q).
* The degree of an element x of K is its degree over Q, the degree of its minimal polynomial
  over Q.
-/

namespace OMA.S_mo_268090

/-- Question (2), answer yes: for some Galois extension `K = ℚ[α]` and some subgroup `H` of the
Galois group, the product of the conjugates `h α`, `h ∈ H`, has larger degree over `ℚ` than
their sum. -/
theorem main :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K) (_ : IsGalois ℚ K)
      (α : K), Algebra.adjoin ℚ {α} = ⊤ ∧
      ∃ (H : Subgroup (K ≃ₐ[ℚ] K)) (_ : Fintype H),
        (minpoly ℚ (∑ h : H, (h : K ≃ₐ[ℚ] K) α)).natDegree <
          (minpoly ℚ (∏ h : H, (h : K ≃ₐ[ℚ] K) α)).natDegree := by
  sorry

end OMA.S_mo_268090
