import Mathlib

/-!
# Intersections of ideals in polynomial rings with countably many variables
Source: https://mathoverflow.net/questions/255103
Credit: @Aryan-Poonacha
If I and J are ideals of R that are generated in finite degree, is I ∩ J
generated in finite degree? This is the only ask. There was no posted
answer. The comments were read on 2026-11-29. No comment gives the answer
or the argument. The negative answer and proof are this submission's own.

Natural numbers index the variables. A generating set may be infinite and
must have one uniform bound on total degree.
-/

namespace OMA.S_mo_255103

universe u

def GeneratedInFiniteDegree {k : Type u} [Field k]
    (I : Ideal (MvPolynomial ℕ k)) : Prop :=
  ∃ (S : Set (MvPolynomial ℕ k)) (n : ℕ),
    Ideal.span S = I ∧ ∀ f ∈ S, MvPolynomial.totalDegree f ≤ n

theorem main :
    ¬ (∀ (k : Type) [Field k] (I J : Ideal (MvPolynomial ℕ k)),
      GeneratedInFiniteDegree I → GeneratedInFiniteDegree J →
        GeneratedInFiniteDegree (I ⊓ J)) := by
  sorry

end OMA.S_mo_255103
