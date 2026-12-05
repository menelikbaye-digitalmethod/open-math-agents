import Mathlib

/-!
# Number of maximal ideals in a quasi-finite fiber

Source: https://mathoverflow.net/questions/200601
Credit: @joaonevess

Let $A\subseteq B$ be normal affine domains over an algebraically closed field
of characteristic 0. If it is given that the corresponding morphism of
schemes Spec $B\rightarrow$ Spec $A$ is quasi-finite, and the degree of the
field extension [$\mathbb{Q}(B):\mathbb{Q}(A)$] is $d$, how can one show that
over each maximal ideal of $A$, there exist at most $d$ many maximal ideals
of $B$?

An affine domain here is a finitely generated algebra over the given field
which is an integral domain. Normal means integrally closed. The inclusion
is an injective algebra map over that field. The affine morphism's
quasi-finiteness is expressed by finite-dimensional residue-field fibers
of the finite-type algebra. $K$ and $L$ are the fraction fields written
$\mathbb{Q}(A)$ and $\mathbb{Q}(B)$ in the question, and the extension
degree is the dimension of $L$ over $K$. A maximal ideal lies above another
when its contraction is the latter. Extended natural cardinality expresses
the finite bound on this set of ideals.

The posted answer assumes the integral-closure case. For the full claim,
the proof uses Zariski's main theorem to show that the primes in question
have distinct contractions to the integral closure of $A$ in $B$. The
Chinese remainder theorem then produces an integral element with distinct
constant residues at these contractions. These residues are distinct
roots of the reduction of its monic minimal polynomial. Normality of $A$
identifies its degree with the degree of the minimal polynomial over $K$,
which is at most $[L:K]$. There is no numerical source data to check.
-/

namespace OMA.S_mo_200601

theorem main : ∀ (k A B K L : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B] [Algebra.QuasiFinite A B]
    [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra B L] [Algebra K L]
    [IsFractionRing A K] [IsFractionRing B L] [IsScalarTower A B L] [IsScalarTower A K L], Function.Injective (algebraMap A B) →
    ∀ p : Ideal A, p.IsMaximal →
      ENat.card {q : Ideal B // q.IsMaximal ∧ q.comap (algebraMap A B) = p} ≤
        (Module.finrank K L : ℕ∞) := by
  sorry

end OMA.S_mo_200601
