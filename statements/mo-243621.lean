import Mathlib

/-!
# Trace of roots of unity has valuation more than 1 in uramified field

Source: https://mathoverflow.net/questions/243621
Credit: @pankajarm

What is stated: Let F be a finite extension of Q_p and K/F an unramified extension of prime
degree l different from p. The first question asks whether some root of unity zeta of K has
trace tr_{K/F}(zeta) in P_F^t for some t >= 1, that is, in the maximal ideal P_F of the ring of
integers of F. The answer is yes, and `main` states it in terms of the rings of integers
A = O_F and B = O_K: there are zeta in B and n > 0 with zeta ^ n = 1 and
tr_{B/A}(zeta) in the maximal ideal of A.
Reading choices: a finite extension F of Q_p is described by its ring of integers A, a complete
discrete valuation ring of characteristic zero with finite residue field of characteristic p
(`(p : A)` lies in the maximal ideal); likewise K by B, a complete discrete valuation ring that
is a finite, injective A-algebra of rank l. Unramified is the usual condition P_F O_K = P_K
(the residue extension of finite fields is automatically separable). Every root of unity of K is
integral, hence lies in B, and since B is a free A-module with Frac(B) = K the trace
tr_{K/F} restricted to B is `Algebra.trace A B`; so the ring level statement is the question.
`for t >= 1` is read as for some t >= 1 (the follow-up asks for the largest such t), which is
membership in P_F itself.
Asks left out: the second question (the largest t for which such a zeta exists) is not treated.
How it is settled: proved in the proof file. The trace of the residue extension has a nonzero
kernel since l >= 2; a nonzero residue class of trace zero is lifted to a root of unity by
Hensel's lemma, and the trace commutes with reduction modulo P_F.
-/

namespace OMA.S_mo_243621

theorem main : ∀ (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] [Module.Finite A B]
    [CharZero A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [Finite (IsLocalRing.ResidueField A)] (p l : ℕ),
    p.Prime → l.Prime → l ≠ p → (p : A) ∈ IsLocalRing.maximalIdeal A →
    Function.Injective (algebraMap A B) → Module.finrank A B = l →
    (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B →
    ∃ ζ : B, ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1 ∧
      Algebra.trace A B ζ ∈ IsLocalRing.maximalIdeal A := by sorry

end OMA.S_mo_243621
