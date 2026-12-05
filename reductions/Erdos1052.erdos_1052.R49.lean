import FormalConjectures.ErdosProblems.«1052»
import Mathlib

-- Reduction Erdos1052.erdos_1052.R49 of Erdős Problem 1052
-- Credit: @masonhargrave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Source: M. Hargrave, Unitary perfect numbers with nearly squarefree odd part (2026),
-- Zenodo concept DOI 10.5281/zenodo.24709184 (paper, Lean sources, scripts). Theorem numbers
-- below refer to that paper. AI-assisted work (Claude Code); every result marked LEAN there is
-- kernel-checked with the standard axioms only.
--
-- Write n = 2^a * m with m odd. A repeated prime of n is an odd prime p with p^2 dividing n.
-- This reduction splits the problem by the number of repeated primes, the organising principle
-- of the paper (Graham 1989 is the case of no repeated prime):
--
--   H1  no repeated prime         n is 6, 60 or 87360.
--       KNOWN (Graham 1989). Paper: Theorem 3.1 (gap theorem) and Corollary 3.3, both in Lean
--       (ThmA.theoremA, ThmA.graham); a proof file from that formalization is prepared.
--       The same statement in another form is the merged step .R1.H1 (proved there by a
--       different route, pull request 664).
--   H2  exactly one repeated prime: finitely many n.
--       OPEN. Paper Sections 5, 7, 8, 9. Our next reduction of H2 splits it by the size of the
--       repeated prime z (Theorem 5.7: z >= 1269 forces z = 65537 or 167772161) and then by the
--       exponent of z (Theorems 7.5, 7.6, 8.2; the cube case is unconditional in Lean), leaving
--       the cores 3^e and 5^e with e >= 5 and the residual primes of Theorem 9.1 as clean open steps.
--   H3  two or more repeated primes: finitely many n.
--       OPEN. Paper Section 10 (Theorems 10.1, 10.3, 10.4: for K = p^2 q^2 only two thin
--       families remain) and Section 12 (the hard core).
--
-- The split complements the existing spine .R1 (squarefree odd part or not) and its
-- admissible / non-admissible branches: here every branch is indexed by the set of repeated
-- primes, which is how the paper's results are stated, so that each of them lands on one node.

namespace OMA.R_Erdos1052_erdos_1052_R49

/-- No repeated odd prime (the odd part is squarefree): Graham 1989, paper Corollary 3.3. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ n) →
    n = 6 ∨ n = 60 ∨ n = 87360

/-- Exactly one repeated odd prime z (to any exponent): only finitely many unitary perfect numbers.
Known examples: 90 = 2 * 3^2 * 5 and Wall's number 2^18 * 3 * 5^4 * 7 * 11 * 13 * 19 * 37 * 79 * 109 * 157 * 313. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    ∃ z : ℕ, ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z}.Finite

/-- At least two distinct repeated odd primes: only finitely many unitary perfect numbers
(none is known). -/
def H3 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p ^ 2 ∣ n ∧ q ^ 2 ∣ n}.Finite

theorem main : H1 → H2 → H3 → type_of% @Erdos1052.erdos_1052 := by
  intro h1 h2 h3
  refine ((((Set.finite_singleton 87360).insert 60).insert 6).union (h2.union h3)).subset ?_
  intro n hn
  have hn' : Erdos1052.IsUnitaryPerfect n := hn
  by_cases hex : ∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n
  · obtain ⟨z, hz, hz2, hzn⟩ := hex
    by_cases hq : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ∧ q ≠ z
    · obtain ⟨q, hq, hq2, hqn, hqz⟩ := hq
      exact Or.inr (Or.inr ⟨hn', q, z, hq, hz, hq2, hz2, hqz, hqn, hzn⟩)
    · refine Or.inr (Or.inl ⟨hn', z, fun p => ⟨fun hp => ?_, fun h => h ▸ ⟨hz, hz2, hzn⟩⟩⟩)
      by_contra hpz
      exact hq ⟨p, hp.1, hp.2.1, hp.2.2, hpz⟩
  · push_neg at hex
    left
    rcases h1 n hn' hex with h | h | h <;> simp [h]

end OMA.R_Erdos1052_erdos_1052_R49
