import Mathlib

/-!
# OEIS A354569: even legs of primitive Pythagorean triangles, with multiplicity

Source: https://oeis.org/A354569
Credit: @max-otc

Claim: a(n)/n tends to 2*Pi as n tends to infinity.
Conventions: offset 1. Primitive triangles are (m^2-n^2, 2mn, m^2+n^2) with m>n>0, coprime, opposite parity.
The even leg is k = 2mn. k is admissible if every odd prime factor is 1 mod 4 and some prime factor is 1 mod 4.
Each k is counted once per triangle (m,n). a(n) is the n-th smallest term of this multiset (nondecreasing order).
-/

namespace OMA.S_oeis_a354569

/-- Admissibility of the even leg k: all odd prime factors are 1 mod 4, and at least one prime factor is 1 mod 4. -/
def good (k : ℕ) : Prop :=
  (∀ p ∈ k.primeFactors, p = 2 ∨ p % 4 = 1) ∧ ∃ p ∈ k.primeFactors, p % 4 = 1

instance (k : ℕ) : Decidable (good k) := by unfold good; infer_instance

/-- Number of primitive Pythagorean triangles with even leg k, if k is admissible; otherwise 0. -/
def cnt (k : ℕ) : ℕ :=
  if good k then
    ((Finset.range (k+1) ×ˢ Finset.range (k+1)).filter
      (fun q : ℕ × ℕ => 0 < q.2 ∧ q.2 < q.1 ∧ Nat.Coprime q.1 q.2 ∧
        (q.1 + q.2) % 2 = 1 ∧ 2 * q.1 * q.2 = k)).card
  else 0

/-- a(n): the n-th smallest term (n ≥ 1) of the multiset of admissible even legs. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | n ≤ ∑ j ∈ Finset.range (k+1), cnt j}

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds (2 * Real.pi)) := by
  sorry

end OMA.S_oeis_a354569
