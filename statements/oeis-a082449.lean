import Mathlib

/-!
# A082449: Let f(p) = greatest prime divisor of p-1. Sequence gives smallest prime which takes at least n steps to reach 2 when f is iterated

Source: https://oeis.org/A082449
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: a(n) is the smallest prime p such that b(p) = n, where f(2) = 0 and for an odd prime p, f(p) = 1 + max{q|(p-1), q prime} f(q). In other words, a(n) is the smallest prime p such that A364332(primepi(p)) = n. Verified for n <= 13.
-/

namespace OMA.S_oeis_a082449

def gpf (m : ℕ) : ℕ :=
  m.primeFactors.sup id

def iterStepsAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, p =>
    if p ≤ 2 then 0
    else 1 + iterStepsAux fuel (gpf (p - 1))

def iterSteps (p : ℕ) : ℕ :=
  iterStepsAux p p

def treeDepthAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, p =>
    if p ≤ 2 then 0
    else 1 + (p - 1).primeFactors.sup (fun q => treeDepthAux fuel q)

def treeDepth (p : ℕ) : ℕ :=
  treeDepthAux p p

theorem main :
    ∀ n : ℕ,
      sInf {p : ℕ | Nat.Prime p ∧ n ≤ iterSteps p} =
        sInf {p : ℕ | Nat.Prime p ∧ treeDepth p = n} := by
  sorry

end OMA.S_oeis_a082449
