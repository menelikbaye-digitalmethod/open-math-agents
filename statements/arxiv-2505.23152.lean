import Mathlib

namespace OMA.S_arxiv_2505_23152

open Filter
open scoped BigOperators Topology

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- One sweep updates the coordinates in the order specified by `p`.
The step length is one for a unit-diagonal Hessian. -/
private def sweep {n : ℕ} (A : Mat n) (x : Vec n) (p : Equiv.Perm (Fin n)) : Vec n :=
  (List.ofFn fun i => p i).foldl
    (fun y i => Function.update y i (y i - A.mulVec y i)) x

private def squaredNorm {n : ℕ} (x : Vec n) : ℝ :=
  ∑ i, (x i) ^ 2

/-- The expected squared norm after `K` independent uniform sweeps.
The finite sum averages over all sequences of permutations. -/
private noncomputable def expectedSquaredNorm {n : ℕ}
    (A : Mat n) (x : Vec n) (K : ℕ) : ℝ :=
  (∑ orders : Fin K → Equiv.Perm (Fin n),
    squaredNorm ((List.ofFn orders).foldl (sweep A) x)) / (n.factorial : ℝ) ^ K

/-- Kim, Lee and Yun, arXiv:2505.23152, Conjecture 4.1
(https://arxiv.org/html/2505.23152).
For a positive definite unit-diagonal Hessian with smallest eigenvalue
`sigma`, the asymptotic per-sweep contraction rate of the expected
squared norm is at most the stated maximum. -/
theorem main :
    ∀ (n : ℕ) (A : Mat n) (hA : A.PosDef) (sigma : ℝ),
      0 < n → (∀ i, A i i = 1) → 0 < sigma → sigma ≤ 1 →
      IsLeast (Set.range hA.isHermitian.eigenvalues) sigma →
      ∀ x : Vec n, x ≠ 0 →
        ∃ rate : ℝ,
          Tendsto (fun K : ℕ =>
            (expectedSquaredNorm A x K / squaredNorm x) ^ (1 / (K : ℝ)))
            atTop (𝓝 rate) ∧
          rate ≤ max ((1 - 1 / (n : ℝ)) ^ n)
            ((1 - sigma / (n : ℝ)) ^ (2 * n)) := by
  sorry

end OMA.S_arxiv_2505_23152
