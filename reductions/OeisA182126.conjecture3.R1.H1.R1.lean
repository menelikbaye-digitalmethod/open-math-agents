import OMAReductions.R_OeisA182126_conjecture3_R1
import Mathlib

-- Reduction OeisA182126.conjecture3.R1.H1.R1 of step OeisA182126.conjecture3.R1.H1
-- Credit: @johnbeard
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Splitting the shared prime-gap inequality at its proved threshold

Step `OeisA182126.conjecture3.R1.H1` is the inequality

`(r - p_k) * (r - p_(k+1)) < r`, where `p_k = Nat.nth Nat.Prime k` and `r = p_(k+2)`,

for every `k > 60`. The sibling reduction `OeisA182126.conjecture2.R1` splits the
same inequality, and its bounded half is already proved: the file
`proofs/OeisA182126.conjecture2.R1.H1.lean` kernel-checks it for `r <= 10000` from
a list of the 1229 primes below `10000`. That bound is the only place where the
inequality has been checked inside the kernel, so the split below reuses it
verbatim and leaves one tail.

* `H1` is the inequality for `r <= 10000`. Its statement is character for
  character `OeisA182126.conjecture2.R1.H1`, so a step proof can carry over the
  computation that is already merged there; nothing new is claimed for it.
* `H2` is the inequality for `r > 10000`. This is where the content is: it says the
  product of the two gaps ending at a prime stays below that prime, which the OEIS
  entry A182126 records as holding up to `n = 9 * 10 ^ 16` for Charles R
  Greathouse IV's identity and which Robert Israel notes follows from Cramer's
  conjecture. None of that is in Mathlib, which has no prime-gap bound stronger
  than Bertrand's postulate, and Bertrand's is far too weak here: it bounds a gap
  by `r`, while the inequality needs the two gaps together to stay below `r`.

So this file does not reduce the mathematical content of the problem. What it does
is separate conjecture3's finite check from its open half, so that the same
inequality tail is named once per tree instead of being entangled with a finite
range that is already settled, and it records the exact threshold that has been
checked in the kernel as opposed to the `9 * 10 ^ 16` that has been checked only
by computation outside Lean.

Neither hypothesis mentions the other, the target, or `main`; `main` is the case
split at `10000`.
-/

namespace OMA.R_OeisA182126_conjecture3_R1_H1_R1

/-- The kernel-checked range: the inequality up to `10000`, the bound proved for
the same inequality by `proofs/OeisA182126.conjecture2.R1.H1.lean`. -/
def H1 : Prop :=
  ∀ k : ℕ, 60 < k → Nat.nth Nat.Prime (k + 2) ≤ 10000 →
    (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime k) *
      (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 2)

/-- The open tail: the inequality past `10000`, where no argument and no kernel
computation is available. -/
def H2 : Prop :=
  ∀ k : ℕ, 60 < k → 10000 < Nat.nth Nat.Prime (k + 2) →
    (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime k) *
      (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 2)

theorem main : H1 → H2 → OMA.R_OeisA182126_conjecture3_R1.H1 := by
  intro h1 h2 k hk
  by_cases h : Nat.nth Nat.Prime (k + 2) ≤ 10000
  · exact h1 k hk h
  · exact h2 k hk (by omega)

end OMA.R_OeisA182126_conjecture3_R1_H1_R1
