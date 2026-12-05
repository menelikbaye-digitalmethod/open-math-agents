import Mathlib

/-!
# Certifying a modular computation of the number of 3-stack-sortable permutations

Source: https://arxiv.org/abs/2009.10439, Proposition 3.1 (Colin Defant, Andrew Elvey Price and
Anthony J. Guttmann, "Asymptotics of 3-stack-sortable permutations")

Let `w n` be the number of 3-stack-sortable permutations of size `n`, that is, permutations that
become increasing after three passes through a stack. The paper computes `w n` for `n ≤ N` only
modulo a product `P` of primes, and Proposition 3.1 certifies the output afterwards: if the
residues `w n mod P` for `1 ≤ n ≤ N` all satisfy `N * (w n mod P) < P`, then each residue is the
true value `w n`. The proof rests on the inequality `w n ≤ n * w (n - 1)`, obtained by deleting
the smallest entry of a 3-stack-sortable permutation.

Modelling notes.
* A permutation of size `n` is a list that is a rearrangement of `0, 1, ..., n - 1` (the paper
  uses `1, ..., n`; only the relative order of the entries matters).
* The stack-sorting map `s` is given by West's stack algorithm: read the entries from left to
  right, before pushing an entry pop (to the output) every smaller entry from the top of the
  stack, and empty the stack at the end. On permutations this agrees with the recursive
  description `s(L m R) = s(L) s(R) m` (`m` the largest entry) used in the paper.
* In the paper `P` is a product of at least one prime; all that is used is `1 < P`. (For `P = 1`
  every residue is `0` and the claim fails.)
* The paper's conjectures on the asymptotic behaviour of `w n` are not what is stated here.
-/

namespace OMA.S_arxiv_2009_10439

/-- One pass through a stack: `pass st l` is what is output when the remaining input is `l` and
the stack holds `st` (top of the stack first). -/
def pass : List ℕ → List ℕ → List ℕ
  | st, [] => st
  | st, x :: xs => st.takeWhile (· < x) ++ pass (x :: st.dropWhile (· < x)) xs

/-- The stack-sorting map `s`. -/
def s (l : List ℕ) : List ℕ := pass [] l

/-- The number of 3-stack-sortable permutations of size `n`: rearrangements `l` of
`0, ..., n - 1` such that `s (s (s l))` is increasing. -/
noncomputable def w (n : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | l.Perm (List.range n) ∧ (s (s (s l))).Pairwise (· < ·)}

/-- Proposition 3.1: if `N * (w n mod P) < P` for all `1 ≤ n ≤ N`, then `w n mod P = w n` for
all `1 ≤ n ≤ N`. -/
theorem main : ∀ N P : ℕ, 1 < P →
    (∀ n : ℕ, 1 ≤ n → n ≤ N → N * (w n % P) < P) →
    ∀ n : ℕ, 1 ≤ n → n ≤ N → w n % P = w n := by
  sorry

end OMA.S_arxiv_2009_10439
