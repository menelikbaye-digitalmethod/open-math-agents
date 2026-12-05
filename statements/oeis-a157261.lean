import Mathlib

/-!
# A157261: A run-length encoding of blocks of 2 in A090822

Source: https://oeis.org/A157261
-- Credit: @julianibarz

Statement:
Conjecture (N. J. A. Sloane, Jul 28 2018): This sequence (A157261) is not multiplicative.

Conventions:
- A090822 (Gijswijt's sequence) has offset 1: a090822 1 = 1, and for n >= 1,
  a090822 (n + 1) is the curling number of the prefix (a090822 1, ..., a090822 n),
  namely the largest k >= 1 such that the prefix can be written as x ++ y^k for some
  nonempty word y. Here prefixes are built in reverse order so suffix repeats become
  prefix repeats.
- A157261 has offset 1: take the sequence of lengths of maximal contiguous runs of 2 in
  A090822 (each completed when followed by a term different from 2), and then take the
  lengths of maximal contiguous runs of 3 in that sequence (each completed when followed
  by a run of 2 of length different from 3, i.e., an isolated 2 under the sequence's
  underlying property that 2 occurs isolated or in blocks of length 3).
- Because completedRuns is prefix-monotone, the (n - 1)-th entry of completedClusters N
  stabilizes as soon as n <= (completedClusters N).length; a157261 is defined as an
  ArithmeticFunction Nat (with a157261 0 = 0) taking that stabilized value for n >= 1.
- Multiplicativity is Mathlib's ArithmeticFunction.IsMultiplicative:
  a157261 1 = 1 and a157261 (m * n) = a157261 m * a157261 n whenever Nat.Coprime m n.
-/

namespace OMA.S_oeis_a157261

/-- Number of consecutive copies of `y` at the front of `u`, bounded by `fuel`. -/
def countPrefixRepeats : ℕ → List ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, y, u =>
      if y.isPrefixOf u then 1 + countPrefixRepeats fuel y (u.drop y.length) else 0

/-- The curling number of a nonempty word stored in reverse order `wRev`:
    the largest `k` such that `wRev` starts with `k` consecutive copies of some
    nonempty prefix `y` of `wRev`. -/
def curlingNumberRev (wRev : List ℕ) : ℕ :=
  (List.range' 1 wRev.length).foldl
    (fun best L => max best (countPrefixRepeats wRev.length (wRev.take L) wRev)) 0

/-- One step of Gijswijt's sequence: prepend the curling number of the reversed prefix. -/
def gijswijtStep (wRev : List ℕ) : List ℕ :=
  curlingNumberRev wRev :: wRev

/-- The first `n` terms of Gijswijt's sequence A090822 in reverse order:
    `[A090822(n), ..., A090822(1)]`. -/
def gijswijtPrefixRev : ℕ → List ℕ
  | 0 => []
  | n + 1 => gijswijtStep^[n] [1]

/-- The first `n` terms of Gijswijt's sequence A090822 in order:
    `[A090822(1), ..., A090822(n)]`. -/
def gijswijtPrefix (n : ℕ) : List ℕ :=
  (gijswijtPrefixRev n).reverse

/-- Gijswijt's sequence A090822 (offset 1; `a090822 0 = 0`). -/
def a090822 (n : ℕ) : ℕ :=
  (gijswijtPrefixRev n).headD 0

/-- Auxiliary scanner recording lengths of all maximal contiguous runs of `target`
    in `xs` that are terminated by an element different from `target`. -/
def completedRunsAux (target : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, cur =>
      if x = target then
        completedRunsAux target xs (cur + 1)
      else if cur = 0 then
        completedRunsAux target xs 0
      else
        cur :: completedRunsAux target xs 0

/-- Lengths of all completed maximal contiguous runs of `target` in `xs`. -/
def completedRuns (target : ℕ) (xs : List ℕ) : List ℕ :=
  completedRunsAux target xs 0

/-- Completed cluster sizes of consecutive length-3 blocks of `2` in the first `N`
    terms of A090822. -/
def completedClusters (N : ℕ) : List ℕ :=
  completedRuns 3 (completedRuns 2 (gijswijtPrefix N))

open Classical in
/-- OEIS A157261 as an arithmetic function (offset 1, with `a157261 0 = 0`). -/
noncomputable def a157261 : ArithmeticFunction ℕ where
  toFun
    | 0 => 0
    | n + 1 =>
        if h : ∃ N, n + 1 ≤ (completedClusters N).length then
          (completedClusters (Nat.find h)).getD n 0
        else 0
  map_zero' := rfl

theorem main : ¬ a157261.IsMultiplicative := by
  sorry

end OMA.S_oeis_a157261
