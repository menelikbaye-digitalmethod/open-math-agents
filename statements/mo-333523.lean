import Mathlib

/-!
# Number of Dyck paths up to stable equivalence

Source: https://mathoverflow.net/questions/333523
Credit: @zarnab222-dev

Two Dyck paths are called stable equivalent when their sequences of irreducible Dyck paths
(factors that touch the x-axis only at their ends) agree as multisets. The source asserts that
the number of Dyck paths of semilength n up to stable equivalence has generating series
exp(sum_(k >= 1) B(z^k)/k) with B(x) = x (1 - sqrt(1 - 4x))/(2x), and that the sequence starts
1, 2, 4. This states, for 1 <= n <= 6, that the number of classes equals the coefficient of
z^n in that series. Conventions: a Dyck path is a list of steps (true = U, false = D) that
never goes below 0 and ends at 0; `factors` splits it at its returns to 0; the classes are
the distinct multisets of factors. B(x) = sum_(m >= 1) Cat(m-1) x^m, so the coefficient of z^i
in S = sum_k B(z^k)/k is sum over divisors k of i of Cat(i/k - 1)/k; as S has no constant
term, the coefficient of z^n in exp(S) is that of sum_(j <= n) S^j / j!, computed on
coefficient lists truncated at degree n.
-/

namespace OMA.S_mo_333523

/-- All lists of `k` steps. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (words k).flatMap (fun w => [true :: w, false :: w])

/-- `ok w h`: starting at height `h`, the steps `w` never go below 0 and end at height 0. -/
def ok : List Bool → ℕ → Bool
  | [], h => h == 0
  | true :: w, h => ok w (h + 1)
  | false :: w, h => h != 0 && ok w (h - 1)

/-- Dyck paths of semilength `n`. -/
def dyckPaths (n : ℕ) : List (List Bool) := (words (2 * n)).filter (fun w => ok w 0)

/-- Split the remaining steps `w` at returns to height 0; `cur` is the current factor, reversed. -/
def splitAux : List Bool → ℕ → List Bool → List (List Bool)
  | [], _, cur => if cur = [] then [] else [cur.reverse]
  | b :: w, h, cur =>
    if (if b then h + 1 else h - 1) = 0 then (b :: cur).reverse :: splitAux w 0 []
    else splitAux w (if b then h + 1 else h - 1) (b :: cur)

/-- The irreducible factors of a Dyck path, in order. -/
def factors (w : List Bool) : List (List Bool) := splitAux w 0 []

/-- Number of Dyck paths of semilength `n` up to stable equivalence. -/
def classes (n : ℕ) : ℕ :=
  ((dyckPaths n).map (fun w => (factors w : Multiset (List Bool)))).dedup.length

/-- Catalan numbers. -/
def cat (m : ℕ) : ℕ := (2 * m).choose m / (m + 1)

/-- Coefficient of `z^i` in `sum_(k >= 1) B(z^k)/k`. -/
def sCoeff (i : ℕ) : ℚ := ∑ k ∈ Nat.divisors i, (cat (i / k - 1) : ℚ) / k

/-- Product of coefficient lists, truncated to the length of the first one. -/
def mulL (a b : List ℚ) : List ℚ :=
  (List.range a.length).map (fun i => ∑ t ∈ Finset.range (i + 1), a.getD t 0 * b.getD (i - t) 0)

/-- `S^j` as a coefficient list of length `N + 1`. -/
def powS (N : ℕ) : ℕ → List ℚ
  | 0 => (List.range (N + 1)).map (fun i => if i = 0 then 1 else 0)
  | j + 1 => mulL (powS N j) ((List.range (N + 1)).map sCoeff)

/-- Coefficient of `z^N` in `exp(sum_(k >= 1) B(z^k)/k)`. -/
def expCoeff (N : ℕ) : ℚ := ∑ j ∈ Finset.range (N + 1), (powS N j).getD N 0 / (j.factorial : ℚ)

theorem main : ∀ n ∈ Finset.Icc 1 6, (classes n : ℚ) = expCoeff n := by
  sorry

end OMA.S_mo_333523
