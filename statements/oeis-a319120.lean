import Mathlib

/-!
# OEIS A319120: T(n,k) = binomial(n-k-1,k) binomial(2n-2k,n)/(n+1)

Source: https://oeis.org/A319120
Credit: Sudharsan Rajendiran

A319120 is the triangle `T(n,k) = binomial(n-k-1, k) * binomial(2n-2k, n)/(n+1)` for `n >= 1` and
`0 <= k <= floor((n-1)/2)`. The entry records two precise combinatorial conjectures:
(1) (Colin Defant, Sep 2018) `T(n,k)` is the number of permutations `pi` of `[n]` such that `s(pi)`
has `k` descents and avoids the patterns 231, 312 and 321, where `s` is West's stack-sorting map;
(2) (David Callan, Mar 2019) `T(n,k)` is the number of permutations of `[n]` avoiding the patterns
4312, 4321, 4231, 3241 (that is, avoiding `32x1` for all `x`) with exactly `k` entries that are
neither left-to-right maxima nor right-to-left minima. We state both as a conjunction, for
`n >= 1` and `0 <= k <= (n-1)/2`. (A third conjecture, via Young diagrams in `L(n-2k-1)`, refers
to a rectangle with only one side given and is not included.)

Conventions: a permutation of `[n]` is `σ : Equiv.Perm (Fin n)`, written as the word
`σ 0, ..., σ (n-1)` (values `0..n-1`; patterns depend only on relative order). West's stack-sorting
map is the usual stack pass: each input entry first pops to the output all stack entries smaller
than it, then is pushed; at the end the stack is emptied. This satisfies `s(L n R) = s(L) s(R) n`
(checked numerically). The stack is a list with its top at the head. `T` is computed in `ℚ`.
-/

namespace OMA.S_oeis_a319120

/-- `T(n,k) = binomial(n-k-1,k) * binomial(2n-2k,n)/(n+1)`, in `ℚ`. -/
def T (n k : ℕ) : ℚ :=
  ((n - k - 1).choose k : ℚ) * ((2 * n - 2 * k).choose n : ℚ) / ((n : ℚ) + 1)

/-- The word of a permutation of `Fin n`. -/
def word {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i : ℕ)

/-- West's stack-sorting map (one pass through a stack). -/
def stackSort (l : List ℕ) : List ℕ :=
  let r := l.foldl (fun (p : List ℕ × List ℕ) x =>
    (p.1 ++ p.2.takeWhile (· < x), x :: p.2.dropWhile (· < x))) ([], [])
  r.1 ++ r.2

/-- The word `w` contains the pattern 231. -/
def has231 (w : List ℕ) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < w.length ∧ w.getD k 0 < w.getD i 0 ∧ w.getD i 0 < w.getD j 0

/-- The word `w` contains the pattern 312. -/
def has312 (w : List ℕ) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < w.length ∧ w.getD j 0 < w.getD k 0 ∧ w.getD k 0 < w.getD i 0

/-- The word `w` contains the pattern 321. -/
def has321 (w : List ℕ) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < w.length ∧ w.getD k 0 < w.getD j 0 ∧ w.getD j 0 < w.getD i 0

/-- The number of descents of the word `w`. -/
def des (w : List ℕ) : ℕ :=
  ((Finset.range (w.length - 1)).filter fun i => w.getD (i + 1) 0 < w.getD i 0).card

open Classical in
/-- Defant's count: permutations `σ` of `[n]` such that `s(σ)` avoids 231, 312, 321 and has `k`
descents. -/
noncomputable def defantCount (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
    ¬ has231 (stackSort (word σ)) ∧ ¬ has312 (stackSort (word σ)) ∧
      ¬ has321 (stackSort (word σ)) ∧ des (stackSort (word σ)) = k).card

/-- `σ` avoids the patterns `32x1` (4312, 4321, 4231, 3241). -/
def avoids32x1 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ σ l < σ j ∧ σ j < σ i

/-- The number of entries of `σ` that are neither left-to-right maxima nor right-to-left minima. -/
def middleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun t =>
    (∃ s, s < t ∧ σ t < σ s) ∧ (∃ s, t < s ∧ σ s < σ t)).card

open Classical in
/-- Callan's count: permutations of `[n]` avoiding `32x1` with `k` entries that are neither
left-to-right maxima nor right-to-left minima. -/
noncomputable def callanCount (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
    avoids32x1 σ ∧ middleCount σ = k).card

theorem main :
    ∀ n k : ℕ, 1 ≤ n → k ≤ (n - 1) / 2 →
      (defantCount n k : ℚ) = T n k ∧ (callanCount n k : ℚ) = T n k := by
  sorry

end OMA.S_oeis_a319120
