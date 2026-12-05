import Mathlib

/-!
# Exact number of flips required to sort a burnt stack of pancakes

Source: https://arxiv.org/abs/2601.09447
Credit: @JeremyDevs

Gerold Jäger and Nacim Oijid, "Exact number of flips required to sort a burnt stack of
pancakes". The abstract defines `T(n)` as the minimum number of flips (prefix reversals that
also turn the reversed pancakes over) needed to sort the burnt stack
`\overline{I_n} := [-1,-2,...,-n]` into `[1,2,...,n]`, recalls that for even `n` the only two
possible values are `(3/2)n + 1` or `(3/2)n + 2`, and states:
"Finally, we found two values, namely n=24, n=26, where the lower bound is attained."

This file formalizes the new content of that sentence: `T(24) ≤ (3/2)·24 + 1 = 37` and
`T(26) ≤ (3/2)·26 + 1 = 40`, i.e. flip sequences of these lengths sorting the stacks exist.
The matching lower bound `T(n) ≥ (3/2)n + 1` for even `n` is Cibulka's earlier theorem (2011),
which the abstract quotes and which is not formalized here; neither is the paper's main result
`T(n) ≤ ⌊(3n+3)/2⌋` for `n ≡ 1 (mod 4)`.

Conventions:
* A stack is a `List ℤ`, top pancake first; `-k` is pancake `k` with its burnt side face-up.
* `flip k` (for `1 ≤ k ≤ n`) takes the top `k` pancakes, reverses their order and negates each.
* `T n` is the least length of a list of flips, each with `1 ≤ k ≤ n`, taking
  `[-1,-2,...,-n]` to `[1,2,...,n]` (`sInf` of the set of such lengths).
-/

namespace OMA.S_arxiv_2601_09447

/-- Flip the top `k` pancakes: reverse their order and turn each one over. -/
def flip (k : ℕ) (s : List ℤ) : List ℤ :=
  ((s.take k).reverse.map (fun x => -x)) ++ s.drop k

/-- Apply a sequence of flips, first element first. -/
def applyFlips (s : List ℤ) (l : List ℕ) : List ℤ :=
  l.foldl (fun t k => flip k t) s

/-- The burnt stack `[-1,-2,...,-n]` (top first). -/
def burntId (n : ℕ) : List ℤ := (List.range n).map (fun i => -((i : ℤ) + 1))

/-- The sorted stack `[1,2,...,n]`, all burnt sides down. -/
def sortedStack (n : ℕ) : List ℤ := (List.range n).map (fun i => (i : ℤ) + 1)

/-- `T n`: the minimum number of flips sorting `[-1,-2,...,-n]`. -/
noncomputable def T (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ l : List ℕ, l.length = m ∧ (∀ k ∈ l, 1 ≤ k ∧ k ≤ n) ∧
    applyFlips (burntId n) l = sortedStack n}

/-- For `n = 24` and `n = 26` the value `(3/2)n + 1` is attained (upper-bound part). -/
theorem main : T 24 ≤ 3 * 24 / 2 + 1 ∧ T 26 ≤ 3 * 26 / 2 + 1 := by
  sorry

end OMA.S_arxiv_2601_09447
