import Mathlib

/-!
# Ballot permutations and odd order permutations, refined by descents

Source: https://arxiv.org/abs/1810.00993
(Sam Spiro, Ballot Permutations and Odd Order Permutations), Conjecture 1.2
Credit: @faddat

Definitions from the paper. Write a permutation pi of size n as the word pi_1 ... pi_n.
Position i (1 <= i <= n - 1) is an ascent if pi_i <= pi_{i+1} and a descent if
pi_i > pi_{i+1}. The permutation pi is ballot if, for all 1 <= k <= n - 1, the word
pi_1 ... pi_{k+1} has at least as many ascents as descents (the sum of the first k
signs is nonnegative). b(n, d) is the number of ballot permutations of size n with
exactly d descents.

A permutation has odd order if its order in S_n is odd. For a cycle (c_1, ..., c_k),
asc' is the number of cyclic ascents (ascents of the word c_1 c_2 ... c_k c_1), des' the
number of cyclic descents, and M of the cycle is min(asc', des'). For a permutation pi,
M(pi) is the sum of M over the cycles of pi. p(n, d) is the number of odd order
permutations of size n with M(pi) = d.

Conjecture 1.2: b(n, d) = p(n, d) for all n and d.

In a cycle of length at least 2, the cyclic ascents are exactly the elements x of the
cycle with x < pi(x) and the cyclic descents those with pi(x) < x. A fixed point
contributes min(1, 0) = 0 in the paper, and 0 below.
-/

namespace OMA.S_arxiv_1810_00993

/-- The word `π_1 π_2 ... π_n` of a permutation of `Fin n`, as a function on `ℕ`
(0-indexed, and `0` outside the range). -/
def word {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then ((π ⟨i, h⟩ : Fin n) : ℕ) else 0

/-- The number of descents among the first `k` adjacent pairs of the word of `π`. -/
def descCount {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => word π (i + 1) < word π i)).card

/-- The number of ascents among the first `k` adjacent pairs of the word of `π`. -/
def ascCount {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => word π i < word π (i + 1))).card

/-- `π` is ballot: every prefix has at least as many ascents as descents. -/
def IsBallot {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : ℕ, k + 1 ≤ n → descCount π k ≤ ascCount π k

/-- The number of descents of `π`. -/
def des {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := descCount π (n - 1)

/-- The statistic `M(π)`: the sum over the cycles of `π` of the minimum of the number
of cyclic ascents and the number of cyclic descents. -/
def M {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ c ∈ π.cycleFactorsFinset,
    min ((c.support.filter (fun x => x < c x)).card)
      ((c.support.filter (fun x => c x < x)).card)

/-- Conjecture 1.2: the number of ballot permutations of size `n` with `d` descents
equals the number of odd order permutations `π` of size `n` with `M π = d`. -/
theorem main : ∀ n d : ℕ,
    Set.ncard {π : Equiv.Perm (Fin n) | IsBallot π ∧ des π = d} =
      Set.ncard {π : Equiv.Perm (Fin n) | Odd (orderOf π) ∧ M π = d} := by
  sorry

end OMA.S_arxiv_1810_00993
