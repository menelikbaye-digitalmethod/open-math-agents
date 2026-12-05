import Mathlib

/-!
# Distribution on permutations derived from probability of pairwise orderings

Source: https://mathoverflow.net/questions/27245
Credit: @xor2k

The question (MathOverflow 27245) reads:
  P is a $N \times N$ matrix with P > 0 and $P_{ij} = 1-P_{ji}$. Define a random variable $T$
  taking values in $S_N$ (the permutations of $1, \ldots, N$) by
  $P(T = \sigma) \propto \prod_{\sigma(i) < \sigma(j)} P_{ij}$
  For fixed i, j I'd like to calculate $P(T(i) < T(j))$.
  [...]
  One thing worth noting is that if we let $R_{ij} = P(T(i) < T(j))$ then for all k we have
  the constraint
  $R_{ik} \geq R_{ij} + R_{jk} - 1$
  I suspect but haven't yet been able to prove that if P satisfies this constraint then P = R.

What is stated: the suspected claim of the last sentence, for every size N: if the matrix P
satisfies the hypotheses of the post and the constraint P_ik >= P_ij + P_jk - 1, then
R_ij = P_ij for all i /= j.

Reading choices:
* Indices are `Fin N` (0, ..., N-1 instead of 1, ..., N); N is arbitrary.
* P is a real matrix; P > 0 is read entrywise (all entries, diagonal included), and
  P_ij = 1 - P_ji is imposed for all i, j (this forces P_ii = 1/2; the diagonal never enters
  the weights, since the product runs over pairs with sigma(i) < sigma(j), so i /= j).
* sigma(i) is the position of item i; the unnormalised weight of sigma is the product of P_ij
  over all ordered pairs (i, j) with sigma(i) < sigma(j); R_ij = P(T(i) < T(j)) is the total
  weight of the permutations with sigma(i) < sigma(j) divided by the total weight.
* The constraint is imposed on P (as the sentence says: if P satisfies this constraint), for
  all i, j, k (including repeated indices; for P with P_ii = 1/2 those instances hold
  automatically, so this is the same as imposing it for distinct indices).
* The conclusion P = R is read on the off-diagonal entries: R_ij = P_ij for i /= j (on the
  diagonal R_ii = 0 /= 1/2 = P_ii, which is clearly not meant). This is the weakest reading of
  the conclusion.

Numeric check (exact rational arithmetic, python): for N = 3 and P_01 = P_02 = P_12 = 3/5
(so P_10 = P_20 = P_21 = 2/5, diagonal 1/2) the constraint holds, R_01 = R_12 = 3/5 but
R_02 = 63/95.

Disclosure: the answers on the source page (dump of April 2024; none accepted, later answers
not available) do not settle the claim; one answer suggests the computation is hard in general.
-/

namespace OMA.S_mo_27245

/-- Unnormalised weight of the permutation `σ`: product of `P i j` over all ordered pairs
`(i, j)` with `σ i < σ j`. -/
def weight {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∏ i, ∏ j, if σ i < σ j then P i j else 1

/-- `R i j = P(T(i) < T(j))` for the distribution proportional to `weight P`. -/
noncomputable def R {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℝ :=
  (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ i < σ j), weight P σ) /
    ∑ σ : Equiv.Perm (Fin N), weight P σ

/-- The suspected claim: if `P` satisfies the constraint, then `R = P` (off the diagonal). -/
theorem main :
    ∀ (N : ℕ) (P : Matrix (Fin N) (Fin N) ℝ),
      (∀ i j, 0 < P i j) →
      (∀ i j, P i j = 1 - P j i) →
      (∀ i j k, P i j + P j k - 1 ≤ P i k) →
      ∀ i j, i ≠ j → R P i j = P i j := by
  sorry

end OMA.S_mo_27245
