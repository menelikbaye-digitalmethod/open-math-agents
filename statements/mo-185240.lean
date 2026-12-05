import Mathlib

/-!
# Bollobás' 1965 theorem on pairs of disjoint sets

Source: https://mathoverflow.net/questions/185240

The question quotes the following theorem (and asks for a more visual proof of it):

Theorem. $[n]=\{1,\ldots,n\}$. Let $\{(R_i, S_i), i \in I\}$, $R_i, S_i \subset [n]$ be such
that $R_i \cap S_i = \emptyset$, $R_i \cap S_j \ne \emptyset$ $(i \ne j)$. Then
$$\sum_{i \in I} \frac{1}{\binom{r_i+s_i}{s_i}} \le 1,$$
where $r_i = |R_i|$ and $s_i = |S_i|$.

`main` states this theorem. A disproof would exhibit such a family of pairs with
$\sum_i 1/\binom{r_i+s_i}{s_i} > 1$.

Formalization notes:
* The ground set $[n]$ is modelled as `Fin n`; subsets are `Finset (Fin n)`, and
  $r_i$, $s_i$ are the cardinalities `(R i).card`, `(S i).card`.
* The index set `I` is an arbitrary finite type. This loses nothing: the hypotheses force the
  sets $S_i$ to be pairwise distinct (for $i \ne j$, $R_i$ meets $S_j$ but not $S_i$), so any
  such family is finite.
* $R_i \cap S_i = \emptyset$ is `Disjoint (R i) (S i)`, and $R_i \cap S_j \ne \emptyset$ for
  $i \ne j$ is `(R i ∩ S j).Nonempty`.
* The sum is taken in `ℚ`; the binomial coefficient $\binom{r_i+s_i}{s_i}$ is at least $1$,
  so there is no division by zero.
-/

namespace OMA.S_mo_185240

theorem main : ∀ (n : ℕ) (I : Type) [Fintype I] (R S : I → Finset (Fin n)),
    (∀ i, Disjoint (R i) (S i)) →
    (∀ i j, i ≠ j → (R i ∩ S j).Nonempty) →
    ∑ i, (1 : ℚ) / (((R i).card + (S i).card).choose (S i).card : ℚ) ≤ 1 := by
  sorry

end OMA.S_mo_185240
