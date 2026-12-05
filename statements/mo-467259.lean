import Mathlib

/-!
# A group of order n has at most 2^(n-1) conjugacy classes of subgroups

Title of the post: 'Estimating the cardinality of the set of conjugacy classes of subgroups in a finite group of
given order'.

Source: https://mathoverflow.net/questions/467259

The posing sentences, quoted from the post (TeX as posted):

'Let $G$ be a finite group of order $n$ . I need an estimate for the number $c$ of conjugacy classes of
subgroups $D\subseteq G$ . Note that any subgroup of $G$ contains $1_G$ , and so the set of all subgroups of $G$
is contained in the set of all subsets of $G$ containing $1_G$ ; this set of subsets has cardinality $2^{n-1}$ .
We obtain that $$ c\le 2^{n-1}.$$'

Reading choices.
* G is a finite group (`Fintype G`) of order n = `Fintype.card G`.
* Two subgroups are conjugate when one is the image of the other under conjugation by an element of G. The
  conjugacy classes of subgroups are the orbits of Mathlib's pointwise action of `ConjAct G` on `Subgroup G`, and
  c is the number of orbits.
* The post's bound c ≤ 2^(n-1) is stated. The post's questions ask for better estimates of c and of the number
  m of conjugacy classes of maximal decomposition groups; they are not formalized.

When this statement was written the page had no answers.
-/

open scoped Pointwise

namespace OMA.S_mo_467259

theorem main : ∀ (G : Type) [Group G] [Fintype G],
    Nat.card (MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) ≤ 2 ^ (Fintype.card G - 1) := by
  sorry

end OMA.S_mo_467259
