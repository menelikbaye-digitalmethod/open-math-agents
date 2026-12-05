import Mathlib

/-!
# The post's example of a multiset that factors as a product of two multisets

Title of the post: 'Factoring a multiset into a product of two multisets'.

The posing sentences, quoted from the post (TeX as posted):

'Given a multiset $S$ of $mn$ numbers, how hard is to find multisets $A$ and $B$, of $m$ and $n$ numbers
respectively, such that $$ S = \{ xy \mid x\in A, y\in B \}~~~~\text{(multiset sense)}, $$ or prove that
there are none? For example, if I give you $S=\{6,8,15,15,20,20\}, m=2,n=3$, you will tell me $A=\{3,4\}$,
$B=\{2,5,5\}$.'

Reading choices.
* 'numbers' are positive integers, one of the readings the post offers; the example uses only those.
* The multiset {xy | x ∈ A, y ∈ B} is the image of the multiset product A ×ˢ B under (x, y) ↦ xy, so every
  pair (x, y) counts once, with multiplicity.
* 'you will tell me A = {3,4}, B = {2,5,5}' is read as the claim that this pair is a factorization of S
  with the required sizes m = 2 and n = 3 (and S has mn = 6 elements).
* The complexity question is not formalized.

Formalized here: the worked example.

Source: https://mathoverflow.net/questions/230428
-/

namespace OMA.S_mo_230428

theorem main : (({3, 4} : Multiset ℕ) ×ˢ ({2, 5, 5} : Multiset ℕ)).map (fun x => x.1 * x.2) =
      ({6, 8, 15, 15, 20, 20} : Multiset ℕ) ∧
    Multiset.card ({3, 4} : Multiset ℕ) = 2 ∧ Multiset.card ({2, 5, 5} : Multiset ℕ) = 3 ∧
    Multiset.card ({6, 8, 15, 15, 20, 20} : Multiset ℕ) = 2 * 3 := by
  sorry

end OMA.S_mo_230428
