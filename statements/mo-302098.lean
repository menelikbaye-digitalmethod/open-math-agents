import Mathlib

/-!
# The complexity of the surjection (1,2,1,3,1,2) is three

Title of the post: 'Number of surjections of a given complexity'.

The posing sentences, quoted from the post (TeX as posted):

'The complexity of a surjection $\{1,\ldots,n+k\}\rightarrow \{1,\ldots,n\}$ is defined in the following
way. First think of this map as the tuple $(f(1),\ldots,f(n+k))$. For two numbers $1\le i<j\le n$ first
delete all entries in this tuple that are not $i$ or $j$ and afterwards eliminate all repititions of $i$
and $j$, i.e. whenever a number appears several times in a row, delete all but one of those repititions.
Define $c_{i,j}$ as the length of the new tuple minus 1.'

'The complexity of $f$ is the maximum of $c_{i,j}$ over all choices of $i,j$.'

'Example: The complexity of $(1,2,1,3,1,2)$ is three, and it is obtained at the choices $i=1,j=2$'

Reading choices.
* A map is given by its tuple of values, a list of natural numbers. The example (1,2,1,3,1,2) is a
  surjection from {1,…,6} onto {1,2,3}, so n = 3 and k = 3; this is stated too.
* 'eliminate all repetitions' (keep one entry of each run of equal adjacent entries) is
  `List.destutter (· ≠ ·)`.
* c_{i,j} is the length of the reduced tuple minus 1 (natural-number subtraction; the reduced tuple is
  nonempty whenever i or j occurs, as here).
* The maximum runs over the pairs 1 ≤ i < j ≤ n, as a `Finset.sup` over that finite set of pairs.
* 'obtained at the choices i = 1, j = 2' is read as c_{1,2} = 3.
* The counting question is not formalized.

Formalized here: the example: the tuple is a surjection onto {1,2,3}, its complexity is 3, and
c_{1,2} = 3.

Source: https://mathoverflow.net/questions/302098
-/

namespace OMA.S_mo_302098

/-- `c_{i,j}` of the post for the tuple `f`: keep the entries equal to `i` or `j`, keep one entry of each
run of equal adjacent entries, and take the length minus one. -/
def c (f : List ℕ) (i j : ℕ) : ℕ :=
  ((f.filter (fun x => x = i ∨ x = j)).destutter (· ≠ ·)).length - 1

/-- The complexity of a tuple with values in `{1, …, n}`: the maximum of `c_{i,j}` over `1 ≤ i < j ≤ n`. -/
def complexity (n : ℕ) (f : List ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun ij => ij.1 < ij.2)).sup (fun ij => c f ij.1 ij.2)

theorem main : (∀ m ∈ Finset.Icc 1 3, m ∈ [1, 2, 1, 3, 1, 2]) ∧ (∀ x ∈ [1, 2, 1, 3, 1, 2], x ∈ Finset.Icc 1 3) ∧
    complexity 3 [1, 2, 1, 3, 1, 2] = 3 ∧ c [1, 2, 1, 3, 1, 2] 1 2 = 3 := by
  sorry

end OMA.S_mo_302098
