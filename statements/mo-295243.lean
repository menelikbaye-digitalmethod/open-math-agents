import Mathlib

/-!
# A square 0/1 matrix with all row sums k has determinant divisible by k

Title of the post: 'How many $40$-vertex cubic bipartite graphs have determinant $\pm 3$?'.

Source: https://mathoverflow.net/questions/295243

The posing sentence, quoted from the post (TeX as posted):

'The determinant of any square regular binary matrix of degree $k$ (i.e. all row sums $k$, hence all column sums
$k$) is a multiple of $k$ and so $\pm3$ are the smallest possible determinants of any non-singular matrix in this
class.'

Reading choices.
* A square binary matrix is an n × n matrix with entries 0 or 1, here with integer entries and n ≥ 1 (the empty
  matrix has determinant 1 and no rows). 'Regular of degree k' is read through its stated meaning 'all row sums k';
  the column sums are not needed and are not assumed.
* Both parts of the sentence are stated, for every k: k divides det A, and a nonsingular such matrix has
  |det A| ≥ k (for the post's cubic case k = 3: ±3 are the smallest possible nonzero determinants).
* The post's question (how many 40-vertex cubic bipartite graphs have bipartite adjacency determinant ±3) is not
  formalized.

When this statement was written the page had three answers, not used here.
-/

namespace OMA.S_mo_295243

theorem main : ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), 0 < n →
    (∀ i j, A i j = 0 ∨ A i j = 1) → (∀ i, ∑ j, A i j = k) →
    (k : ℤ) ∣ A.det ∧ (A.det ≠ 0 → (k : ℤ) ≤ |A.det|) := by
  sorry

end OMA.S_mo_295243
