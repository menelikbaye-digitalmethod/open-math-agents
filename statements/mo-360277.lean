import Mathlib

/-!
Source: https://mathoverflow.net/questions/360277
Credit: @joaonevess

Question: Let $A\in O(n)$ be an orthogonal matrix and let $\vec{a}_1,\dots,\vec{a}_n$
be its rows. For a vector $\vec{v}=[v_1,\dots,v_n]$, let
$\max(\vec{v})=\max\{|v_1|,\dots,|v_n|\}$. Prove or disprove that if
$\max(\vec{a}_i)<1$ for every $i$, then for every small neighborhood of $A$
there exists $B\in O(n)$ such that $\max(\vec{b}_i)>\max(\vec{a}_i)$ for every $i$.

O(n) is the real orthogonal group. Rows and columns are indexed by Fin n for
positive n. RowMax takes the maximum of the absolute entries in the specified
row. The closure in the usual real matrix topology says that every neighborhood
of A meets the set of orthogonal B satisfying the simultaneous strict inequalities.
It makes no difference whether neighborhoods are taken in O(n) or in the ambient
matrix space. The posted answer proposes an approach but provides no proof.
The disproof uses the Householder reflection with diagonal 3/5 and off-diagonal
entries −2/5 in dimension five. There are no numerical data in the question.
-/
namespace OMA.S_mo_360277

open Matrix Set

noncomputable def RowMax {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => |A i j|)

theorem main :
    ∀ n (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ),
      A ∈ orthogonalGroup (Fin n) ℝ → (∀ i, RowMax hn A i < 1) →
      A ∈ closure {B | B ∈ orthogonalGroup (Fin n) ℝ ∧
        ∀ i, RowMax hn A i < RowMax hn B i} := by
  sorry

end OMA.S_mo_360277
