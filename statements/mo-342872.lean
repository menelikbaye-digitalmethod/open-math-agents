import Mathlib

/-!
# Is the magnitude of a quiver algebra of finite global dimension at most its dimension?

Source: https://mathoverflow.net/questions/342872
Credit: @t1c1

The magnitude of a finite dimensional algebra of finite global dimension is the sum of the
entries of the inverse of its Cartan matrix; the sum of the entries of the Cartan matrix is the
dimension of the algebra. The asker asks whether the first sum is always at most the second for
quiver algebras of finite global dimension. `main` states this for the radical square zero
algebras `k Q / J ^ 2` of finite acyclic quivers `Q` (these have finite global dimension, the
length of a longest path). The vertices are `Fin n`, numbered so that every arrow goes from a
smaller to a larger index, and `M i j` is the number of arrows from `i` to `j`. Transposing the
Cartan matrix (the other convention) changes neither sum.
-/

namespace OMA.S_mo_342872

/-- The Cartan matrix of the radical square zero algebra `k Q / J ^ 2` of a finite quiver `Q`
with vertices `Fin n` and `M i j` arrows from `i` to `j`, over a field `k`: the entry `(i, j)`
is the dimension of `e_i A e_j`, spanned by `e_i` when `i = j` and by the arrows between the two
vertices otherwise, so the matrix is `1 + M` (entries read in `ℚ`). -/
def cartan (n : ℕ) (M : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  1 + M.map (fun a => (a : ℚ))

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℕ), (∀ i j, j ≤ i → M i j = 0) →
    ∑ i, ∑ j, (cartan n M)⁻¹ i j ≤ ∑ i, ∑ j, cartan n M i j := by
  sorry

end OMA.S_mo_342872
