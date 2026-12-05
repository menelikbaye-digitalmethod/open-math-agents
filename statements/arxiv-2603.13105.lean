import Mathlib

/-!
# Removing all free edges from an aromatic tree

Zhicheng Zhu and Adrien Busnot Laurent,
*Aromatic and clumped multi-indices: algebraic structure and Hopf embeddings*,
Proposition 4.10.
https://arxiv.org/abs/2603.13105

Free-edge removal preserves the underlying aroma or aromatic tree, so the
vertex set and remaining free-edge multiplicities record its action on a fixed
underlying graph. A product of vertex variables records an ordered deletion
history, with one variable per deletion. The coefficient of each remaining
profile in the r-fold removal is counted by the histories yielding that profile.
After all r free edges are removed, the stripped graph has the stated
multinomial coefficient.
-/

namespace OMA.S_arxiv_2603_13105

open scoped BigOperators Nat

noncomputable def removalCoeff {V : Type*} [Fintype V]
    (r : ℕ) (before after : V →₀ ℕ) : ℕ := by
  classical
  exact if after ≤ before then
    MvPolynomial.coeff (before - after) ((∑ v, MvPolynomial.X v : MvPolynomial V ℕ) ^ r)
  else 0

theorem main : ∀ (V : Type) [Fintype V] (r : ℕ) (free : V →₀ ℕ),
    r = ∑ v, free v →
    ∀ remaining : V →₀ ℕ,
      removalCoeff r free remaining =
        if remaining = 0 then r ! / ∏ v, (free v)! else 0 := by
  sorry

end OMA.S_arxiv_2603_13105
