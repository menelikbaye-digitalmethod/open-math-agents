import Mathlib

/-!
# Matrix characterization of the projected shell penalty

Luca Coradello, Josef Kiendl, and Annalisa Buffa,
*Coupling of non-conforming trimmed isogeometric Kirchhoff-Love shells via a
projected super-penalty approach*, equations (34)–(37) in Section 4.4.
https://arxiv.org/abs/2104.13804

The interface projection orthogonality equations are equivalent to the mass
matrix equation. The real inner product represents the interface L² pairing
for the two bases, including the vector-valued case.
-/

namespace OMA.S_arxiv_2104_13804

theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → E) (b : κ → E) (u : ι → ℝ) (projected : κ → ℝ),
    (∀ v ∈ Submodule.span ℝ (Set.range b),
      inner ℝ (∑ j, projected j • b j) v = inner ℝ (∑ i, u i • B i) v) ↔
    (Matrix.of (fun j k : κ => inner ℝ (b k) (b j))).mulVec projected =
      (Matrix.of (fun (j : κ) (i : ι) => inner ℝ (B i) (b j))).mulVec u := by
  sorry

end OMA.S_arxiv_2104_13804
