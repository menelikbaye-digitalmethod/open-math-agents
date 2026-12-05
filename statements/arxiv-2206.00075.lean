import Mathlib

/-!
# Cell contents in a band of sheets

Andy Wilson, *A symmetric function lift of torus link homology*,
the content bijection following Definition 5 in Section 3.1.
https://arxiv.org/abs/2206.00075

For positive M and N, write k for their greatest common divisor.
A band consists of N/k consecutive integer rows in each of k sheets.
The content i + My - Nx of the cell with lower right corner (x,y)
in sheet i gives a bijection from the band to the integers.
-/

namespace OMA.S_arxiv_2206_00075

def BandCell (M N b : ℤ) :=
  Fin (M.gcd N) × Set.Ico b (b + N / (M.gcd N : ℤ)) × ℤ

def content {M N b : ℤ} (c : BandCell M N b) : ℤ :=
  c.1.val + M * c.2.1.val - N * c.2.2

theorem main : ∀ (M N b : ℤ), 0 < M → 0 < N →
    Function.Bijective (content (M := M) (N := N) (b := b)) := by
  sorry

end OMA.S_arxiv_2206_00075
