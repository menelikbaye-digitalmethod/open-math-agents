import Mathlib

/-!
# Flattening rank bound for polynomial tensors

Benny Sudakov and István Tomon, *Ramsey properties of algebraic graphs
and hypergraphs*, Lemma 2.2.
https://arxiv.org/abs/2103.05618

Evaluate a polynomial of total degree at most d on tuples of points
from a finite subset of Fⁿ. Every coordinate flattening has rank at
most the number of monomials of degree at most d in n variables. The
rank is written as the dimension of the column space, with columns
indexed by the tuple of points in the other coordinates.
-/

namespace OMA.S_arxiv_2103_05618

open MvPolynomial

noncomputable def flatteningColumn {K : Type} [Field K] {n r : ℕ} {V : Set (Fin n → K)}
    (f : MvPolynomial (Fin (r + 1) × Fin n) K) (i : Fin (r + 1))
    (y : Fin r → V) (x : V) : K :=
  eval (fun p => (Fin.insertNth (α := fun _ => V) i x y p.1).val p.2) f

theorem main : ∀ (K : Type) [Field K], ∀ (n r d : ℕ) (V : Set (Fin n → K)),
    V.Finite → ∀ (f : MvPolynomial (Fin (r + 1) × Fin n) K),
    f.totalDegree ≤ d → ∀ i : Fin (r + 1),
      Module.finrank K (Submodule.span K
        (Set.range (flatteningColumn (V := V) f i))) ≤ (n + d).choose d := by
  sorry

end OMA.S_arxiv_2103_05618
