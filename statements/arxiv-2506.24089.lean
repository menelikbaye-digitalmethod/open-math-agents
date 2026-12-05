import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The double coset defining the ordinary Hecke operator

Sean Howe, *The completed Kirillov model and local-global compatibility for
functions on Igusa varieties*, displayed double-coset decomposition in
Remark 6.1.1.
https://arxiv.org/abs/2506.24089

The double coset of diag(p,1) under the integral upper unipotents
is the disjoint union of left cosets of the unipotent group.
Their representatives have top row (p,i) for 0 ≤ i < p.
The matrices have integral entries and are invertible over the fraction field.
-/
namespace OMA.S_arxiv_2506_24089

noncomputable def unipotent {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![1, x; 0, 1]

noncomputable def representative {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![↑p, x; 0, 1]

theorem main : ∀ (p : ℕ) [Fact p.Prime] (A : Matrix (Fin 2) (Fin 2) ℤ_[p]),
    (∃ u v : ℤ_[p], A = unipotent u * representative 0 * unipotent v) ↔
      ∃! i : Fin p, ∃ t : ℤ_[p], A = representative (i.val : ℤ_[p]) * unipotent t := by
  sorry

end OMA.S_arxiv_2506_24089
