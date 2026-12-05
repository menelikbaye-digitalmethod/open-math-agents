import Mathlib

/-!
# Is the tensor product of SO(2) factors with S_l a maximal subgroup of SO(2^l)?

Source: https://mathoverflow.net/questions/486625
Credit: @pankajarm

What is stated:
For every integer l >= 3, the image of the l-fold Kronecker product of SO(2) inside SO(2^l)
is not the connected component of the identity of any maximal closed subgroup of SO(2^l).

Reading choices:
- We model SO(2^l) as Matrix.specialOrthogonalGroup (Fin l -> Fin 2) R, which is canonically
  isomorphic to SO(2^l) via the standard basis of the l-fold tensor product of R^2.
- The quotient of SO(2)^l by Z_2^(l-1) is realized concretely as the image of SO(2)^l under
  the l-fold Kronecker product map into SO(2^l) (whose kernel is the subgroup of tuples of
  signs with product 1).
- Following the cited classification of Antoneli et al., maximal subgroup is interpreted as
  maximal proper closed subgroup of the compact Lie group SO(2^l).
- The identity component of H is expressed via connectedComponentIn (H : Set _) 1.

Asks left out:
- The follow-up question asking for a complete list of maximal closed subgroups containing the
  group and which single elements e generate SO(2^l) together with it.

How it is settled:
Refuted (proved false that the tensor product of SO(2) factors is the identity component of a
maximal closed subgroup for l >= 3): any closed subgroup H with identity component G normalizes
G; the normalizer of G in SO(2^l) is closed and proper, so maximality forces H to equal the
normalizer of G. However, the centralizer of G contains a continuous 1-parameter subgroup of
rotations on a single 2-plane in the complex eigenbasis whose rotation by pi lies outside G
when l >= 3, contradicting that G is the identity component of H.
-/

namespace OMA.S_mo_486625

/-- The image of `SO(2)^l` inside `SO(2^l)` under the `l`-fold Kronecker product. -/
def tensorSO2Set (l : ℕ) : Set (Matrix.specialOrthogonalGroup (Fin l → Fin 2) ℝ) :=
  { M | ∃ A : Fin l → Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      (M : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) =
        Matrix.of fun i j => ∏ k : Fin l, (A k : Matrix (Fin 2) (Fin 2) ℝ) (i k) (j k) }

theorem main :
    ∀ l : ℕ, 3 ≤ l →
      ¬ ∃ H : Subgroup (Matrix.specialOrthogonalGroup (Fin l → Fin 2) ℝ),
        IsClosed (H : Set (Matrix.specialOrthogonalGroup (Fin l → Fin 2) ℝ)) ∧
        H ≠ ⊤ ∧
        (∀ K : Subgroup (Matrix.specialOrthogonalGroup (Fin l → Fin 2) ℝ),
          IsClosed (K : Set (Matrix.specialOrthogonalGroup (Fin l → Fin 2) ℝ)) →
          H ≤ K → K = H ∨ K = ⊤) ∧
        connectedComponentIn (H : Set (Matrix.specialOrthogonalGroup (Fin l → Fin 2) ℝ)) 1 =
          tensorSO2Set l := by
  sorry

end OMA.S_mo_486625
