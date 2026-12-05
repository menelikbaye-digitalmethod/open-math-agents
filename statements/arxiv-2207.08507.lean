import Mathlib

/-!
# The affine group of order 351 acts freely on the 17-element subsets of the field with 27 elements

Source: https://arxiv.org/abs/2207.08507, Proposition 3.3 (Alexander A. Gaifullin, "634
vertex-transitive and more than 10^103 non-vertex-transitive 27-vertex triangulations of manifolds
like the octonionic projective plane")

Let F be the field with 27 elements and let G be the group, of order 351 = 27 * 13, of all affine
maps x ↦ a * x + b of F with b in F and a a nonzero square of F. Proposition 3.3 says that G acts
freely on the set of 17-element subsets of F: no non-identity element of G maps a 17-element subset
of F onto itself.

Modelling notes: the field with 27 elements is unique up to isomorphism, so the statement
quantifies over every finite field `F` with `Fintype.card F = 27`. An element of G is given by its
pair of coefficients (a, b); distinct pairs give distinct maps, so the identity is exactly the
pair (1, 0), and the non-identity elements are those with `a ≠ 1 ∨ b ≠ 0`. A subset `S` is fixed
by the element when its image under x ↦ a * x + b equals `S`. Only this proposition is stated,
not the classification results of the paper that use it.
-/

namespace OMA.S_arxiv_2207_08507

theorem main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 27 →
    ∀ a b : F, a ≠ 0 → IsSquare a → (a ≠ 1 ∨ b ≠ 0) →
      ∀ S : Finset F, S.card = 17 → S.image (fun x => a * x + b) ≠ S := by
  sorry

end OMA.S_arxiv_2207_08507
