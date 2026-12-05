import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Fintype.Prod

/-!
# The `D₅` conjugation-quandle colorings of the connected sum of two Hopf links

Source: https://arxiv.org/abs/2509.03544, Theorem `thm:main` (Zining Fan, "Detecting Causality
with Conjugation Quandles over Dihedral Groups"): for the connected sum `H#H` of two
Hopf links, `|Hom(Q(H#H), Conj(D₅))| = 160`.

The paper counts these homomorphisms as the colorings of its diagram of `H#H` (four arcs
`x₁, x₂, x₃, x₄`) by the conjugation quandle `x ▷ y = y⁻¹ x y` of the dihedral group `D₅` of
order `10`, subject to the four crossing relations it writes out (subsection "Coloring Connected
Sum of Hopf links"):
`x₂ = x₁⁻¹ x₃ x₁`, `x₃ = x₄⁻¹ x₂ x₄`, `x₁ = x₃⁻¹ x₁ x₃`, `x₄ = x₃⁻¹ x₄ x₃`.
Here `D₅` is Mathlib's `DihedralGroup 5` (order `10`), a coloring is a quadruple
`(x₁, x₂, x₃, x₄)` of its elements, and the claim is that exactly `160` quadruples satisfy the
four relations.

Not stated: the theorem's other claims (`200` colorings for the first Allen–Swenberg link, the
enhanced counting polynomials, and that `D₅` distinguishes the two links), and the paper's
conjecture on detecting causality.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2509_03544

/-- Exactly `160` quadruples `(x₁, x₂, x₃, x₄)` in `D₅` satisfy the paper's crossing relations
for `H#H`. -/
theorem main :
    ((Finset.univ : Finset (DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 ×
        DihedralGroup 5)).filter
      (fun x : DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 =>
        x.2.1 = x.1⁻¹ * x.2.2.1 * x.1 ∧ x.2.2.1 = x.2.2.2⁻¹ * x.2.1 * x.2.2.2 ∧
        x.1 = x.2.2.1⁻¹ * x.1 * x.2.2.1 ∧ x.2.2.2 = x.2.2.1⁻¹ * x.2.2.2 * x.2.2.1)).card = 160 := by
  sorry

end OMA.S_arxiv_2509_03544
