import Mathlib

/-!
# Cancellation in torsion-free, virtually abelian groups

Source: https://mathoverflow.net/questions/120315
Credit: @huddster2000

The question (HenrikRüping): is it possible to find two finitely generated, virtually abelian,
torsion-free groups `G, H` that are not isomorphic but become isomorphic after crossing with
`ℤ`? The post then proposes a specific candidate pair (semidirect products built from
`ℤ[t]/(t^5 + 1)`) and asks whether those two are isomorphic.

Conventions:
* Only the general existence question is stated; the specific candidate pair is not.
* Finitely generated is `Group.FG`; torsion-free means no non-identity element has finite order
  (`IsTorsionFree` below; Mathlib `IsMulTorsionFree`, unique roots, is stronger for
  non-abelian groups and is not used); virtually abelian
  means having a finite-index subgroup whose elements pairwise commute. The group `ℤ` is
  `Multiplicative ℤ`, and crossing with `ℤ` is the direct product.
* `main` states the affirmative answer; a disproof shows cancellation of `ℤ` always holds in
  this class.
-/

namespace OMA.S_mo_120315

/-- A group is torsion-free if no non-identity element has finite order. -/
def IsTorsionFree (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g

/-- A group is virtually abelian if it has a finite-index subgroup whose elements commute. -/
def IsVirtuallyAbelian (G : Type) [Group G] : Prop :=
  ∃ A : Subgroup G, A.FiniteIndex ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a

/-- There are non-isomorphic finitely generated, torsion-free, virtually abelian groups `G, H`
with `G × ℤ ≅ H × ℤ`. -/
theorem main :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Group.FG G ∧ Group.FG H ∧ IsTorsionFree G ∧ IsTorsionFree H ∧
      IsVirtuallyAbelian G ∧ IsVirtuallyAbelian H ∧
      IsEmpty (G ≃* H) ∧ Nonempty (G × Multiplicative ℤ ≃* H × Multiplicative ℤ) := by
  sorry

end OMA.S_mo_120315
