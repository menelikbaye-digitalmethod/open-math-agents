import Mathlib

/-!
# Residually nilpotent wreath product

Source: https://mathoverflow.net/questions/506481 (Daniil Kastusik, 30 December 2025).
Credit: @Andyi955

If the standard wreath product `A wr G` of two groups `A` and `G` is residually nilpotent
and `G` is infinite, then `A` is necessarily abelian.

## Encoding

* `RestrictedWreathProduct A G` is the standard (restricted) wreath product `A wr G`,
  realized as the subgroup of Mathlib's regular wreath product `A ≀ᵣ G` (`RegularWreathProduct A G`)
  consisting of pairs `⟨f, g⟩` whose base function `f : G → A` has finite support
  `{x : G | f x ≠ 1}.Finite`. Since `RestrictedWreathProduct A G` is a subgroup of `A ≀ᵣ G` and
  residual nilpotence passes to subgroups, the same conclusion immediately holds for the
  unrestricted wreath product `A ≀ᵣ G` as well.
* `IsResiduallyNilpotent H` is the standard definition of a residually nilpotent group: every
  nontrivial element `h ≠ 1` lies outside some normal subgroup `N ⊴ H` whose quotient `H ⧸ N` is
  nilpotent (`Group.IsNilpotent (H ⧸ N)`).
* `A` being abelian is expressed as `∀ a b : A, a * b = b * a`.
* `A` and `G` live in `Type`; the statement is invariant under group isomorphism.
-/

namespace OMA.S_mo_506481

/-- The standard (restricted) wreath product `A wr G`, defined as the subgroup of the regular
wreath product `A ≀ᵣ G` consisting of elements whose base function `G → A` has finite support. -/
def RestrictedWreathProduct (A G : Type*) [Group A] [Group G] : Subgroup (A ≀ᵣ G) where
  carrier := { w : A ≀ᵣ G | { g : G | w.left g ≠ 1 }.Finite }
  one_mem' := by
    simp
  mul_mem' {x y} hx hy := by
    have hsub : { g : G | (x * y).left g ≠ 1 } ⊆
        { g : G | x.left g ≠ 1 } ∪ (fun g => x.right * g) '' { g : G | y.left g ≠ 1 } := by
      intro g hg
      by_cases hxg : x.left g = 1
      · right
        refine ⟨x.right⁻¹ * g, ?_, by simp⟩
        intro hyg
        apply hg
        simp [RegularWreathProduct.mul_left, hxg, hyg]
      · exact Or.inl hxg
    exact (hx.union (hy.image _)).subset hsub
  inv_mem' {x} hx := by
    have hsub : { g : G | x⁻¹.left g ≠ 1 } ⊆
        (fun g => x.right⁻¹ * g) '' { g : G | x.left g ≠ 1 } := by
      intro g hg
      refine ⟨x.right * g, ?_, by simp⟩
      intro hxg
      apply hg
      simp [RegularWreathProduct.inv_left, hxg]
    exact (hx.image _).subset hsub

/-- A group `H` is residually nilpotent if every nontrivial element avoids some normal subgroup
with nilpotent quotient. -/
def IsResiduallyNilpotent (H : Type*) [Group H] : Prop :=
  ∀ h : H, h ≠ 1 → ∃ (N : Subgroup H) (_ : N.Normal), Group.IsNilpotent (H ⧸ N) ∧ h ∉ N

/-- **MathOverflow #506481**: If the restricted wreath product `A wr G` is residually nilpotent
and `G` is infinite, then `A` is abelian. -/
theorem main :
    ∀ (A G : Type) [Group A] [Group G] [Infinite G],
      IsResiduallyNilpotent (RestrictedWreathProduct A G) →
      ∀ a b : A, a * b = b * a := by
  sorry

end OMA.S_mo_506481
