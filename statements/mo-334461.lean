import Mathlib

/-!
# Is the center of the convolution group on finite T-groups trivial?

Source: https://mathoverflow.net/questions/334461
Credit: Sudharsan Rajendiran

Let `FT` be the class of isomorphism classes of finite T-groups (groups in which every subnormal
subgroup is normal). Let `Σ` be the set of functions `f : FT → ℤ` with `f(E) = 1` for the trivial
group `E`, with the product `(f ∗ g)(G) = ∑_{H ⊴ G} f(H) g(G/H)` (the sum is over normal subgroups
`H` of `G`, not over their isomorphism classes). The asker shows `(Σ, ∗)` is a torsion-free group
with identity `e` (`e(E) = 1`, `e(G) = 0` for nontrivial `G`), proves that a central `f` vanishes on
simple groups, and states that the group is very likely centerless. We state this suggested
answer: `Z(Σ)` is trivial.

Formalization conventions:
* An element of `Σ` is represented by an isomorphism-invariant function `f` on all finite groups
  (types in `Type`) with `f G = 1` for trivial `G`; only its values on T-groups matter. Normal
  subgroups and quotients of T-groups are T-groups, so `(f ∗ g)(G)` for a T-group `G` only uses
  values on T-groups.
* `f` is central if `(f ∗ g)(G) = (g ∗ f)(G)` for every `g ∈ Σ` and every finite T-group `G`;
  `f = e` in `Σ` means `f G = 0` for every nontrivial finite T-group `G`.
* Subnormality is Mathlib's `Subgroup.IsSubnormal`.
-/

namespace OMA.S_mo_334461

/-- Integer-valued functions on finite groups. -/
abbrev FinGrpFun : Type 1 := ∀ (G : Type) [Group G] [Finite G], ℤ

/-- `G` is a T-group: every subnormal subgroup is normal. -/
def IsTGroup (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, H.IsSubnormal → H.Normal

/-- `f` represents an element of `Σ`: it is invariant under isomorphism and equals `1` on the
trivial group. -/
def InSigma (f : FinGrpFun) : Prop :=
  (∀ (G G' : Type) [Group G] [Finite G] [Group G'] [Finite G'],
      Nonempty (G ≃* G') → f G = f G') ∧
  ∀ (G : Type) [Group G] [Finite G], Subsingleton G → f G = 1

/-- The term `g(G/H)` for a normal subgroup `H`. -/
noncomputable def quotVal (g : FinGrpFun) (G : Type) [Group G] [Finite G]
    (H : {H : Subgroup G // H.Normal}) : ℤ :=
  haveI : H.1.Normal := H.2
  g (G ⧸ H.1)

/-- The convolution `(f ∗ g)(G) = ∑_{H ⊴ G} f(H) g(G/H)`. -/
noncomputable def conv (f g : FinGrpFun) (G : Type) [Group G] [Finite G] : ℤ :=
  ∑ᶠ H : {H : Subgroup G // H.Normal}, f H.1 * quotVal g G H

theorem main :
    ∀ f : FinGrpFun, InSigma f →
      (∀ g : FinGrpFun, InSigma g →
        ∀ (G : Type) [Group G] [Finite G], IsTGroup G → conv f g G = conv g f G) →
      ∀ (G : Type) [Group G] [Finite G], IsTGroup G → Nontrivial G → f G = 0 := by
  sorry

end OMA.S_mo_334461
