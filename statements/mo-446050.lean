import Mathlib

/-!
# Semi-direct products and associated graded Lie algebras

Source: https://mathoverflow.net/questions/446050 (Qwert Otto, 3 May 2023)
Credit: @sobrien032

Let `G` act on `H` by automorphisms through `f`, inducing the identity on `H/[H,H]`.
The question asks:

> If $G$ and $H$ is residually nilpotent, does $\operatorname{gr}(G\ltimes H)\cong \operatorname{gr}G\ltimes \operatorname{gr}H$ hold?

`main` states the affirmative answer as an isomorphism of graded Lie algebras over `ℤ`.
The prior result of Falk and Randell was cited in the MathOverflow comments.

* `L K n` is Mathlib's lower central series starting from the whole group. Its index
  `n` corresponds to the conventional term `γ_{n+1}(K)`. Residual nilpotency of each
  factor means the intersection of these terms is the trivial subgroup.
* The identity action on the abelianization means `f g h * h⁻¹ ∈ commutator H` for
  every `g` and `h`. Mathlib orders the coordinates of `SemidirectProduct H G f`
  with the normal factor `H` first. This is the group denoted by `G ⋉ H` in the question.
* `Piece K n` is the quotient `γ_{n+1}(K)/γ_{n+2}(K)`, represented by the image of
  `γ_{n+1}(K)` in `K/γ_{n+2}(K)`. The direct sum of the additive pieces is
  `AssociatedGraded K`. Index `n` denotes degree `n + 1`, so the target index of a
  bracket of indices `i` and `j` is `i + j + 1`.
* `IsLowerCentralLieRing` specifies the canonical addition and the bracket induced
  by `[x,y] = xyx⁻¹y⁻¹` on homogeneous representatives. `IsInducedAction` specifies
  `gr f` by the homogeneous class of `f g h * h⁻¹`. Each specification fixes
  the operation on the entire direct sum by additivity in both arguments.
* `GradedLieSplits` uses Mathlib's Lie derivations, Lie semidirect sum and Lie
  isomorphism. The isomorphism takes each degree of the Lie semidirect sum onto
  the same degree of the associated graded Lie algebra of the group product.
* The pure braid groups serve as an illustrative example in the source. The
  asserted isomorphism quantifies over arbitrary groups.
-/

namespace OMA.S_mo_446050

open scoped commutatorElement DirectSum
open Subgroup

abbrev L (K : Type*) [Group K] (n : ℕ) : Subgroup K :=
  (⊤ : Subgroup K).lowerCentralSeries n

def ResiduallyNilpotent (K : Type*) [Group K] : Prop :=
  (⨅ n : ℕ, L K n) = ⊥

def TrivialOnAbelianization {G H : Type*} [Group G] [Group H]
    (f : G →* MulAut H) : Prop :=
  ∀ g h, f g h * h⁻¹ ∈ commutator H

abbrev Piece (K : Type*) [Group K] (n : ℕ) :=
  (L K n).map (QuotientGroup.mk' (L K (n + 1)))

def pieceClass {K : Type*} [Group K] {n : ℕ} : L K n →* Piece K n :=
  ((QuotientGroup.mk' (L K (n + 1))).comp (L K n).subtype).codRestrict _
    (fun x => ⟨x, x.property, rfl⟩)

instance pieceCommGroup (K : Type*) [Group K] (n : ℕ) : CommGroup (Piece K n) where
  toGroup := (inferInstance : Group (Piece K n))
  mul_comm := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩ ⟨_, ⟨y, hy, rfl⟩⟩
    apply Subtype.ext
    change Commute (QuotientGroup.mk' (L K (n + 1)) x) (QuotientGroup.mk' (L K (n + 1)) y)
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator hx (mem_top _))

abbrev AddPiece (K : Type*) [Group K] (n : ℕ) := Additive (Piece K n)

abbrev GradedAdd (K : Type*) [Group K] := ⨁ n : ℕ, AddPiece K n

def AssociatedGraded (K : Type*) [Group K] := GradedAdd K

def homogeneousClass {K : Type*} [Group K] {i : ℕ} :
    Additive (L K i) →+ GradedAdd K :=
  (DirectSum.of (AddPiece K) i).comp pieceClass.toAdditive

def IsLowerCentralLieRing (K : Type*) [Group K] (r : LieRing (AssociatedGraded K)) : Prop :=
  r.toAddCommGroup = (inferInstance : AddCommGroup (GradedAdd K)) ∧
    ∀ (i j : ℕ) (x : L K i) (y : L K j),
      ∃ z : L K (i + j + 1), (z : K) = ⁅(x : K), (y : K)⁆ ∧
        @Bracket.bracket _ _ r.toBracket
          (homogeneousClass (Additive.ofMul x)) (homogeneousClass (Additive.ofMul y)) =
          homogeneousClass (Additive.ofMul z)

def IsInducedAction {G H : Type*} [Group G] [Group H]
    [LieRing (AssociatedGraded G)] [LieRing (AssociatedGraded H)]
    (f : G →* MulAut H)
    (ψ : AssociatedGraded G →ₗ⁅ℤ⁆ LieDerivation ℤ (AssociatedGraded H) (AssociatedGraded H)) :
    Prop :=
  ∀ (i j : ℕ) (x : L G i) (y : L H j),
    ∃ z : L H (i + j + 1), (z : H) = f x y * (y : H)⁻¹ ∧
      ψ (homogeneousClass (Additive.ofMul x)) (homogeneousClass (Additive.ofMul y)) =
        homogeneousClass (Additive.ofMul z)

def GradedLieSplits {G H : Type*} [Group G] [Group H] (f : G →* MulAut H) : Prop :=
  let S := SemidirectProduct H G f
  ∃ (rH : LieRing (AssociatedGraded H)) (rG : LieRing (AssociatedGraded G))
    (rS : LieRing (AssociatedGraded S)),
    IsLowerCentralLieRing H rH ∧ IsLowerCentralLieRing G rG ∧ IsLowerCentralLieRing S rS ∧
    letI : LieRing (AssociatedGraded H) := rH
    letI : LieRing (AssociatedGraded G) := rG
    letI : LieRing (AssociatedGraded S) := rS
    ∃ ψ : AssociatedGraded G →ₗ⁅ℤ⁆ LieDerivation ℤ (AssociatedGraded H) (AssociatedGraded H),
      IsInducedAction f ψ ∧
      ∃ e : LieAlgebra.SemiDirectSum (AssociatedGraded H) (AssociatedGraded G) ψ ≃ₗ⁅ℤ⁆
          AssociatedGraded S,
        ∀ n : ℕ,
          e '' {x | x.left ∈ Set.range (DirectSum.of (AddPiece H) n) ∧
              x.right ∈ Set.range (DirectSum.of (AddPiece G) n)} =
            Set.range (DirectSum.of (AddPiece S) n)

/-- The associated graded Lie algebra of the semidirect product splits with the induced action. -/
theorem main : ∀ (G : Type*) (H : Type*) [Group G] [Group H] (f : G →* MulAut H),
    TrivialOnAbelianization f → ResiduallyNilpotent G → ResiduallyNilpotent H →
      GradedLieSplits f := by
  sorry

end OMA.S_mo_446050
