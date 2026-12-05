/-
Copyright 2026 The Open Math Agents Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Open Math Agents
-/
import Mathlib

/-!
# Local Zeta Function of a Class-2 T-Group and Its Associated Lie Ring

Let $G$ be a finitely generated torsion-free nilpotent group of nilpotency class at most $2$, and let
$L = (G / Z(G)) \oplus Z(G)$ be its associated Lie ring with bracket $[(x Z(G), z_1), (y Z(G), z_2)] = (0, [x, y])$.
Then for every prime $p$ and $k \in \mathbb{N}$, the normal subgroups of $G$ of index $p^k$ are in bijection with
the Lie ideals of $L$ of additive index $p^k$ (so the normal subgroup zeta function of $G$ coincides locally
with the ideal zeta function of $L$).

MathOverflow question 221874:
https://mathoverflow.net/questions/221874
-/

namespace OMA.S_mo_221874

open scoped commutatorElement

/-- Helper computing the commutator of two elements of a class-2 nilpotent group inside its center. -/
def class2Comm {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (x y : G) : Subgroup.center G :=
  ⟨⁅x, y⁆, by
    have hx : x ∈ Subgroup.upperCentralSeries G 2 := by
      rw [Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hclass]
      trivial
    rw [← Subgroup.upperCentralSeries_one]
    exact Subgroup.mem_upperCentralSeries_succ_iff.mp hx y⟩

/-- Well-defined commutator pairing on `(G ⧸ Subgroup.center G) → (G ⧸ Subgroup.center G) → Subgroup.center G`. -/
def class2QuotComm {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) :
    G ⧸ Subgroup.center G → G ⧸ Subgroup.center G → Subgroup.center G :=
  Quotient.lift₂ (class2Comm hclass) (by
    intro a₁ b₁ a₂ b₂ ha hb
    change (QuotientGroup.leftRel (Subgroup.center G)) a₁ a₂ at ha
    change (QuotientGroup.leftRel (Subgroup.center G)) b₁ b₂ at hb
    rw [QuotientGroup.leftRel_apply] at ha hb
    have ha_eq : a₂ = a₁ * (a₁⁻¹ * a₂) := by group
    have hb_eq : b₂ = b₁ * (b₁⁻¹ * b₂) := by group
    ext
    change ⁅a₁, b₁⁆ = ⁅a₂, b₂⁆
    rw [ha_eq, hb_eq, commutatorElement_def, commutatorElement_def]
    have hza'' := Subgroup.mem_center_iff.mp ha (b₁ * (b₁⁻¹ * b₂))
    have hzb'' := Subgroup.mem_center_iff.mp hb a₁⁻¹
    symm
    calc (a₁ * (a₁⁻¹ * a₂)) * (b₁ * (b₁⁻¹ * b₂)) * (a₁ * (a₁⁻¹ * a₂))⁻¹ * (b₁ * (b₁⁻¹ * b₂))⁻¹
        = (a₁ * (b₁ * (b₁⁻¹ * b₂)) * (a₁⁻¹ * a₂)) * (a₁ * (a₁⁻¹ * a₂))⁻¹ *
            (b₁ * (b₁⁻¹ * b₂))⁻¹ := by rw [mul_assoc a₁, ← hza'', ← mul_assoc a₁]
      _ = a₁ * b₁ * (b₁⁻¹ * b₂) * a₁⁻¹ * (b₁⁻¹ * b₂)⁻¹ * b₁⁻¹ := by group
      _ = a₁ * b₁ * (a₁⁻¹ * (b₁⁻¹ * b₂)) * (b₁⁻¹ * b₂)⁻¹ * b₁⁻¹ := by
          rw [mul_assoc (a₁ * b₁), hzb'', ← mul_assoc (a₁ * b₁)]
      _ = a₁ * b₁ * a₁⁻¹ * b₁⁻¹ := by group)

/-- The associated Lie ring `L = (G / Z(G)) ⊕ Z(G)` of a nilpotent group `G` of class at most `2`. -/
structure AssocLieRing (G : Type*) [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) where
  /-- Component in `G / Z(G)`. -/
  quot : Additive (G ⧸ Subgroup.center G)
  /-- Component in `Z(G)`. -/
  cent : Additive (Subgroup.center G)

instance {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) : Zero (AssocLieRing G hclass) where
  zero := ⟨0, 0⟩

instance {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) : Add (AssocLieRing G hclass) where
  add x y := ⟨x.quot + y.quot, x.cent + y.cent⟩

instance {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) : Neg (AssocLieRing G hclass) where
  neg x := ⟨-x.quot, -x.cent⟩

instance {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) : AddCommGroup (AssocLieRing G hclass) where
  add_assoc a b c := by
    cases a; cases b; cases c
    exact congrArg₂ AssocLieRing.mk (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := by
    cases a
    exact congrArg₂ AssocLieRing.mk (zero_add _) (zero_add _)
  add_zero a := by
    cases a
    exact congrArg₂ AssocLieRing.mk (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    cases a
    exact congrArg₂ AssocLieRing.mk (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := by
    cases a with | mk aq ac =>
    cases b with | mk bq bc =>
    refine congrArg₂ AssocLieRing.mk ?_ ?_
    · induction aq using Additive.rec with | ofMul qa =>
      induction bq using Additive.rec with | ofMul qb =>
      induction qa using QuotientGroup.induction_on with | H x =>
      induction qb using QuotientGroup.induction_on with | H y =>
      change Additive.ofMul (QuotientGroup.mk (x * y)) = Additive.ofMul (QuotientGroup.mk (y * x))
      congr 1
      rw [QuotientGroup.eq]
      have hcomm : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
        rw [commutatorElement_def]
        group
      rw [hcomm]
      exact (class2Comm hclass y⁻¹ x⁻¹).2
    · induction ac using Additive.rec with | ofMul za =>
      induction bc using Additive.rec with | ofMul zb =>
      change Additive.ofMul (za * zb) = Additive.ofMul (zb * za)
      congr 1
      exact Subtype.ext (Subgroup.mem_center_iff.mp zb.2 za)

instance {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) : Bracket (AssocLieRing G hclass) (AssocLieRing G hclass) where
  bracket x y := ⟨0, Additive.ofMul (class2QuotComm hclass x.quot.toMul y.quot.toMul)⟩

instance {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) : LieRing (AssocLieRing G hclass) where
  add_lie x y z := by
    rw [AssocLieRing.mk.injEq]
    refine ⟨(zero_add _).symm, ?_⟩
    change Additive.ofMul (class2QuotComm hclass (x.quot.toMul * y.quot.toMul) z.quot.toMul) =
      Additive.ofMul (class2QuotComm hclass x.quot.toMul z.quot.toMul) +
      Additive.ofMul (class2QuotComm hclass y.quot.toMul z.quot.toMul)
    induction x.quot.toMul using QuotientGroup.induction_on with | H a =>
    induction y.quot.toMul using QuotientGroup.induction_on with | H b =>
    induction z.quot.toMul using QuotientGroup.induction_on with | H c =>
    change Additive.ofMul (class2Comm hclass (a * b) c) =
      Additive.ofMul (class2Comm hclass a c * class2Comm hclass b c)
    congr 1
    ext
    change ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆
    rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
    have hbc : b * c * b⁻¹ * c⁻¹ * a = a * (b * c * b⁻¹ * c⁻¹) := by
      have h := (Subgroup.mem_center_iff.mp (class2Comm hclass b c).2 a).symm
      simpa only [class2Comm, commutatorElement_def] using h
    have hcom : (b * c * b⁻¹ * c⁻¹) * (a * c * a⁻¹ * c⁻¹) =
        (a * c * a⁻¹ * c⁻¹) * (b * c * b⁻¹ * c⁻¹) := by
      have h := Subgroup.mem_center_iff.mp (class2Comm hclass a c).2 (b * c * b⁻¹ * c⁻¹)
      simpa only [class2Comm, commutatorElement_def] using h
    calc a * b * c * (a * b)⁻¹ * c⁻¹
        = a * (b * c * b⁻¹ * c⁻¹) * c * a⁻¹ * c⁻¹ := by group
      _ = (b * c * b⁻¹ * c⁻¹) * (a * c * a⁻¹ * c⁻¹) := by
          rw [← hbc]
          group
      _ = (a * c * a⁻¹ * c⁻¹) * (b * c * b⁻¹ * c⁻¹) := hcom
  lie_add x y z := by
    rw [AssocLieRing.mk.injEq]
    refine ⟨(zero_add _).symm, ?_⟩
    change Additive.ofMul (class2QuotComm hclass x.quot.toMul (y.quot.toMul * z.quot.toMul)) =
      Additive.ofMul (class2QuotComm hclass x.quot.toMul y.quot.toMul) +
      Additive.ofMul (class2QuotComm hclass x.quot.toMul z.quot.toMul)
    induction x.quot.toMul using QuotientGroup.induction_on with | H a =>
    induction y.quot.toMul using QuotientGroup.induction_on with | H b =>
    induction z.quot.toMul using QuotientGroup.induction_on with | H c =>
    change Additive.ofMul (class2Comm hclass a (b * c)) =
      Additive.ofMul (class2Comm hclass a b * class2Comm hclass a c)
    congr 1
    ext
    change ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆
    rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
    have hac : a * c * a⁻¹ * c⁻¹ * b = b * (a * c * a⁻¹ * c⁻¹) := by
      have h := (Subgroup.mem_center_iff.mp (class2Comm hclass a c).2 b).symm
      simpa only [class2Comm, commutatorElement_def] using h
    calc a * (b * c) * a⁻¹ * (b * c)⁻¹
        = a * b * a⁻¹ * b⁻¹ * (b * (a * c * a⁻¹ * c⁻¹) * b⁻¹) := by group
      _ = (a * b * a⁻¹ * b⁻¹) * (a * c * a⁻¹ * c⁻¹) := by
          rw [← hac]; group
  lie_self x := by
    change AssocLieRing.mk 0 _ = AssocLieRing.mk 0 0
    rw [AssocLieRing.mk.injEq]
    refine ⟨rfl, ?_⟩
    induction x.quot.toMul using QuotientGroup.induction_on with | H a =>
    change Additive.ofMul (class2Comm hclass a a) = Additive.ofMul 1
    congr 1
    exact Subtype.ext (by change ⁅a, a⁆ = 1; exact commutatorElement_self a)
  leibniz_lie x y z := by
    rw [AssocLieRing.mk.injEq]
    refine ⟨(zero_add _).symm, ?_⟩
    change Additive.ofMul (class2QuotComm hclass x.quot.toMul 1) =
      Additive.ofMul (class2QuotComm hclass 1 z.quot.toMul) +
      Additive.ofMul (class2QuotComm hclass y.quot.toMul 1)
    have h1 : ∀ u, class2QuotComm hclass u 1 = 1 := by
      intro u
      induction u using QuotientGroup.induction_on with | H a =>
      change class2Comm hclass a 1 = 1
      exact Subtype.ext (by change ⁅a, 1⁆ = 1; exact commutatorElement_one_right a)
    have h2 : ∀ u, class2QuotComm hclass 1 u = 1 := by
      intro u
      induction u using QuotientGroup.induction_on with | H a =>
      change class2Comm hclass 1 a = 1
      exact Subtype.ext (by change ⁅1, a⁆ = 1; exact commutatorElement_one_left a)
    rw [h1, h2, h1]
    exact (zero_add (0 : Additive _)).symm

/-- For a finitely generated torsion-free nilpotent group `G` of nilpotency class at most `2`
and its associated Lie ring `L = (G / Z(G)) ⊕ Z(G)`, the normal subgroups of `G` of index `p^k`
are in bijection with the Lie ideals of `L` of additive index `p^k` for every prime `p` and `k : ℕ`. -/
theorem main :
    ∀ {G : Type*} [Group G] [Group.FG G] [IsMulTorsionFree G]
      [Group.IsNilpotent G] (hclass : Group.nilpotencyClass G ≤ 2)
      (p : ℕ), p.Prime → ∀ (k : ℕ),
      Nonempty
        ({ N : Subgroup G // N.Normal ∧ N.index = p ^ k } ≃
          { I : LieIdeal ℤ (AssocLieRing G hclass) //
            I.toSubmodule.toAddSubgroup.index = p ^ k }) := by
  sorry

end OMA.S_mo_221874
