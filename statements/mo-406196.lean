import Mathlib

/-!
# Fundamental group of hyperbolic 2-orbifold

Source: https://mathoverflow.net/questions/406196 (Jacques, 14 October 2021)
Credit: @sobrien032

Question (MathOverflow 406196, Jacques, 2021):
"Suppose $\Gamma$ is a cocompact lattice of $PSL_2(\mathbb{R})$. Then $\mathbb{H}^2/\Gamma$ has a
natural structure of orbifold. My questions are:
1. What is $\pi_1(\mathbb{H}^2/\Gamma)$?
2. What is $\pi_1^{orb}(\mathbb{H}^2/\Gamma)$?
I know that if $\Gamma$ is torsion free they both coincide with $\Gamma$."

`main` states both answers as determined in the comment by HJRW on MathOverflow 406196
(following classical theorems of Armstrong and Thurston):
1. For every basepoint `x` of the quotient space `ℍ / Γ`, its topological fundamental group
   `π₁(ℍ / Γ, x)` is isomorphic to `Γ ⧸ N`, where `N` is the normal subgroup of `Γ` generated
   by its torsion elements (elements of finite order).
2. For every basepoint `z ∈ ℍ`, the orbifold fundamental group `π₁ᵒʳᵇ(ℍ / Γ, z)` of the
   natural quotient orbifold structure on `ℍ / Γ` is isomorphic to `Γ`.

Definitions and conventions:
* `PSL(2, ℝ)` is Mathlib's `Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ`, equipped with the
  quotient topology from `SL(2, ℝ)`. It acts on the upper half-plane `ℍ` (`UpperHalfPlane`)
  by Möbius transformations via the canonical embedding `PSL(2, ℝ) ↪ PGL(2, ℝ)`
  (`Matrix.ProjectiveSpecialLinearGroup.toPGL`).
* A cocompact lattice `Γ` in `PSL(2, ℝ)` is a discrete subgroup `[DiscreteTopology Γ]` with
  compact quotient `[CompactSpace (PSL(2, ℝ) ⧸ Γ)]`. Because `PSL(2, ℝ)` is unimodular, any
  discrete cocompact subgroup automatically has finite covolume and is therefore a cocompact
  lattice.
* The underlying topological space `ℍ / Γ` is `MulAction.orbitRel.Quotient Γ ℍ` with the quotient
  topology, and `π₁(ℍ / Γ, x)` is Mathlib's `FundamentalGroup`.
* Torsion elements of `Γ` are elements satisfying Mathlib's `IsOfFinOrder`, and the normal
  subgroup they generate is `Subgroup.normalClosure {g : Γ | IsOfFinOrder g}`.
* Following Moerdijk, Adem–Leida–Ruan, and Bridson–Haefliger (Chapter III.𝒢), an orbifold
  structure is presented by a proper étale topological groupoid (`OrbifoldGroupoid`: a
  topological groupoid with Hausdorff object space whose source and target maps are local
  homeomorphisms and whose anchor map `g ↦ (src g, tgt g)` is proper). The natural orbifold
  structure on `ℍ / Γ` is the action groupoid `Γ ⋉ ℍ` (`hyperbolicOrbifoldGroupoid Γ`), whose
  orbit space is `ℍ / Γ`.
* The orbifold fundamental group `OrbifoldFundamentalGroup 𝒢 x` is defined for any topological
  groupoid `𝒢` via Haefliger's `𝒢`-paths (Bridson–Haefliger, Ch. III.𝒢, §3): formal
  concatenations of continuous paths in the object space and arrows in `𝒢.Mor`, modulo
  concatenation, path homotopy relative to endpoints, composition of arrows, and sliding
  across continuous paths of arrows in `𝒢.Mor`.
* Nothing of mathematical content was dropped; the final remark checking agreement with `Γ`
  when `Γ` is torsion-free is an immediate special case of `main`.
-/

namespace OMA.S_mo_406196

open scoped MatrixGroups UpperHalfPlane

/-- The Möbius action of `PSL(2, ℝ)` on the upper half-plane `ℍ`, induced by the canonical
inclusion `PSL(2, ℝ) ↪ PGL(2, ℝ)`. -/
noncomputable instance psl2RAction : MulAction PSL(2, ℝ) ℍ :=
  MulAction.compHom ℍ Matrix.ProjectiveSpecialLinearGroup.toPGL

/-- The Möbius action of `PSL(2, ℝ)` on `ℍ` is jointly continuous. -/
noncomputable instance instContinuousSMulPSL2R : ContinuousSMul PSL(2, ℝ) ℍ := by
  constructor
  have hq : IsOpenQuotientMap
      (Prod.map (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) (id : ℍ → ℍ)) :=
    (QuotientGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id
  rw [hq.isQuotientMap.continuous_iff]
  have hcomp : (fun p : PSL(2, ℝ) × ℍ ↦ p.1 • p.2) ∘
      Prod.map (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) id =
      fun p : SL(2, ℝ) × ℍ ↦ p.1 • p.2 := by
    ext ⟨g, z⟩
    refine congrArg UpperHalfPlane.coe ?_
    change (Matrix.SpecialLinearGroup.toGL g) • z = (Matrix.SpecialLinearGroup.mapGL ℝ g) • z
    congr 1
  rw [hcomp]
  exact continuous_smul

/-- A topological groupoid on a topological object space `Obj`: a small groupoid whose morphism
space carries a topology making the source, target, unit, inverse, and composition maps
continuous. -/
structure TopologicalGroupoid (Obj : Type) [TopologicalSpace Obj] where
  Mor : Type
  [topMor : TopologicalSpace Mor]
  src : Mor → Obj
  tgt : Mor → Obj
  id : Obj → Mor
  inv : Mor → Mor
  comp : (g₂ : Mor) → (g₁ : Mor) → tgt g₁ = src g₂ → Mor
  src_id (x : Obj) : src (id x) = x
  tgt_id (x : Obj) : tgt (id x) = x
  src_inv (g : Mor) : src (inv g) = tgt g
  tgt_inv (g : Mor) : tgt (inv g) = src g
  src_comp (g₂ g₁ : Mor) (h : tgt g₁ = src g₂) : src (comp g₂ g₁ h) = src g₁
  tgt_comp (g₂ g₁ : Mor) (h : tgt g₁ = src g₂) : tgt (comp g₂ g₁ h) = tgt g₂
  id_comp (g : Mor) : comp (id (tgt g)) g (src_id (tgt g)).symm = g
  comp_id (g : Mor) : comp g (id (src g)) (tgt_id (src g)) = g
  inv_comp (g : Mor) : comp (inv g) g (src_inv g).symm = id (src g)
  comp_inv (g : Mor) : comp g (inv g) (tgt_inv g) = id (tgt g)
  comp_assoc (g₃ g₂ g₁ : Mor) (h₁ : tgt g₁ = src g₂) (h₂ : tgt g₂ = src g₃) :
    comp g₃ (comp g₂ g₁ h₁) ((tgt_comp g₂ g₁ h₁).trans h₂) =
      comp (comp g₃ g₂ h₂) g₁ (h₁.trans (src_comp g₃ g₂ h₂).symm)
  continuous_src : Continuous src
  continuous_tgt : Continuous tgt
  continuous_id : Continuous id
  continuous_inv : Continuous inv
  continuous_comp :
    Continuous (fun p : {p : Mor × Mor // tgt p.2 = src p.1} ↦ comp p.1.1 p.1.2 p.2)

instance {Obj : Type} [TopologicalSpace Obj] (𝒢 : TopologicalGroupoid Obj) :
    TopologicalSpace 𝒢.Mor := 𝒢.topMor

/-- An orbifold groupoid is a proper étale topological groupoid with Hausdorff object space. -/
structure OrbifoldGroupoid (Obj : Type) [TopologicalSpace Obj] extends
    TopologicalGroupoid Obj where
  t2Obj : T2Space Obj
  isLocalHomeomorph_src : IsLocalHomeomorph src
  isLocalHomeomorph_tgt : IsLocalHomeomorph tgt
  isProperMap_anchor : IsProperMap (fun g : Mor ↦ (src g, tgt g))

/-- A `𝒢`-path (in the sense of Haefliger / Bridson–Haefliger) from `x` to `y` in a topological
groupoid `𝒢`: a finite formal concatenation of continuous paths in `Obj` and arrows in `𝒢.Mor`. -/
inductive GPath {Obj : Type} [TopologicalSpace Obj] (𝒢 : TopologicalGroupoid Obj) :
    Obj → Obj → Type
  | path {x y : Obj} (c : Path x y) : GPath 𝒢 x y
  | arrow {x y : Obj} (g : 𝒢.Mor) (hs : 𝒢.src g = x) (ht : 𝒢.tgt g = y) : GPath 𝒢 x y
  | comp {x y z : Obj} (p : GPath 𝒢 x y) (q : GPath 𝒢 y z) : GPath 𝒢 x z

/-- Reversal of a `𝒢`-path. -/
def GPath.symm {Obj : Type} [TopologicalSpace Obj] {𝒢 : TopologicalGroupoid Obj} :
    ∀ {x y : Obj}, GPath 𝒢 x y → GPath 𝒢 y x
  | _, _, .path c => .path c.symm
  | _, _, .arrow g hs ht => .arrow (𝒢.inv g) ((𝒢.src_inv g).trans ht) ((𝒢.tgt_inv g).trans hs)
  | _, _, .comp p q => .comp q.symm p.symm

/-- Haefliger homotopy equivalence of `𝒢`-paths relative to endpoints. -/
inductive GPathRel {Obj : Type} [TopologicalSpace Obj] (𝒢 : TopologicalGroupoid Obj) :
    ∀ {x y : Obj}, GPath 𝒢 x y → GPath 𝒢 x y → Prop
  | refl {x y : Obj} (p : GPath 𝒢 x y) : GPathRel 𝒢 p p
  | symm {x y : Obj} {p q : GPath 𝒢 x y} : GPathRel 𝒢 p q → GPathRel 𝒢 q p
  | trans {x y : Obj} {p q r : GPath 𝒢 x y} :
      GPathRel 𝒢 p q → GPathRel 𝒢 q r → GPathRel 𝒢 p r
  | comp_congr {x y z : Obj} {p₁ p₂ : GPath 𝒢 x y} {q₁ q₂ : GPath 𝒢 y z} :
      GPathRel 𝒢 p₁ p₂ → GPathRel 𝒢 q₁ q₂ → GPathRel 𝒢 (p₁.comp q₁) (p₂.comp q₂)
  | comp_assoc {w x y z : Obj} (p : GPath 𝒢 w x) (q : GPath 𝒢 x y) (r : GPath 𝒢 y z) :
      GPathRel 𝒢 ((p.comp q).comp r) (p.comp (q.comp r))
  | path_refl_comp {x y : Obj} (p : GPath 𝒢 x y) :
      GPathRel 𝒢 ((GPath.path (Path.refl x)).comp p) p
  | comp_path_refl {x y : Obj} (p : GPath 𝒢 x y) :
      GPathRel 𝒢 (p.comp (GPath.path (Path.refl y))) p
  | arrow_id (x : Obj) :
      GPathRel 𝒢 (GPath.arrow (𝒢.id x) (𝒢.src_id x) (𝒢.tgt_id x)) (GPath.path (Path.refl x))
  | arrow_comp {x y z : Obj} (g₁ g₂ : 𝒢.Mor)
      (hs₁ : 𝒢.src g₁ = x) (ht₁ : 𝒢.tgt g₁ = y) (hs₂ : 𝒢.src g₂ = y) (ht₂ : 𝒢.tgt g₂ = z) :
      GPathRel 𝒢 ((GPath.arrow g₁ hs₁ ht₁).comp (GPath.arrow g₂ hs₂ ht₂))
        (GPath.arrow (𝒢.comp g₂ g₁ (ht₁.trans hs₂.symm))
          ((𝒢.src_comp g₂ g₁ _).trans hs₁) ((𝒢.tgt_comp g₂ g₁ _).trans ht₂))
  | path_trans {x y z : Obj} (c₁ : Path x y) (c₂ : Path y z) :
      GPathRel 𝒢 ((GPath.path c₁).comp (GPath.path c₂)) (GPath.path (c₁.trans c₂))
  | path_homotopic {x y : Obj} {c₁ c₂ : Path x y} (h : c₁.Homotopic c₂) :
      GPathRel 𝒢 (GPath.path c₁) (GPath.path c₂)
  | slide (γ : C(unitInterval, 𝒢.Mor)) {x₀ x₁ y₀ y₁ : Obj}
      (hs₀ : 𝒢.src (γ 0) = x₀) (hs₁ : 𝒢.src (γ 1) = x₁)
      (ht₀ : 𝒢.tgt (γ 0) = y₀) (ht₁ : 𝒢.tgt (γ 1) = y₁) :
      GPathRel 𝒢
        ((GPath.arrow (γ 0) hs₀ ht₀).comp
          (GPath.path ⟨⟨fun t ↦ 𝒢.tgt (γ t), 𝒢.continuous_tgt.comp γ.continuous⟩, ht₀, ht₁⟩))
        ((GPath.path ⟨⟨fun t ↦ 𝒢.src (γ t), 𝒢.continuous_src.comp γ.continuous⟩, hs₀, hs₁⟩).comp
          (GPath.arrow (γ 1) hs₁ ht₁))

/-- The orbifold (Haefliger) fundamental group of a topological groupoid `𝒢` based at `x ∈ Obj`,
defined as `𝒢`-loops based at `x` modulo Haefliger homotopy equivalence. -/
def OrbifoldFundamentalGroup {Obj : Type} [TopologicalSpace Obj]
    (𝒢 : TopologicalGroupoid Obj) (x : Obj) : Type :=
  Quot (GPathRel 𝒢 (x := x) (y := x))

/-- Group structure on `OrbifoldFundamentalGroup 𝒢 x` under concatenation of `𝒢`-loops. -/
noncomputable instance instGroupOrbifoldFundamentalGroup {Obj : Type} [TopologicalSpace Obj]
    (𝒢 : TopologicalGroupoid Obj) (x : Obj) :
    Group (OrbifoldFundamentalGroup 𝒢 x) where
  mul := Quot.lift₂ (fun p q ↦ Quot.mk _ (p.comp q))
    (fun _ _ _ h ↦ Quot.sound (.comp_congr (.refl _) h))
    (fun _ _ _ h ↦ Quot.sound (.comp_congr h (.refl _)))
  one := Quot.mk _ (GPath.path (Path.refl x))
  inv := Quot.lift (fun p ↦ Quot.mk _ p.symm) (by
    have huniq_inv : ∀ (u v : 𝒢.Mor) (hu : 𝒢.tgt v = 𝒢.src u),
        𝒢.comp u v hu = 𝒢.id (𝒢.src v) → u = 𝒢.inv v := by
      intro u v hu huv
      have h1 : 𝒢.comp u (𝒢.comp v (𝒢.inv v) (𝒢.tgt_inv v))
          ((𝒢.tgt_comp v (𝒢.inv v) (𝒢.tgt_inv v)).trans hu) = u := by
        have hcv := 𝒢.comp_inv v
        have h2 : 𝒢.comp u (𝒢.comp v (𝒢.inv v) (𝒢.tgt_inv v))
            ((𝒢.tgt_comp v (𝒢.inv v) (𝒢.tgt_inv v)).trans hu) =
            𝒢.comp u (𝒢.id (𝒢.src u)) (𝒢.tgt_id (𝒢.src u)) := by
          grind
        exact h2.trans (𝒢.comp_id u)
      have h3 : 𝒢.comp (𝒢.comp u v hu) (𝒢.inv v)
          ((𝒢.tgt_inv v).trans (𝒢.src_comp u v hu).symm) = 𝒢.inv v := by
        have h4 : 𝒢.comp (𝒢.comp u v hu) (𝒢.inv v)
            ((𝒢.tgt_inv v).trans (𝒢.src_comp u v hu).symm) =
            𝒢.comp (𝒢.id (𝒢.tgt (𝒢.inv v))) (𝒢.inv v) (𝒢.src_id _).symm := by
          grind [𝒢.tgt_inv v]
        exact h4.trans (𝒢.id_comp (𝒢.inv v))
      exact h1.symm.trans ((𝒢.comp_assoc u v (𝒢.inv v) (𝒢.tgt_inv v) hu).trans h3)
    have hsymm : ∀ {a b : Obj} {p q : GPath 𝒢 a b},
        GPathRel 𝒢 p q → GPathRel 𝒢 p.symm q.symm := by
      intro a b p q h
      induction h with
      | refl p => exact .refl p.symm
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | comp_congr _ _ ih₁ ih₂ => exact .comp_congr ih₂ ih₁
      | comp_assoc p q r => exact (GPathRel.comp_assoc r.symm q.symm p.symm).symm
      | path_refl_comp p =>
        refine .trans (.comp_congr (.refl p.symm) ?_) (.comp_path_refl p.symm)
        exact .path_homotopic (by rw [Path.refl_symm])
      | comp_path_refl p =>
        refine .trans (.comp_congr ?_ (.refl p.symm)) (.path_refl_comp p.symm)
        exact .path_homotopic (by rw [Path.refl_symm])
      | arrow_id z =>
        have hid : 𝒢.inv (𝒢.id z) = 𝒢.id z :=
          (huniq_inv (𝒢.id z) (𝒢.id z) ((𝒢.tgt_id z).trans (𝒢.src_id z).symm)
            (by
              have hci := 𝒢.comp_id (𝒢.id z)
              grind [𝒢.src_id z])).symm
        have hpath : GPath.arrow (𝒢.inv (𝒢.id z)) ((𝒢.src_inv _).trans (𝒢.tgt_id z))
            ((𝒢.tgt_inv _).trans (𝒢.src_id z)) =
            GPath.arrow (𝒢.id z) (𝒢.src_id z) (𝒢.tgt_id z) := by
          congr 1
        dsimp only [GPath.symm]
        rw [hpath, Path.refl_symm]
        exact .arrow_id z
      | arrow_comp g₁ g₂ hs₁ ht₁ hs₂ ht₂ =>
        have h12 : 𝒢.tgt g₁ = 𝒢.src g₂ := ht₁.trans hs₂.symm
        have h21 : 𝒢.tgt (𝒢.inv g₂) = 𝒢.src (𝒢.inv g₁) :=
          ((𝒢.tgt_inv g₂).trans hs₂).trans ((𝒢.src_inv g₁).trans ht₁).symm
        have hc_tgt : 𝒢.tgt (𝒢.comp g₂ g₁ h12) = 𝒢.src (𝒢.comp (𝒢.inv g₁) (𝒢.inv g₂) h21) :=
          (𝒢.tgt_comp g₂ g₁ h12).trans ((𝒢.src_comp (𝒢.inv g₁) (𝒢.inv g₂) h21).trans (𝒢.src_inv g₂)).symm
        have hinv : 𝒢.comp (𝒢.inv g₁) (𝒢.inv g₂) h21 = 𝒢.inv (𝒢.comp g₂ g₁ h12) := by
          refine huniq_inv _ _ hc_tgt ?_
          rw [← 𝒢.comp_assoc (𝒢.inv g₁) (𝒢.inv g₂) (𝒢.comp g₂ g₁ h12)]
          have hmid : 𝒢.comp (𝒢.inv g₂) (𝒢.comp g₂ g₁ h12)
              ((𝒢.tgt_comp g₂ g₁ h12).trans (𝒢.src_inv g₂).symm) = g₁ := by
            rw [𝒢.comp_assoc (𝒢.inv g₂) g₂ g₁]
            have h2 := 𝒢.inv_comp g₂
            have h3 : 𝒢.comp (𝒢.comp (𝒢.inv g₂) g₂ (𝒢.src_inv g₂).symm) g₁
                (h12.trans (𝒢.src_comp (𝒢.inv g₂) g₂ (𝒢.src_inv g₂).symm).symm) =
                𝒢.comp (𝒢.id (𝒢.tgt g₁)) g₁ (𝒢.src_id (𝒢.tgt g₁)).symm := by
              grind
            exact h3.trans (𝒢.id_comp g₁)
          have hstep : 𝒢.comp (𝒢.inv g₁) (𝒢.comp (𝒢.inv g₂) (𝒢.comp g₂ g₁ h12)
              ((𝒢.tgt_comp g₂ g₁ h12).trans (𝒢.src_inv g₂).symm))
              ((𝒢.tgt_comp (𝒢.inv g₂) (𝒢.comp g₂ g₁ h12) _).trans h21) =
              𝒢.comp (𝒢.inv g₁) g₁ (𝒢.src_inv g₁).symm := by
            grind
          exact hstep.trans ((𝒢.inv_comp g₁).trans (congrArg 𝒢.id (𝒢.src_comp g₂ g₁ h12).symm))
        dsimp only [GPath.symm]
        refine .trans (.arrow_comp (𝒢.inv g₂) (𝒢.inv g₁) _ _ _ _) ?_
        have heq : GPath.arrow (𝒢.comp (𝒢.inv g₁) (𝒢.inv g₂) h21)
            ((𝒢.src_comp _ _ _).trans ((𝒢.src_inv g₂).trans ht₂))
            ((𝒢.tgt_comp _ _ _).trans ((𝒢.tgt_inv g₁).trans hs₁)) =
            GPath.arrow (𝒢.inv (𝒢.comp g₂ g₁ h12))
              ((𝒢.src_inv _).trans ((𝒢.tgt_comp g₂ g₁ h12).trans ht₂))
              ((𝒢.tgt_inv _).trans ((𝒢.src_comp g₂ g₁ h12).trans hs₁)) := by
          congr 1
        rw [heq]
        exact .refl _
      | path_trans c₁ c₂ =>
        dsimp only [GPath.symm]
        refine .trans (GPathRel.path_trans c₂.symm c₁.symm) ?_
        rw [← Path.trans_symm]
        exact .refl _
      | path_homotopic h => exact .path_homotopic h.symm₂
      | @slide γ x₀ x₁ y₀ y₁ hs₀ hs₁ ht₀ ht₁ =>
        dsimp only [GPath.symm]
        let γ' : C(unitInterval, 𝒢.Mor) :=
          ⟨fun t ↦ 𝒢.inv (γ (unitInterval.symm t)),
            𝒢.continuous_inv.comp (γ.continuous.comp unitInterval.continuous_symm)⟩
        have hγ'0 : γ' 0 = 𝒢.inv (γ 1) := by simp [γ']
        have hγ'1 : γ' 1 = 𝒢.inv (γ 0) := by simp [γ']
        have hs₀' : 𝒢.src (γ' 0) = y₁ := by rw [hγ'0]; exact (𝒢.src_inv (γ 1)).trans ht₁
        have hs₁' : 𝒢.src (γ' 1) = y₀ := by rw [hγ'1]; exact (𝒢.src_inv (γ 0)).trans ht₀
        have ht₀' : 𝒢.tgt (γ' 0) = x₁ := by rw [hγ'0]; exact (𝒢.tgt_inv (γ 1)).trans hs₁
        have ht₁' : 𝒢.tgt (γ' 1) = x₀ := by rw [hγ'1]; exact (𝒢.tgt_inv (γ 0)).trans hs₀
        have hslide := GPathRel.slide (𝒢 := 𝒢) γ' hs₀' hs₁' ht₀' ht₁'
        have harrow_eq : ∀ {u v : Obj} {g₁ g₂ : 𝒢.Mor} (hg : g₁ = g₂)
            (h₁ : 𝒢.src g₁ = u) (h₂ : 𝒢.tgt g₁ = v) (h₃ : 𝒢.src g₂ = u) (h₄ : 𝒢.tgt g₂ = v),
            GPath.arrow g₁ h₁ h₂ = GPath.arrow g₂ h₃ h₄ := by
          rintro _ _ _ _ rfl _ _ _ _; rfl
        have ha0 := harrow_eq hγ'0 hs₀' ht₀' ((𝒢.src_inv (γ 1)).trans ht₁) ((𝒢.tgt_inv (γ 1)).trans hs₁)
        have ha1 := harrow_eq hγ'1 hs₁' ht₁' ((𝒢.src_inv (γ 0)).trans ht₀) ((𝒢.tgt_inv (γ 0)).trans hs₀)
        have hp₁ : (⟨⟨fun t ↦ 𝒢.tgt (γ' t), 𝒢.continuous_tgt.comp γ'.continuous⟩,
            ht₀', ht₁'⟩ : Path _ _) =
            (⟨⟨fun t ↦ 𝒢.src (γ t), 𝒢.continuous_src.comp γ.continuous⟩, hs₀, hs₁⟩ : Path _ _).symm := by
          ext t
          exact 𝒢.tgt_inv (γ (unitInterval.symm t))
        have hp₂ : (⟨⟨fun t ↦ 𝒢.src (γ' t), 𝒢.continuous_src.comp γ'.continuous⟩,
            hs₀', hs₁'⟩ : Path _ _) =
            (⟨⟨fun t ↦ 𝒢.tgt (γ t), 𝒢.continuous_tgt.comp γ.continuous⟩, ht₀, ht₁⟩ : Path _ _).symm := by
          ext t
          exact 𝒢.src_inv (γ (unitInterval.symm t))
        rw [ha0, ha1, hp₁, hp₂] at hslide
        exact hslide.symm
    exact fun _ _ h ↦ Quot.sound (hsymm h))
  mul_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact Quot.sound (.comp_assoc a b c)
  one_mul a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (.path_refl_comp a)
  mul_one a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (.comp_path_refl a)
  inv_mul_cancel a := by
    have hinv : ∀ {y z : Obj} (p : GPath 𝒢 y z),
        GPathRel 𝒢 (p.symm.comp p) (.path (.refl z)) := by
      intro y z p
      induction p with
      | path c =>
        exact (GPathRel.path_trans c.symm c).trans
          (.path_homotopic ⟨(Path.Homotopy.reflSymmTrans c).symm⟩)
      | @arrow x' y' g hs ht =>
        subst ht
        dsimp only [GPath.symm]
        refine .trans (.arrow_comp (𝒢.inv g) g _ _ hs rfl) ?_
        have heq : GPath.arrow (𝒢.comp g (𝒢.inv g) (((𝒢.tgt_inv g).trans hs).trans hs.symm))
            ((𝒢.src_comp g (𝒢.inv g) _).trans ((𝒢.src_inv g).trans rfl))
            ((𝒢.tgt_comp g (𝒢.inv g) _).trans rfl) =
            GPath.arrow (𝒢.id (𝒢.tgt g)) (𝒢.src_id (𝒢.tgt g)) (𝒢.tgt_id (𝒢.tgt g)) := by
          have hcomp : 𝒢.comp g (𝒢.inv g) (((𝒢.tgt_inv g).trans hs).trans hs.symm) =
              𝒢.id (𝒢.tgt g) := 𝒢.comp_inv g
          congr 1
        rw [heq]
        exact .arrow_id (𝒢.tgt g)
      | comp p q ihp ihq =>
        refine .trans (GPathRel.comp_assoc q.symm p.symm (p.comp q)) ?_
        refine .trans (.comp_congr (.refl q.symm) ((GPathRel.comp_assoc p.symm p q).symm)) ?_
        refine .trans (.comp_congr (.refl q.symm) (.comp_congr ihp (.refl q))) ?_
        refine .trans (.comp_congr (.refl q.symm) (.path_refl_comp q)) ihq
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (hinv a)

/-- The natural orbifold structure on `ℍ / Γ` for a discrete subgroup `Γ ≤ PSL(2, ℝ)`, given by
the proper étale action groupoid `Γ ⋉ ℍ`. -/
noncomputable def hyperbolicOrbifoldGroupoid (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    OrbifoldGroupoid ℍ where
  Mor := Γ × ℍ
  src := Prod.snd
  tgt := fun p ↦ p.1 • p.2
  id := fun z ↦ (1, z)
  inv := fun p ↦ (p.1⁻¹, p.1 • p.2)
  comp := fun g₂ g₁ _ ↦ (g₂.1 * g₁.1, g₁.2)
  src_id := fun _ ↦ rfl
  tgt_id := fun z ↦ one_smul Γ z
  src_inv := fun _ ↦ rfl
  tgt_inv := fun p ↦ inv_smul_smul p.1 p.2
  src_comp := fun _ _ _ ↦ rfl
  tgt_comp := fun g₂ g₁ h ↦ by dsimp only; rw [mul_smul, h]
  id_comp := fun g ↦ Prod.ext (one_mul g.1) rfl
  comp_id := fun g ↦ Prod.ext (mul_one g.1) rfl
  inv_comp := fun g ↦ Prod.ext (inv_mul_cancel g.1) rfl
  comp_inv := fun g ↦ Prod.ext (mul_inv_cancel g.1) rfl
  comp_assoc := fun g₃ g₂ g₁ _ _ ↦ Prod.ext (mul_assoc g₃.1 g₂.1 g₁.1).symm rfl
  continuous_src := continuous_snd
  continuous_tgt := continuous_smul
  continuous_id := continuous_const.prodMk continuous_id
  continuous_inv := (continuous_inv.comp continuous_fst).prodMk continuous_smul
  continuous_comp :=
    ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).mul
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  t2Obj := inferInstance
  isLocalHomeomorph_src := by
    intro ⟨γ, z⟩
    refine ⟨{
      toFun := Prod.snd
      invFun := fun w ↦ (γ, w)
      source := {γ} ×ˢ Set.univ
      target := Set.univ
      map_source' := fun _ _ ↦ trivial
      map_target' := fun _ _ ↦ ⟨rfl, trivial⟩
      left_inv' := fun p hp ↦ Prod.ext hp.1.symm rfl
      right_inv' := fun _ _ ↦ rfl
      open_source := (isOpen_discrete {γ}).prod isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := continuous_snd.continuousOn
      continuousOn_invFun := (continuous_const.prodMk continuous_id).continuousOn },
      ⟨rfl, trivial⟩, rfl⟩
  isLocalHomeomorph_tgt := by
    intro ⟨γ, z⟩
    refine ⟨{
      toFun := fun p ↦ p.1 • p.2
      invFun := fun w ↦ (γ, γ⁻¹ • w)
      source := {γ} ×ˢ Set.univ
      target := Set.univ
      map_source' := fun _ _ ↦ trivial
      map_target' := fun _ _ ↦ ⟨rfl, trivial⟩
      left_inv' := fun p hp ↦ Prod.ext hp.1.symm (by rw [hp.1, inv_smul_smul])
      right_inv' := fun w _ ↦ smul_inv_smul γ w
      open_source := (isOpen_discrete {γ}).prod isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := continuous_smul.continuousOn
      continuousOn_invFun := (continuous_const.prodMk (continuous_const_smul γ⁻¹)).continuousOn },
      ⟨rfl, trivial⟩, rfl⟩
  isProperMap_anchor := by
    have hmk : ∀ (g : SL(2, ℝ)) (z : ℍ), (QuotientGroup.mk g : PSL(2, ℝ)) • z = g • z := by
      intro g z
      change (Matrix.SpecialLinearGroup.toGL g) • z = (Matrix.SpecialLinearGroup.mapGL ℝ g) • z
      congr 1
    have htrans_psl : MulAction.IsPretransitive PSL(2, ℝ) ℍ :=
      MulAction.IsPretransitive.of_smul_eq (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ))
        (fun {g z} ↦ hmk g z)
    have hproper_orb : IsProperMap (fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I) := by
      refine isProperMap_of_comp_of_surj (f := (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)))
        (g := fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I)
        QuotientGroup.continuous_mk (continuous_smul.comp (continuous_id.prodMk continuous_const)) ?_
        QuotientGroup.mk_surjective
      have hcomp : (fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I) ∘
          (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) = fun g : SL(2, ℝ) ↦ g • UpperHalfPlane.I := by
        funext g
        exact hmk g UpperHalfPlane.I
      rw [hcomp]
      exact UpperHalfPlane.isProperMap_smul_I
    have hproper_psl : ProperSMul PSL(2, ℝ) ℍ :=
      MulAction.properSMul_of_proper_orbitMap hproper_orb
    have hclosed_center : IsClosed (Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) := by
      have : (Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) =
          ⋂ g : SL(2, ℝ), {x : SL(2, ℝ) | g * x = x * g} := by
        ext x
        simp [Subgroup.mem_center_iff]
      rw [this]
      exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const.mul continuous_id)
        (continuous_id.mul continuous_const)
    have ht2_psl : T2Space PSL(2, ℝ) := QuotientGroup.instT2Space
    have hclosed_Γ : IsClosed (Γ : Set PSL(2, ℝ)) := Subgroup.isClosed_of_discrete
    have hproper_Γ : ProperSMul Γ ℍ := inferInstance
    exact (Homeomorph.prodComm ℍ ℍ).isProperMap.comp ProperSMul.isProperMap_smul_pair

/-- For any cocompact lattice `Γ ≤ PSL(2, ℝ)`, the topological fundamental group of `ℍ / Γ` is
isomorphic to `Γ` modulo the normal subgroup generated by its torsion elements, and the orbifold
fundamental group of the quotient orbifold `ℍ / Γ` is isomorphic to `Γ`. -/
theorem main :
    ∀ (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] [CompactSpace (PSL(2, ℝ) ⧸ Γ)],
      (∀ x : MulAction.orbitRel.Quotient Γ ℍ,
        Nonempty (FundamentalGroup (MulAction.orbitRel.Quotient Γ ℍ) x ≃*
          Γ ⧸ Subgroup.normalClosure {g : Γ | IsOfFinOrder g})) ∧
      (∀ z : ℍ,
        Nonempty (OrbifoldFundamentalGroup (hyperbolicOrbifoldGroupoid Γ).toTopologicalGroupoid z ≃*
          Γ)) := by
  sorry

end OMA.S_mo_406196
