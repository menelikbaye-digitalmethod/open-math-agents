import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1

/-! Separate geometric three-division from the arithmetic splitting-field bound for the Selmer group. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H2.R1.H1
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1

open CategoryTheory Limits TopRep ContinuousCohomology WeierstrassCurve
open scoped Classical

-- The normalization uses the Kummer argument, as in Milne, Elliptic Curves, Chapter IV.
private theorem quotient_for_homology {k : Type*} [Ring k] [TopologicalSpace k]
    (C : CochainComplex (TopModuleCat k) ℕ) :
    ∃ e : C.homology 1 ≅ TopModuleCat.coker (C.toCycles 0 1),
      CategoryStruct.comp (C.homologyπ 1) e.hom = TopModuleCat.cokerπ (C.toCycles 0 1) := by
  let h := C.homologyIsCokernel 0 1 (by simp)
  let c := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  exact ⟨IsColimit.coconePointUniqueUpToIso h c,
    IsColimit.comp_coconePointUniqueUpToIso_hom h c WalkingParallelPair.one⟩

private theorem homologyπ_surj {k : Type*} [Ring k] [TopologicalSpace k]
    (C : CochainComplex (TopModuleCat k) ℕ) : Function.Surjective (C.homologyπ 1) := by
  obtain ⟨e, he⟩ := quotient_for_homology C
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles 0 1) (e.hom x)
  have h := (ConcreteCategory.congr_hom he z).trans hz
  change e.hom (C.homologyπ 1 z) = e.hom x at h
  refine ⟨z, ?_⟩
  have hh := congrArg e.inv h
  simpa only [← ConcreteCategory.comp_apply e.hom, e.hom_inv_id,
    ConcreteCategory.id_apply] using hh

private theorem coboundary_of_class_zero {k : Type*} [Ring k] [TopologicalSpace k]
    (C : CochainComplex (TopModuleCat k) ℕ) (z : C.cycles 1) (hz : C.homologyπ 1 z = 0) :
    ∃ b : C.X 0, C.toCycles 0 1 b = z := by
  obtain ⟨e, he⟩ := quotient_for_homology C
  have h := (ConcreteCategory.congr_hom he z).symm
  change (C.toCycles 0 1).hom.range.mkQ z = e.hom (C.homologyπ 1 z) at h
  rw [hz, map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero _).mp h

private theorem cycles_inj {k : Type*} [Ring k] [TopologicalSpace k]
    (C : CochainComplex (TopModuleCat k) ℕ) : Function.Injective (C.iCycles 1) := by
  let e := IsLimit.conePointUniqueUpToIso (C.cyclesIsKernel 1 2 (by simp))
    (TopModuleCat.isLimitKer (C.d 1 2))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (C.d 1 2)) = C.iCycles 1 :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  have h (a : C.cycles 1) : (e.hom a).1 = C.iCycles 1 a :=
    (TopModuleCat.kerι_apply _ _).symm.trans (ConcreteCategory.congr_hom he a)
  intro a b hab
  have hh := congrArg e.inv (Subtype.ext ((h a).trans (hab.trans (h b).symm)))
  simpa only [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply] using hh

private theorem divide_degree_zero {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G) (n : ℕ)
    (horbit : ∀ a : X, Continuous (fun g : G ↦ X.ρ g a))
    (hdiv : Function.Surjective (fun a : X ↦ n • a)) :
    Function.Surjective (fun b : (homogeneousCochains X).X 0 ↦ n • b) := by
  intro b
  obtain ⟨a, ha⟩ := hdiv (b.1 1)
  change n • a = b.1 1 at ha
  let f : C(G, X) := ⟨fun g ↦ X.ρ g a, horbit a⟩
  have hf : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    change X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ x a
    have h := map_mul X.ρ g (g⁻¹ * x)
    rw [mul_inv_cancel_left] at h
    exact (DFunLike.congr_fun h a).symm
  refine ⟨⟨f, hf⟩, ?_⟩
  have hb (g : G) : X.ρ g (b.1 1) = b.1 g := by
    have h := DFunLike.congr_fun (b.2 g) g
    change X.ρ g (b.1 (g⁻¹ * g)) = b.1 g at h
    simpa only [inv_mul_cancel] using h
  apply Subtype.ext
  ext x
  change n • X.ρ x a = b.1 x
  rw [← map_nsmul, ha, hb]

private theorem lift_torsion {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep k G) (n : ℕ) (horbit : ∀ a : X, Continuous (fun g : G ↦ X.ρ g a))
    (hdiv : Function.Surjective (fun a : X ↦ n • a))
    (x : continuousCohomology 1 X) (hx : n • x = 0) :
    ∃ z : cocycles X 1, n • z = 0 ∧ π X 1 z = x := by
  let C := homogeneousCochains X
  obtain ⟨z, hz⟩ := homologyπ_surj C x
  obtain ⟨b, hb⟩ := coboundary_of_class_zero C (n • z) (by rw [map_nsmul, hz, hx])
  obtain ⟨a, ha⟩ := divide_degree_zero X n horbit hdiv b
  change n • a = b at ha
  refine ⟨z - C.toCycles 0 1 a, ?_, ?_⟩
  · rw [nsmul_sub, ← map_nsmul, ha, hb, sub_self]
  · rw [map_sub]
    change C.homologyπ 1 z - C.homologyπ 1 (C.toCycles 0 1 a) = x
    have h : C.homologyπ 1 (C.toCycles 0 1 a) = 0 :=
      ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ 0 1) a
    rw [hz, h, sub_zero]

private theorem coordinate_lc {K : Type*} [Field K] (a : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ a) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) a
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) :=
    continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) a) = a at ht
  simpa using congrArg σ ht

private theorem orbit_continuous {K : Type*} [Field K] (E : Affine K) (P : E.galoisRepresentation) :
    Continuous (fun σ : Field.absoluteGaloisGroup K ↦ E.galoisRepresentation.ρ σ P) := by
  suffices h : IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦
      E.galoisRepresentation.ρ σ P) from h.continuous
  change IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦
    Affine.Point.map (W' := E) σ.toAlgHom P)
  cases P with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(coordinate_lc x).eventually_eq σ, (coordinate_lc y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

set_option maxHeartbeats 800000 in
private theorem cochain_diff {k G : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep k G) (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y =
      ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x := by
  let C := homogeneousCochains X
  let s := C.iCycles 1 z
  have h : C.d 1 2 s = 0 := ConcreteCategory.congr_hom (C.iCycles_d 1 2) z
  have hh := congrArg (fun t : C.X 2 ↦ t.1 1 x y) h
  change ((C.d 1 2).hom s).1 1 x y = 0 at hh
  rw [homogeneousCochains.d_apply] at hh
  change s.1 x y - (s.1 1 y - s.1 1 x) = 0 at hh
  exact sub_eq_zero.mp hh

/-- Division by three over the algebraic closure. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Function.Surjective (fun P : E.galoisRepresentation ↦ (3 : ℕ) • P)

/-- The geometric three-torsion consists of finitely many points. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {P : E.galoisRepresentation // (3 : ℕ) • P = 0}

/-- A single finite extension splits the locally trivial three-torsion cocycles.
The evaluation at `(1, σ)` is the inhomogeneous cocycle. Over the field of
three-division points and cube roots of unity, the local conditions restrict the
Kummer classes to units modulo cubes away from a fixed finite set of primes. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧
      ∀ (z : cocycles E.galoisRepresentation 1),
        (3 : ℕ) • z = 0 → π E.galoisRepresentation 1 z ∈ E.tateShafarevich →
        ∀ σ ∈ F.fixingSubgroup,
          ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ = 0

section

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro hdiv htors hsplit K _ _ _ E _
  let X := E.galoisRepresentation
  let C := homogeneousCochains X
  let Z := {z : cocycles X 1 // (3 : ℕ) • z = 0 ∧ π X 1 z ∈ E.tateShafarevich}
  obtain ⟨F, hF, hv⟩ := hsplit K E
  let : FiniteDimensional K F := hF
  let S : Subgroup (Field.absoluteGaloisGroup K) := F.fixingSubgroup
  let Q := Field.absoluteGaloisGroup K ⧸ S
  have : Finite Q := Nat.finite_of_card_ne_zero (by
    change F.fixingSubgroup.index ≠ 0
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne')
  have : Finite {P : X // (3 : ℕ) • P = 0} := htors K E
  let ev (z : cocycles X 1) (σ : Field.absoluteGaloisGroup K) : X := (C.iCycles 1 z).1 1 σ
  have ev_mul (z : cocycles X 1) (σ τ : Field.absoluteGaloisGroup K) :
      ev z (σ * τ) = ev z σ + X.ρ σ (ev z τ) := by
    have h := DFunLike.congr_fun (DFunLike.congr_fun ((C.iCycles 1 z).2 σ) σ) (σ * τ)
    change X.ρ σ ((C.iCycles 1 z).1 (σ⁻¹ * σ) (σ⁻¹ * (σ * τ))) =
      (C.iCycles 1 z).1 σ (σ * τ) at h
    rw [inv_mul_cancel, inv_mul_cancel_left] at h
    have h' : X.ρ σ (ev z τ) = ev z (σ * τ) - ev z σ :=
      h.trans (cochain_diff X z σ (σ * τ))
    rw [h']
    abel
  have hcoset (z : Z) (σ : Field.absoluteGaloisGroup K) :
      ev z.val (QuotientGroup.mk σ : Q).out = ev z.val σ := by
    obtain ⟨τ, hτ⟩ := QuotientGroup.mk_out_eq_mul S σ
    have hzero : ev z.val τ.val = 0 := hv z.val z.property.1 z.property.2 τ.val τ.property
    rw [hτ, ev_mul, hzero, map_zero, add_zero]
  let eval (z : Z) (q : Q) : {P : X // (3 : ℕ) • P = 0} :=
    ⟨ev z.val q.out, by
      have h : C.iCycles 1 ((3 : ℕ) • z.val) = 0 := by rw [z.property.1, map_zero]
      rw [map_nsmul] at h
      exact congrArg (fun t : C.X 1 ↦ t.1 1 q.out) h⟩
  have : Finite Z := Finite.of_injective eval (by
    intro z w h
    have he (σ : Field.absoluteGaloisGroup K) : ev z.val σ = ev w.val σ := by
      rw [← hcoset z σ, ← hcoset w σ]
      exact congrArg Subtype.val (congrFun h (QuotientGroup.mk σ))
    apply Subtype.ext
    apply cycles_inj C
    apply Subtype.ext
    ext x y
    calc
      _ = ev z.val y - ev z.val x := cochain_diff X z.val x y
      _ = ev w.val y - ev w.val x := by rw [he x, he y]
      _ = _ := (cochain_diff X w.val x y).symm)
  let quotient (z : Z) : {x : E.tateShafarevich // (3 : ℕ) • x = 0} :=
    ⟨⟨π X 1 z.val, z.property.2⟩, Subtype.ext (by
      change (3 : ℕ) • π X 1 z.val = 0
      rw [← map_nsmul, z.property.1, map_zero])⟩
  apply Finite.of_surjective quotient
  intro x
  have hx : (3 : ℕ) • x.val.val = 0 := congrArg Subtype.val x.property
  obtain ⟨z, hz, hzx⟩ := lift_torsion X 3 (orbit_continuous E) (hdiv K E) x.val.val hx
  exact ⟨⟨z, hz, hzx ▸ x.val.property⟩, Subtype.ext (Subtype.ext hzx)⟩

end

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1
