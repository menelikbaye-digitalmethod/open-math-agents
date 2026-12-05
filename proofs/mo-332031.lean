import OMAStatements.S_mo_332031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332031.main := by
  intro 𝕜 _ A _ _ _ _ _ I hI hIc hIcon hQcon
  intro X _ _ _ l r hbim D hD
  obtain ⟨hb1, hb2, hb3⟩ := hbim
  have hb1' : ∀ a b x, l (a * b) x = l a (l b x) := hb1
  have hb2' : ∀ a b x, r (a * b) x = r b (r a x) := hb2
  have hb3' : ∀ a b x, r b (l a x) = l a (r b x) := hb3
  have hD' : ∀ a b, D (a * b) = l a (D b) + r b (D a) := hD
  -- Step 1: restrict to I
  have hbimI : OMA.S_mo_332031.IsBimodule (OMA.S_mo_332031.idealMul I hI) (l.comp I.subtypeL) (r.comp I.subtypeL) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b x; exact hb1' a b x
    · intro a b x; exact hb2' a b x
    · intro a b x; exact hb3' a b x
  have hDI : OMA.S_mo_332031.IsDerivation (OMA.S_mo_332031.idealMul I hI) (l.comp I.subtypeL) (r.comp I.subtypeL)
      (D.comp I.subtypeL) := by
    intro a b; exact hD' a b
  obtain ⟨x₁, hx₁⟩ := hIcon X (l.comp I.subtypeL) (r.comp I.subtypeL) hbimI (D.comp I.subtypeL) hDI
  -- D₁ := D - ad x₁
  let D₁ : A →L[𝕜] X := D - (l.flip x₁ - r.flip x₁)
  have hD₁a : ∀ a, D₁ a = D a - (l a x₁ - r a x₁) := fun a => rfl
  have hD₁I : ∀ i ∈ I, D₁ i = 0 := by
    intro i hi
    have := hx₁ ⟨i, hi⟩
    rw [hD₁a]
    exact sub_eq_zero.mpr this
  have hD₁der : ∀ a b, D₁ (a * b) = l a (D₁ b) + r b (D₁ a) := by
    intro a b
    rw [hD₁a, hD₁a, hD₁a, hD' a b]
    simp only [map_sub]
    rw [hb1' a b x₁, hb2' a b x₁, hb3' a b x₁]
    abel
  -- the submodule Y on which I acts trivially
  let Y : Submodule 𝕜 X :=
    { carrier := {x | ∀ i ∈ I, l i x = 0 ∧ r i x = 0}
      add_mem' := by
        intro x y hx hy i hi
        obtain ⟨h1, h2⟩ := hx i hi
        obtain ⟨h3, h4⟩ := hy i hi
        simp [h1, h2, h3, h4]
      zero_mem' := by intro i hi; simp
      smul_mem' := by
        intro c x hx i hi
        obtain ⟨h1, h2⟩ := hx i hi
        simp [h1, h2] }
  have hmemY : ∀ x, x ∈ Y ↔ ∀ i ∈ I, l i x = 0 ∧ r i x = 0 := fun x => Iff.rfl
  have hYclosed : IsClosed (Y : Set X) := by
    have : (Y : Set X) = ⋂ i ∈ I, ({x | l i x = 0} ∩ {x | r i x = 0}) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe]
      exact hmemY x
    rw [this]
    refine isClosed_biInter fun i _ => ?_
    exact (isClosed_eq (l i).continuous continuous_const).inter
      (isClosed_eq (r i).continuous continuous_const)
  haveI : IsClosed (Y : Set X) := hYclosed
  haveI : CompleteSpace Y := IsClosed.completeSpace_coe
  have hYl : ∀ a, ∀ y ∈ Y, l a y ∈ Y := by
    intro a y hy i hi
    constructor
    · rw [← hb1']; exact ((hmemY y).1 hy (i * a) ((hI a i hi).2)).1
    · rw [hb3', ((hmemY y).1 hy i hi).2, map_zero]
  have hYr : ∀ a, ∀ y ∈ Y, r a y ∈ Y := by
    intro a y hy i hi
    constructor
    · rw [← hb3', ((hmemY y).1 hy i hi).1, map_zero]
    · rw [← hb2']; exact ((hmemY y).1 hy (a * i) ((hI a i hi).1)).2
  have hD₁Y : ∀ a, D₁ a ∈ Y := by
    intro a i hi
    constructor
    · have h := hD₁der i a
      rw [hD₁I i hi, map_zero, add_zero, hD₁I (i * a) ((hI a i hi).2)] at h
      exact h.symm
    · have h := hD₁der a i
      rw [hD₁I i hi, map_zero, zero_add, hD₁I (a * i) ((hI a i hi).1)] at h
      exact h.symm
  -- the actions restricted to Y
  let Lₗ : A →ₗ[𝕜] Y →ₗ[𝕜] Y := LinearMap.mk₂ 𝕜 (fun a y => ⟨l a y, hYl a y y.2⟩)
    (by intro a a' y; ext; simp) (by intro c a y; ext; simp)
    (by intro a y y'; ext; simp) (by intro c a y; ext; simp)
  let Rₗ : A →ₗ[𝕜] Y →ₗ[𝕜] Y := LinearMap.mk₂ 𝕜 (fun a y => ⟨r a y, hYr a y y.2⟩)
    (by intro a a' y; ext; simp) (by intro c a y; ext; simp)
    (by intro a y y'; ext; simp) (by intro c a y; ext; simp)
  let L : A →L[𝕜] Y →L[𝕜] Y := Lₗ.mkContinuous₂ ‖l‖ (fun a y => by
    show ‖(l a y : X)‖ ≤ ‖l‖ * ‖a‖ * ‖(y : X)‖
    exact l.le_opNorm₂ a y)
  let R : A →L[𝕜] Y →L[𝕜] Y := Rₗ.mkContinuous₂ ‖r‖ (fun a y => by
    show ‖(r a y : X)‖ ≤ ‖r‖ * ‖a‖ * ‖(y : X)‖
    exact r.le_opNorm₂ a y)
  have hL : ∀ a y, (L a y : X) = l a y := fun a y => rfl
  have hR : ∀ a y, (R a y : X) = r a y := fun a y => rfl
  have hLker : I ≤ L.ker := by
    intro i hi
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext y
    rw [hL, ContinuousLinearMap.zero_apply, Submodule.coe_zero]
    exact ((hmemY y).1 y.2 i hi).1
  have hRker : I ≤ R.ker := by
    intro i hi
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext y
    rw [hR, ContinuousLinearMap.zero_apply, Submodule.coe_zero]
    exact ((hmemY y).1 y.2 i hi).2
  let D₂ : A →L[𝕜] Y := D₁.codRestrict Y hD₁Y
  have hD₂ : ∀ a, (D₂ a : X) = D₁ a := fun a => rfl
  have hD₂ker : I ≤ D₂.ker := by
    intro i hi
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext
    rw [hD₂, Submodule.coe_zero]
    exact hD₁I i hi
  let l' : (A ⧸ I) →L[𝕜] Y →L[𝕜] Y := I.liftQL L hLker
  let r' : (A ⧸ I) →L[𝕜] Y →L[𝕜] Y := I.liftQL R hRker
  let D' : (A ⧸ I) →L[𝕜] Y := I.liftQL D₂ hD₂ker
  have hl' : ∀ a y, l' (Submodule.Quotient.mk a) y = L a y := fun a y => rfl
  have hr' : ∀ a y, r' (Submodule.Quotient.mk a) y = R a y := fun a y => rfl
  have hD'' : ∀ a, D' (Submodule.Quotient.mk a) = D₂ a := fun a => rfl
  have hq : ∀ a b, OMA.S_mo_332031.quotMul I hI (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (a * b) := fun a b => rfl
  have hbimQ : OMA.S_mo_332031.IsBimodule (OMA.S_mo_332031.quotMul I hI) l' r' := by
    refine ⟨?_, ?_, ?_⟩
    · intro p q y
      induction p using Submodule.Quotient.induction_on with | H a => ?_
      induction q using Submodule.Quotient.induction_on with | H b => ?_
      rw [hq, hl', hl', hl']
      ext
      rw [hL, hL, hL]
      exact hb1' a b y
    · intro p q y
      induction p using Submodule.Quotient.induction_on with | H a => ?_
      induction q using Submodule.Quotient.induction_on with | H b => ?_
      rw [hq, hr', hr', hr']
      ext
      rw [hR, hR, hR]
      exact hb2' a b y
    · intro p q y
      induction p using Submodule.Quotient.induction_on with | H a => ?_
      induction q using Submodule.Quotient.induction_on with | H b => ?_
      rw [hr', hl', hl', hr']
      ext
      rw [hR, hL, hL, hR]
      exact hb3' a b y
  have hDQ : OMA.S_mo_332031.IsDerivation (OMA.S_mo_332031.quotMul I hI) l' r' D' := by
    intro p q
    induction p using Submodule.Quotient.induction_on with | H a => ?_
    induction q using Submodule.Quotient.induction_on with | H b => ?_
    rw [hq, hD'', hD'', hD'', hl', hr']
    ext
    rw [Submodule.coe_add, hL, hR, hD₂, hD₂, hD₂]
    exact hD₁der a b
  obtain ⟨y, hy⟩ := hQcon Y l' r' hbimQ D' hDQ
  refine ⟨x₁ + (y : X), fun a => ?_⟩
  have h1 := hy (Submodule.Quotient.mk a)
  rw [hD'', hl', hr'] at h1
  have h2 := congrArg (fun z : Y => (z : X)) h1
  simp only [Submodule.coe_sub, hD₂, hL, hR] at h2
  have h3 := hD₁a a
  rw [map_add, map_add]
  rw [h2] at h3
  have : D a = (l a ↑y - r a ↑y) + (l a x₁ - r a x₁) := by
    rw [h3]; abel
  rw [this]
  abel
