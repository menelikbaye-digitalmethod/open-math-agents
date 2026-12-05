import OMAStatements.S_mo_483948
import Mathlib

-- Problem: MathOverflow 483948 (Derived tensor products and regular sequences)
-- Credit: @scott-cmd11

namespace OMA.P_mo_483948

open CategoryTheory TensorProduct

universe u

/-- If `x : R` is `R`-regular and `M` is a projective `R`-module, then `x` is `M`-regular. -/
private lemma isSMulRegular_of_projective {R : Type u} [CommRing R] {x : R}
    (hx : IsSMulRegular R x) (M : ModuleCat.{u} R) [Projective M] :
    IsSMulRegular M x := by
  -- Every projective module is a retract of a free module `M →₀ R`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination R (id : M → M)) LinearMap.id
    (fun m => ⟨Finsupp.single m 1, by simp⟩)
  intro a b hab
  dsimp only at hab
  have h1 : x • s a = x • s b := by rw [← map_smul, ← map_smul, hab]
  have h2 : s a = s b := by
    ext m
    have hm := congrArg (fun f : M →₀ R => f m) h1
    simp only [Finsupp.coe_smul, Pi.smul_apply] at hm
    exact hx hm
  have h3 := congrArg (Finsupp.linearCombination R (id : M → M)) h2
  have ha : (Finsupp.linearCombination R (id : M → M)) (s a) = a :=
    LinearMap.congr_fun hs a
  have hb : (Finsupp.linearCombination R (id : M → M)) (s b) = b :=
    LinearMap.congr_fun hs b
  rw [ha, hb] at h3
  exact h3

/-- For `I = Ideal.span {x}`, `(I • ⊤ : Submodule R M)` is the set of multiples `x • m`. -/
private lemma mem_span_smul_top_iff {R : Type u} [CommRing R] (x : R)
    {M : Type u} [AddCommGroup M] [Module R M] (m : M) :
    m ∈ (Ideal.span ({x} : Set R) • (⊤ : Submodule R M)) ↔ ∃ y : M, x • y = m := by
  constructor
  · intro hm
    exact Submodule.smul_induction_on hm
      (fun r hr y _ => by
        rw [Ideal.mem_span_singleton] at hr
        obtain ⟨c, rfl⟩ := hr
        exact ⟨c • y, by rw [smul_smul]⟩)
      (fun u v ⟨yu, hyu⟩ ⟨yv, hyv⟩ => ⟨yu + yv, by rw [smul_add, hyu, hyv]⟩)
  · rintro ⟨y, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

/-- Helper: naturality of `quotTensorEquivQuotSMul` on `ModuleCat.extendScalars`. -/
private lemma quotTensor_exact_of_diagram {R : Type u} [CommRing R] (x : R)
    {X Y Z : ModuleCat.{u} R} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : f ≫ g = 0)
    (hchase : ∀ y : Y, (∃ z : Z, x • z = g y) → ∃ u : X, ∃ w : Y, y = f u + x • w) :
    let q := Ideal.Quotient.mk (Ideal.span ({x} : Set R))
    let F := ModuleCat.extendScalars q
    (ShortComplex.mk (F.map f) (F.map g) (by rw [← F.map_comp, hfg, F.map_zero])).Exact := by
  intro q F
  let : Algebra R (R ⧸ Ideal.span ({x} : Set R)) := q.toAlgebra
  rw [ShortComplex.moduleCat_exact_iff]
  intro t ht
  let I : Ideal R := Ideal.span ({x} : Set R)
  let eX := TensorProduct.quotTensorEquivQuotSMul X I
  let eY := TensorProduct.quotTensorEquivQuotSMul Y I
  let eZ := TensorProduct.quotTensorEquivQuotSMul Z I
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (eY t)
  have hnat : ∀ (M N : ModuleCat.{u} R) (φ : M ⟶ N) (v : (R ⧸ I) ⊗[R] M) (m : M),
      TensorProduct.quotTensorEquivQuotSMul M I v = Submodule.Quotient.mk m →
      TensorProduct.quotTensorEquivQuotSMul N I ((F.map φ) v) = Submodule.Quotient.mk (φ m) := by
    intro M N φ v m hv
    have hmap : ∀ w : (R ⧸ I) ⊗[R] M,
        TensorProduct.quotTensorEquivQuotSMul N I ((F.map φ) w) =
          Submodule.mapQ (I • ⊤) (I • ⊤) φ.hom
            (by
              intro a ha
              rw [Submodule.mem_comap, mem_span_smul_top_iff]
              rw [mem_span_smul_top_iff] at ha
              obtain ⟨b, rfl⟩ := ha
              exact ⟨φ b, by rw [map_smul]⟩)
            (TensorProduct.quotTensorEquivQuotSMul M I w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero =>
        let y0 : (R ⧸ I) ⊗[R] N := (F.map φ).hom 0
        have h0 : y0 = 0 := map_zero (F.map φ).hom
        change TensorProduct.quotTensorEquivQuotSMul N I y0 = _
        rw [h0, map_zero, map_zero, map_zero]
      | tmul r a =>
        obtain ⟨r0, rfl⟩ := Ideal.Quotient.mk_surjective r
        change TensorProduct.quotTensorEquivQuotSMul N I (Ideal.Quotient.mk I r0 ⊗ₜ[R] φ a) = _
        simp [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, Submodule.mapQ_apply]
      | add w1 w2 ih1 ih2 =>
        let y1 : (R ⧸ I) ⊗[R] N := (F.map φ).hom w1
        let y2 : (R ⧸ I) ⊗[R] N := (F.map φ).hom w2
        have hadd : ((F.map φ).hom (w1 + w2) : (R ⧸ I) ⊗[R] N) = y1 + y2 :=
          map_add (F.map φ).hom w1 w2
        change TensorProduct.quotTensorEquivQuotSMul N I ((F.map φ).hom (w1 + w2)) = _
        rw [hadd, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ih1 ih2
    rw [hmap v, hv]
    simp [Submodule.mapQ_apply]
  have hgy0 : (Submodule.Quotient.mk (g y) : Z ⧸ (I • (⊤ : Submodule R Z))) = 0 := by
    have h1 := hnat Y Z g t y hy.symm
    have hgt : ((F.map g) t : (R ⧸ I) ⊗[R] Z) = (0 : (R ⧸ I) ⊗[R] Z) := ht
    rw [hgt, map_zero] at h1
    exact h1.symm
  rw [Submodule.Quotient.mk_eq_zero, mem_span_smul_top_iff] at hgy0
  obtain ⟨u, w, hy_eq⟩ := hchase y hgy0
  refine ⟨eX.symm (Submodule.Quotient.mk u), ?_⟩
  apply eY.injective
  rw [hnat X Y f (eX.symm (Submodule.Quotient.mk u)) u (eX.apply_symm_apply _), ← hy]
  rw [Submodule.Quotient.eq, hy_eq, sub_add_cancel_left]
  rw [mem_span_smul_top_iff]
  exact ⟨-w, by simp⟩

end OMA.P_mo_483948

theorem OMA.solution : type_of% @OMA.S_mo_483948.main := by
  open CategoryTheory OMA.P_mo_483948 in
  intro R A _ _ _ x hxR hxA P
  let I : Ideal R := Ideal.span ({x} : Set R)
  let q := Ideal.Quotient.mk I
  let F := ModuleCat.extendScalars q
  let φ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π
  rw [quasiIso_iff]
  intro n
  have hP_exact : ∀ k : ℕ,
      (ShortComplex.mk (P.complex.d (k + 2) (k + 1)) (P.complex.d (k + 1) k)
        (P.complex.d_comp_d (k + 2) (k + 1) k)).Exact := P.exact_succ
  have hP_exact0 : (ShortComplex.mk (P.complex.d 1 0) (P.π.f 0)
      P.complex_d_comp_π_f_zero).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ P.isColimitCokernelCofork
  have hP_epi0 : Epi (P.π.f 0) := inferInstance
  have hP_surj0 : Function.Surjective (P.π.f 0) :=
    (ModuleCat.epi_iff_surjective (P.π.f 0)).mp hP_epi0
  have hxP : ∀ k : ℕ, IsSMulRegular (P.complex.X k) x := fun k =>
    isSMulRegular_of_projective hxR (P.complex.X k)
  cases n with
  | zero =>
    have hex0 : (ShortComplex.mk (F.map (P.complex.d 1 0)) (F.map (P.π.f 0))
        (by rw [← F.map_comp, P.complex_d_comp_π_f_zero, F.map_zero])).Exact := by
      apply quotTensor_exact_of_diagram x (P.complex.d 1 0) (P.π.f 0) P.complex_d_comp_π_f_zero
      intro y ⟨a, ha⟩
      obtain ⟨w, hw⟩ := hP_surj0 a
      have hsub : P.π.f 0 (y - x • w) = 0 := by
        rw [map_sub, map_smul, hw, ha, sub_self]
      have hex_mod := (ShortComplex.moduleCat_exact_iff _).mp hP_exact0
      obtain ⟨u, hu⟩ := hex_mod (y - x • w) hsub
      exact ⟨u, w, by rw [hu]; abel⟩
    have hepi0 : Epi (F.map (P.π.f 0)) := F.map_epi (P.π.f 0)
    rw [ChainComplex.quasiIsoAt₀_iff]
    rw [ShortComplex.quasiIso_iff_of_zeros' _
      (by
        change F.map (P.complex.d 0 0) = 0
        rw [HomologicalComplex.shape _ _ _ (by simp), F.map_zero])
      (by
        change F.map (((ChainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R A)).d 1 0) = 0
        rw [HomologicalComplex.single_obj_d, F.map_zero])
      (by
        change F.map (((ChainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R A)).d 0 0) = 0
        rw [HomologicalComplex.single_obj_d, F.map_zero])]
    exact ⟨hex0, hepi0⟩
  | succ k =>
    have hex_succ : (ShortComplex.mk (F.map (P.complex.d (k + 2) (k + 1)))
        (F.map (P.complex.d (k + 1) k))
        (by rw [← F.map_comp, P.complex.d_comp_d, F.map_zero])).Exact := by
      apply quotTensor_exact_of_diagram x (P.complex.d (k + 2) (k + 1)) (P.complex.d (k + 1) k)
        (P.complex.d_comp_d _ _ _)
      intro y ⟨w, hw⟩
      have hw_im : ∃ u : P.complex.X (k + 1), P.complex.d (k + 1) k u = w := by
        cases k with
        | zero =>
          have h0 : x • P.π.f 0 w = 0 := by
            rw [← map_smul, hw]
            exact congrArg (fun f : P.complex.X 1 ⟶ ModuleCat.of R A => f y)
              P.complex_d_comp_π_f_zero
          have hπw : P.π.f 0 w = 0 := hxA (h0.trans (smul_zero x).symm)
          exact (ShortComplex.moduleCat_exact_iff _).mp hP_exact0 w hπw
        | succ m =>
          have h0 : x • P.complex.d (m + 1) m w = 0 := by
            rw [← map_smul, hw]
            exact congrArg (fun f : P.complex.X (m + 2) ⟶ P.complex.X m => f y)
              (P.complex.d_comp_d (m + 2) (m + 1) m)
          have hdw : P.complex.d (m + 1) m w = 0 := hxP m (h0.trans (smul_zero x).symm)
          exact (ShortComplex.moduleCat_exact_iff _).mp (hP_exact m) w hdw
      obtain ⟨u, hu⟩ := hw_im
      have hsub : P.complex.d (k + 1) k (y - x • u) = 0 := by
        rw [map_sub, map_smul, hu, hw, sub_self]
      obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hP_exact k) (y - x • u) hsub
      exact ⟨v, u, by rw [hv]; abel⟩
    have hL_exact : ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        ((ChainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R A))).ExactAt (k + 1) := by
      rw [HomologicalComplex.exactAt_iff]
      exact ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero (Limits.isZero_zero _))
    rw [quasiIsoAt_iff_exactAt' φ (k + 1) hL_exact]
    rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp)]
    exact hex_succ
