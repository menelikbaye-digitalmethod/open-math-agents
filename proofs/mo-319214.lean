import OMAStatements.S_mo_319214
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower

namespace OMA.S_mo_319214

open Function IsLocalRing TensorProduct
open scoped TensorProduct nonZeroDivisors

noncomputable section

/-- A map to a vector space extends across a linear map as soon as it kills its kernel. -/
private theorem exists_extension {F U V W : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (q : U →ₗ[F] V) (l : U →ₗ[F] W) (h : q.ker ≤ l.ker) :
    ∃ L : V →ₗ[F] W, ∀ x, L (q x) = l x := by
  let d := (q.ker.liftQ l h).comp q.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := d.exists_extend
  refine ⟨L, fun x => ?_⟩
  have he := LinearMap.congr_fun hL (q.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa [d, LinearMap.quotKerEquivRange_apply_mk] using he

section Local

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
variable (m : Ideal A)

local instance : Module A (adicDual F m) := dualModule F m

private theorem dual_smul_apply (r : A) (f : adicDual F m) (x : AdicCompletion m A) :
    (r • f).1 x = f.1 (r • x) := rfl

private theorem annihilates_iff (f : adicDual F m) (n : ℕ) :
    (∀ r ∈ m ^ n, r • f = 0) ↔
      ∀ x ∈ (m ^ n • ⊤ : Submodule A (AdicCompletion m A)), f.1 x = 0 := by
  constructor
  · intro h x hx
    refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun a b ha hb => by simp [ha, hb])
    have he := congrArg (fun z : adicDual F m => z.1 y) (h r hr)
    exact he
  · intro h r hr
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rw [dual_smul_apply]
    exact h _ (Submodule.smul_mem_smul hr (Submodule.mem_top : x ∈ (⊤ : Submodule A _)))

private theorem dual_torsion (f : adicDual F m) : ∃ n : ℕ, ∀ r ∈ m ^ n, r • f = 0 := by
  obtain ⟨n, hn⟩ := f.property
  exact ⟨n, (annihilates_iff m f n).2 hn⟩

private theorem mem_neighborhood_iff [IsNoetherianRing A] (n : ℕ) (x : AdicCompletion m A) :
    x ∈ (m ^ n • ⊤ : Submodule A (AdicCompletion m A)) ↔ AdicCompletion.evalₐ m n x = 0 := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (M := A) m.fg_of_isNoetherianRing, LinearMap.mem_ker]
  constructor
  · intro h
    rw [← AdicCompletion.factor_eval_eq_evalₐ m x (by simp), h, map_zero]
  · intro h
    rw [← AdicCompletion.factor_evalₐ_eq_eval m x (by simp), h, map_zero]

private theorem eq_of_eq_on_ring [IsNoetherianRing A] (f g : adicDual F m)
    (h : ∀ a : A, f.1 (algebraMap A (AdicCompletion m A) a) =
      g.1 (algebraMap A (AdicCompletion m A) a)) : f = g := by
  obtain ⟨n, hn⟩ := f.property
  obtain ⟨j, hj⟩ := g.property
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m (max n j) x)
  let y := algebraMap A (AdicCompletion m A) a
  have hd : x - y ∈ (m ^ max n j • ⊤ : Submodule A (AdicCompletion m A)) := by
    rw [mem_neighborhood_iff, map_sub, sub_eq_zero]
    simpa [y, AdicCompletion.algebraMap_apply] using ha.symm
  have hf := hn _ (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left n j)) hd)
  have hg := hj _ (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right n j)) hd)
  rw [map_sub, sub_eq_zero] at hf hg
  exact hf.trans ((h a).trans hg.symm)

private theorem dual_injective [IsNoetherianRing A] : Module.Injective A (adicDual F m) := by
  classical
  apply Module.Baer.injective
  intro I g
  obtain ⟨d, gen, hgen⟩ := Module.Finite.exists_fin (R := A) (M := I)
  choose e he using fun i => dual_torsion m (g (gen i))
  let n := Finset.univ.sup e
  have hg (r : A) (hr : r ∈ m ^ n) (x : I) : r • g x = 0 := by
    have hh : r • g = 0 := by
      apply LinearMap.ext_on_range hgen
      intro i
      exact he i r (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ i)) hr)
    exact LinearMap.congr_fun hh x
  let l : I →ₗ[F] F :=
    { toFun := fun x => (g x).1 1
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by
        change (g (c • x)).1 1 = c • (g x).1 1
        rw [← IsScalarTower.algebraMap_smul A c x, map_smul, dual_smul_apply,
          IsScalarTower.algebraMap_smul A, map_smul] }
  obtain ⟨j, hj⟩ := Ideal.exists_pow_inf_eq_pow_smul m (I : Submodule A A)
  let q : I →ₗ[F] A ⧸ m ^ (n + j) :=
    (((Ideal.Quotient.mkₐ A (m ^ (n + j))).toLinearMap).comp I.subtype).restrictScalars F
  have hl (x : I) (hx : x.1 ∈ m ^ (n + j)) : l x = 0 := by
    have hi : x.1 ∈ (m ^ (n + j) • ⊤ ⊓ I : Submodule A A) :=
      ⟨by simpa using hx, x.2⟩
    rw [hj (n + j) (Nat.le_add_left j n), Nat.add_sub_cancel] at hi
    have hle : (m ^ n • (m ^ j • ⊤ ⊓ I) : Submodule A A) ≤ m ^ n • I :=
      smul_mono_right (m ^ n) inf_le_right
    have hz := hle hi
    have hh : x ∈ (m ^ n • ⊤ : Submodule A I) := by
      have heq : (m ^ n • (⊤ : Submodule A I)).map I.subtype = m ^ n • I := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      obtain ⟨y, hy, hyx⟩ := heq ▸ hz
      exact (Subtype.ext hyx : y = x) ▸ hy
    refine Submodule.smul_induction_on hh (fun r hr y _ => ?_) (fun a b ha hb => by simp [ha, hb])
    change (g (r • y)).1 1 = 0
    rw [map_smul, hg r hr y]
    rfl
  obtain ⟨L, hL⟩ := exists_extension q l (by
    intro x hx
    exact hl x ((Ideal.Quotient.eq_zero_iff_mem).mp hx))
  let f : adicDual F m :=
    ⟨L.comp (((AdicCompletion.evalₐ m (n + j)).toLinearMap).restrictScalars F),
      ⟨n + j, fun x hx => by
        change L (AdicCompletion.evalₐ m (n + j) x) = 0
        rw [(mem_neighborhood_iff m _ x).mp hx, map_zero]⟩⟩
  refine ⟨(LinearMap.id : A →ₗ[A] A).smulRight f, fun x hx => ?_⟩
  apply eq_of_eq_on_ring m
  intro a
  change (x • f).1 (algebraMap A _ a) = (g ⟨x, hx⟩).1 (algebraMap A _ a)
  rw [dual_smul_apply, Algebra.smul_def, ← map_mul]
  change L (AdicCompletion.evalₐ m (n + j) (algebraMap A _ (x * a))) = _
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
  have he := hL (a • (⟨x, hx⟩ : I))
  rw [mul_comm x a]
  change L (q (a • (⟨x, hx⟩ : I))) = _
  rw [he]
  change (g (a • (⟨x, hx⟩ : I))).1 1 = _
  rw [map_smul, dual_smul_apply, Algebra.smul_def, mul_one]

private theorem exists_socle_multiple (f : adicDual F m) (hf : f ≠ 0)
    (n : ℕ) (hn : ∀ r ∈ m ^ n, r • f = 0) :
    ∃ a : A, a • f ≠ 0 ∧ ∀ b ∈ m, b • (a • f) = 0 := by
  classical
  induction n generalizing f with
  | zero =>
    exact (hf (by simpa using hn 1 (by simp))).elim
  | succ n ih =>
    by_cases hh : ∀ b ∈ m, b • f = 0
    · exact ⟨1, by simpa using hf, by simpa using hh⟩
    · push Not at hh
      obtain ⟨b, hb, hbf⟩ := hh
      have hk (r : A) (hr : r ∈ m ^ n) : r • (b • f) = 0 := by
        rw [← mul_smul]
        exact hn _ (pow_succ m n ▸ Ideal.mul_mem_mul hr hb)
      obtain ⟨a, ha, hma⟩ := ih (b • f) hbf hk
      exact ⟨a * b, by simpa only [mul_smul] using ha, by simpa only [mul_smul] using hma⟩

end Local

universe w in
/-- Restriction of scalars along a flat algebra preserves injectivity. -/
private theorem injective_of_flat {R A : Type*} {E : Type w} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] [Small.{w} A] [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E]
    (h : Module.Injective A E) : Module.Injective R E := by
  apply Module.Baer.injective
  intro I g
  let f : A ⊗[R] I →ₗ[A] E :=
    AlgebraTensorModule.lift ((LinearMap.id : A →ₗ[A] A).smulRight g)
  let i : A ⊗[R] I →ₗ[A] A ⊗[R] R := AlgebraTensorModule.lTensor A A I.subtype
  have hi : Function.Injective i := by
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := A) I.subtype Subtype.val_injective
  have : Module.Injective A E := h
  obtain ⟨L, hL⟩ := Module.Injective.extension_property A E _ _ i hi f
  let j : R →ₗ[R] A ⊗[R] R := TensorProduct.mk R A R 1
  refine ⟨(L.restrictScalars R).comp j, fun x hx => ?_⟩
  have he := LinearMap.congr_fun hL ((1 : A) ⊗ₜ[R] (⟨x, hx⟩ : I))
  simpa [f, i, j] using he

section Residue

variable {F R A : Type*} [Field F] [CommRing R] [CommRing A] [IsLocalRing A]
variable [Algebra F A] [Algebra R A] [IsNoetherianRing A]
private theorem residue_hull [Module.Finite F (ResidueField A)]
    (S : Submonoid R) [IsLocalization S A] :
    letI := dualModule (R := R) F (maximalIdeal A)
    IsHull R (ResidueField A) (adicDual F (maximalIdeal A)) := by
  classical
  let m := maximalIdeal A
  let E := ↥(adicDual F m)
  let : Module A E := dualModule (R := A) F m
  let : Module R E := dualModule (R := R) F m
  have : IsScalarTower R A E := IsScalarTower.restrictScalars R A E
  have : Module.Flat R A := IsLocalization.flat A S
  refine ⟨injective_of_flat (dual_injective (F := F) m), ?_⟩
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero F (one_ne_zero : (1 : ResidueField A) ≠ 0)
  let t : ResidueField A →ₗ[F] Module.Dual F (ResidueField A) :=
    (LinearMap.llcomp F _ _ _ l).comp (LinearMap.mul F (ResidueField A))
  have ht (z x : ResidueField A) : t z x = l (z * x) := rfl
  have hti : Function.Injective t := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    by_contra hne
    apply hl
    rw [← mul_inv_cancel₀ hne, ← ht]
    rw [hz]
    rfl
  have hts : Function.Surjective t :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := F) (V := ResidueField A)).symm).mp hti
  let π : AdicCompletion m A →ₐ[A] ResidueField A := AdicCompletion.evalOneₐ m
  let q : AdicCompletion m A →ₗ[F] ResidueField A := π.toLinearMap.restrictScalars F
  have hπ (x : AdicCompletion m A) :
      π x = 0 ↔ x ∈ (m ^ 1 • ⊤ : Submodule A (AdicCompletion m A)) := by
    rw [mem_neighborhood_iff]
    change AdicCompletion.evalOneₐ m x = 0 ↔ _
    rw [← AdicCompletion.factorₐ_evalₐ_one]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m 1 x)
    rw [← ha, Ideal.Quotient.factor_mk]
    simp only [Ideal.Quotient.eq_zero_iff_mem, pow_one]
  let j : ResidueField A →ₗ[R] E :=
    { toFun := fun z =>
        ⟨(t z).comp q, ⟨1, fun x hx => by
          change t z (π x) = 0
          rw [(hπ x).mpr hx, map_zero]⟩⟩
      map_add' := fun x y => by
        apply Subtype.ext
        exact LinearMap.ext (fun z => by
          change t (x + y) (q z) = t x (q z) + t y (q z)
          rw [map_add]
          rfl)
      map_smul' := fun r z => by
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change l ((r • z) * π x) = l (z * π (algebraMap R A r • x))
        rw [← IsScalarTower.algebraMap_smul A r z,
          show π (algebraMap R A r • x) = algebraMap R A r • π x from
            π.toLinearMap.map_smul _ _]
        simp only [Algebra.smul_def]
        congr 1
        ac_rfl }
  have hj : Function.Injective j := by
    intro x y h
    apply hti
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := AdicCompletion.evalOneₐ_surjective m z
    exact congrArg (fun v : E => v.1 w) h
  have hrange (f : E) (hf : ∀ b ∈ m, b • f = 0) : f ∈ LinearMap.range j := by
    have hv : ∀ x ∈ (m ^ 1 • ⊤ : Submodule A (AdicCompletion m A)), f.1 x = 0 :=
      (annihilates_iff m f 1).mp (by simpa using hf)
    obtain ⟨L, hL⟩ := exists_extension q f.1 (fun x hx =>
      hv x ((hπ x).mp hx))
    obtain ⟨z, hz⟩ := hts L
    exact ⟨z, Subtype.ext (LinearMap.ext fun x => by
      change t z (q x) = f.1 x
      rw [hz, hL])⟩
  refine ⟨j, hj, fun f hf => ?_⟩
  obtain ⟨n, hn⟩ := dual_torsion m f
  obtain ⟨a, ha, hm⟩ := exists_socle_multiple m f hf n hn
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj S a
  have hscalar : (r • f : E) = (s : R) • (a • f) := by
    change algebraMap R A r • f = algebraMap R A (s : R) • (a • f)
    rw [← mul_smul, mul_comm, hrs]
  refine ⟨r, ?_, ?_⟩
  · rw [hscalar]
    exact (IsLocalization.map_units A s).smul_eq_zero.not.mpr ha
  · rw [hscalar]
    exact (LinearMap.range j).smul_mem (s : R) (hrange _ hm)

end Residue

section FiniteType

universe u v

variable {k : Type u} {R : Type v} [Field k] [CommRing R] [Algebra k R]
variable [Algebra.FiniteType k R] (p : Ideal R) [p.IsPrime]

/-- A normalization of the residue domain lifts to a rational function field in the local ring. -/
private theorem exists_base_field :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : Algebra F (Localization.AtPrime p)),
      IsScalarTower k F (Localization.AtPrime p) ∧ Module.Finite F p.ResidueField := by
  classical
  let B := R ⧸ p
  let A := Localization.AtPrime p
  let C := p.ResidueField
  obtain ⟨d, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k B
  let P := MvPolynomial (Fin d) k
  let K := FractionRing P
  choose x hx using fun i : Fin d =>
    IsLocalRing.residue_surjective (R := A) (algebraMap B C (g (MvPolynomial.X i)))
  let f : P →ₐ[k] A := MvPolynomial.aeval x
  have hcomp : (IsScalarTower.toAlgHom k A C).comp f =
      (IsScalarTower.toAlgHom k B C).comp g := by
    apply MvPolynomial.algHom_ext
    intro i
    change algebraMap A C (f (MvPolynomial.X i)) = algebraMap B C (g (MvPolynomial.X i))
    rw [show f (MvPolynomial.X i) = x i from MvPolynomial.aeval_X _ _]
    exact hx i
  have hres (y : P) : residue A (f y) = algebraMap B C (g y) :=
    AlgHom.congr_fun hcomp y
  have hu (y : P⁰) : IsUnit (f y) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [hres]
    intro h
    have hz : g y = 0 :=
      (map_eq_zero_iff (algebraMap B C) p.injective_algebraMap_quotient_residueField).mp h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp y.2) ((map_eq_zero_iff g hg).mp hz)
  let a : K →ₐ[k] A := IsLocalization.liftAlgHom hu
  have ha (y : P) : a (algebraMap P K y) = f y := IsLocalization.lift_eq hu y
  let : Algebra K A := a.toRingHom.toAlgebra
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun z => (a.commutes z).symm
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let : Algebra P B := g.toRingHom.toAlgebra
  let : Module.Finite P B := hfin
  let : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).mpr hg
  let : Algebra K (FractionRing B) := FractionRing.liftAlgebra P (FractionRing B)
  let : Module.Finite K (FractionRing B) := inferInstance
  let e : FractionRing B ≃ₐ[B] C := FractionRing.algEquiv B C
  have he : e.toRingHom.comp (algebraMap K (FractionRing B)) = algebraMap K C := by
    apply IsFractionRing.ringHom_ext (A := P)
    intro y
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply P K (FractionRing B),
      IsScalarTower.algebraMap_apply P B (FractionRing B)]
    change e (algebraMap B (FractionRing B) (g y)) = residue A (a (algebraMap P K y))
    rw [e.commutes, ha, hres]
  let e' : FractionRing B →ₐ[K] C :=
    { __ := e.toRingHom
      commutes' := RingHom.congr_fun he }
  exact Module.Finite.of_surjective e'.toLinearMap e.surjective

end FiniteType

end
end OMA.S_mo_319214

open OMA.S_mo_319214 in
theorem OMA.solution : type_of% @OMA.S_mo_319214.main := by
  intro k R _ _ _ _ p _
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  constructor
  · intro hp
    have : p.IsMaximal := hp
    let I := IsLocalRing.maximalIdeal (Localization.AtPrime p)
    let := dualModule (R := R) k I
    let e := IsScalarTower.toAlgHom R (R ⧸ p) p.ResidueField
    have he : Function.Bijective e := p.bijective_algebraMap_quotient_residueField
    have : Algebra.FiniteType k p.ResidueField :=
      Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k R p.ResidueField)
        p.algebraMap_residueField_surjective
    have : Module.Finite k p.ResidueField := finite_of_finite_type_of_isJacobsonRing k _
    obtain ⟨hinj, i, hii, hi⟩ := residue_hull (F := k) (A := Localization.AtPrime p) p.primeCompl
    refine ⟨hinj, i.comp e.toLinearMap, hii.comp he.1, fun x hx => ?_⟩
    obtain ⟨r, hr, y, hy⟩ := hi x hx
    obtain ⟨z, hz⟩ := he.2 y
    exact ⟨r, hr, z, by simpa [hz] using hy⟩
  · intro _
    obtain ⟨F, hF, hkF, hFA, ht, hfin⟩ := exists_base_field (k := k) p
    let := hF
    let := hkF
    let := hFA
    let := hfin
    exact ⟨F, hF, hkF, hFA, ht, hfin,
      residue_hull (F := F) (A := Localization.AtPrime p) p.primeCompl⟩
