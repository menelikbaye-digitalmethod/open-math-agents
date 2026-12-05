import FormalConjectures.Wikipedia.LocalUniformization
import Mathlib

/-!
Local uniformization in transcendence degrees zero and one and at centres of
height at most one on an affine model, leaving the other surface and threefold
cases as separate hypotheses. Normalization of an affine domain is finite even
in a finite extension of its fraction field, over an arbitrary base field.
In positive characteristic, Noether normalization reduces this to a polynomial
ring. Adjoining finitely many roots of constants and of the independent variables
makes the field generators separable, so finiteness descends from the separable
trace theorem. Normality gives regularity in codimension one.

The normalization chart and use of the Dedekind-domain API are based on the
curve construction in @survexman's reduction #112804. That reduction uses
finiteness of normalization in positive characteristic as a hypothesis; here
it is proved. The universe descent and regular base-change proofs come from
@treybeathard-jpg's merged R1 and @survexman's R2 (#112804). The higher-dimensional
statements follow from Theorem 1.1 of Cossart and Piltant, Resolution of
Singularities of Arithmetical Threefolds II (arXiv:1412.0868).
-/

namespace OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R3

open IsLocalRing Polynomial

universe u v

/-- Local uniformization for surface valuations with no affine centre of height at most one. -/
def H1 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (𝒪 : ValuationSubring F)
    (_hk : ∀ x : k, algebraMap k F x ∈ 𝒪), Algebra.trdeg k F = 2 →
    (∀ (A : Subalgebra k F) [Algebra.FiniteType k A] [IsFractionRing A F]
      (hA : ∀ a : A, (a : F) ∈ 𝒪), 1 < (𝒪.centerOn A hA).height) →
    𝒪.HasLocalUniformization k

/-- Local uniformization for threefold valuations with no affine centre of height at most one. -/
def H2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (𝒪 : ValuationSubring F)
    (_hk : ∀ x : k, algebraMap k F x ∈ 𝒪), Algebra.trdeg k F = 3 →
    (∀ (A : Subalgebra k F) [Algebra.FiniteType k A] [IsFractionRing A F]
      (hA : ∀ a : A, (a : F) ∈ 𝒪), 1 < (𝒪.centerOn A hA).height) →
    𝒪.HasLocalUniformization k

section FiniteNormalization

open Module
open scoped IntermediateField.algebraAdjoinAdjoin

namespace Normalization

open nonZeroDivisors

lemma mem_nonzero_map {P R : Type*} [CommRing P] [IsDomain P] [CommRing R] [IsDomain R]
    [Algebra P R] (hinj : Function.Injective (algebraMap P R)) :
    Algebra.algebraMapSubmonoid R P⁰ ≤ R⁰ := by
  rintro _ ⟨a, ha, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp ha) (hinj (h.trans (map_zero _).symm)))

lemma finite_fraction_extension (P R K L : Type*)
    [CommRing P] [IsDomain P] [CommRing R] [IsDomain R] [Algebra P R]
    [Field K] [Field L] [Algebra P K] [IsFractionRing P K] [Algebra R L] [IsFractionRing R L]
    [Algebra P L] [IsScalarTower P R L] [Algebra K L] [IsScalarTower P K L]
    [Module.Finite P R] (hinj : Function.Injective (algebraMap P R)) : Module.Finite K L := by
  let M := Algebra.algebraMapSubmonoid R P⁰
  have hM : M ≤ R⁰ := mem_nonzero_map hinj
  let S := Localization M
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  have : Module.Finite (FractionRing P) S := inferInstanceAs (Module.Finite (FractionRing P)
      (Localization (Algebra.algebraMapSubmonoid R P⁰)))
  have hF : IsField S := isField_of_isIntegral_of_isField' (Field.toIsField (FractionRing P))
  let : Field S := hF.toField
  have : IsFractionRing R S := IsLocalization.of_le M R⁰ hM (fun r hr =>
    isUnit_iff_ne_zero.mpr (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp hr)
      ((IsLocalization.injective S hM) (h.trans (map_zero _).symm))))
  have : IsLocalization M L := IsLocalization.isLocalization_of_algEquiv M
    (IsLocalization.algEquiv R⁰ S L)
  exact Module.Finite.of_isLocalization P R P⁰

lemma finite_normalization_tower (P R L : Type*) [CommRing P] [CommRing R] [Field L]
    [Algebra P R] [Algebra R L] [Algebra P L] [IsScalarTower P R L] [Algebra.IsIntegral P R]
    [Module.Finite P (integralClosure P L)] : Module.Finite R (integralClosure R L) := by
  let D := integralClosure R L
  let : Algebra P D := ((algebraMap R D).comp (algebraMap P R)).toAlgebra
  have : IsScalarTower P R D := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower P D L := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap P L a = algebraMap R L (algebraMap P R a)
    exact IsScalarTower.algebraMap_apply P R L a)
  have hInt : Algebra.IsIntegral P D := Algebra.IsIntegral.trans R
  let C := integralClosure P L
  let f : C →ₗ[P] D :=
    { toFun := fun x => ⟨x.val, x.2.tower_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => Subtype.ext (by
        change algebraMap C L (a • x) = algebraMap D L (a • (⟨x.val, x.2.tower_top⟩ : D))
        change (Algebra.linearMap C L).restrictScalars P (a • x) =
          (Algebra.linearMap D L).restrictScalars P (a • (⟨x.val, x.2.tower_top⟩ : D))
        rw [map_smul, map_smul]
        rfl) }
  have : Module.Finite P D := Module.Finite.of_surjective f (fun x => by
    refine ⟨⟨x.val, (Algebra.IsIntegral.isIntegral (R := P) x).map
      (IsScalarTower.toAlgHom P D L)⟩, rfl⟩)
  exact Module.Finite.of_restrictScalars_finite P R D

open scoped IntermediateField.algebraAdjoinAdjoin

lemma eval₂_tower_generators {σ k L : Type*} [Field k] [Field L]
    [Algebra k L] [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L]
    (f : MvPolynomial σ k) :
    MvPolynomial.eval₂ (algebraMap k L) (fun i => algebraMap (MvPolynomial σ k) L (MvPolynomial.X i)) f =
      algebraMap (MvPolynomial σ k) L f := by
  let P := MvPolynomial σ k
  have h := (MvPolynomial.eval₂_comp_left (algebraMap P L)
    (algebraMap k P) MvPolynomial.X f).symm
  change MvPolynomial.eval₂ ((algebraMap P L).comp (algebraMap k P))
    (fun i => algebraMap P L (MvPolynomial.X i)) f =
      algebraMap P L (MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X f) at h
  rwa [← IsScalarTower.algebraMap_eq, MvPolynomial.eval₂_eta] at h

lemma eval₂_image_generators {σ k L E : Type*} [Field k] [Field L] [Field E]
    [Algebra k L] [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L]
    (a : L →+* E) (f : MvPolynomial σ k) :
    MvPolynomial.eval₂ (a.comp (algebraMap k L))
      (fun i => a (algebraMap (MvPolynomial σ k) L (MvPolynomial.X i))) f =
        a (algebraMap (MvPolynomial σ k) L f) := by
  rw [← eval₂_tower_generators (L := L) f, MvPolynomial.eval₂_comp_left]
  rfl

lemma aeval_image_generators_injective {σ k L E : Type*} [Field k] [Field L] [Field E]
    [Algebra k L] [Algebra k E] [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L]
    (a : L →+* E) (B : IntermediateField k E)
    (hB : B.toSubfield ≤ (a.comp (algebraMap k L)).fieldRange)
    (hinj : Function.Injective (algebraMap (MvPolynomial σ k) L)) :
    Function.Injective (MvPolynomial.aeval (R := B)
      (fun i => a (algebraMap (MvPolynomial σ k) L (MvPolynomial.X i)))) := by
  let e := (a.comp (algebraMap k L)).rangeRestrictFieldEquiv
  let j : B →+* k := e.symm.toRingHom.comp (Subfield.inclusion hB)
  have hj : (a.comp (algebraMap k L)).comp j = algebraMap B E := by
    ext b
    exact congrArg Subtype.val (e.apply_symm_apply (Subfield.inclusion hB b))
  have heq (f : MvPolynomial σ B) :
      a (algebraMap (MvPolynomial σ k) L (MvPolynomial.map j f)) =
        (MvPolynomial.aeval (R := B)
          (fun i => a (algebraMap (MvPolynomial σ k) L (MvPolynomial.X i)))) f := by
    rw [← eval₂_image_generators, MvPolynomial.eval₂_map, hj]
    rfl
  intro f g h
  apply MvPolynomial.map_injective j j.injective
  apply hinj
  apply a.injective
  simpa only [heq] using h

set_option maxHeartbeats 600000 in
lemma finite_mv_coeffs {σ k K L E : Type*} [Field k] [Field K] [Field L] [Field E]
    [Algebra k L] [Algebra k E] [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]
    [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L]
    [Algebra K L] [IsScalarTower (MvPolynomial σ k) K L]
    (a : L →+* E) {J : Type*} [Finite J] (f : J → K)
    (ha : ∀ c : k, IsIntegral k (a (algebraMap k L c))) :
    ∃ s : Finset E, (∀ x ∈ s, IsIntegral k x) ∧
      (∀ x ∈ s, x ∈ (a.comp (algebraMap k L)).fieldRange) ∧
      ∀ j, a (algebraMap K L (f j)) ∈ IntermediateField.adjoin
        (IntermediateField.adjoin k (s : Set E))
        (Set.range fun i => a (algebraMap (MvPolynomial σ k) L (MvPolynomial.X i))) := by
  classical
  let P := MvPolynomial σ k
  let := Fintype.ofFinite J
  choose U V hrep using fun (j : J) => IsFractionRing.div_surjective P (f j)
  let u (i : σ) := a (algebraMap P L (MvPolynomial.X i))
  let g := a.comp (algebraMap k L)
  let S (W : J → P) := Finset.univ.biUnion fun j =>
    (W j).support.image fun m => g ((W j).coeff m)
  let s := S U ∪ S V
  let B := IntermediateField.adjoin k (s : Set E)
  let Q := IntermediateField.adjoin B (Set.range u)
  have hs (x : E) (hx : x ∈ s) : ∃ c : k, g c = x := by
    have hs' (W : J → P) (hx : x ∈ S W) : ∃ c : k, g c = x := by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hj
      exact ⟨_, hm⟩
    exact (Finset.mem_union.mp hx).elim (hs' U) (hs' V)
  have hpol (W : J → P) (hW : S W ⊆ s) (j : J) : a (algebraMap P L (W j)) ∈ Q := by
    rw [← eval₂_image_generators]
    change MvPolynomial.eval₂ g u (W j) ∈ Q
    rw [MvPolynomial.eval₂_eq]
    refine Q.sum_mem fun m hm => Q.mul_mem ?_ ?_
    · have hB : g ((W j).coeff m) ∈ B := IntermediateField.subset_adjoin k _ <|
        hW <| Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩
      exact Q.algebraMap_mem (⟨_, hB⟩ : B)
    · exact Q.prod_mem fun i _ => pow_mem
        (IntermediateField.subset_adjoin B (Set.range u) (Set.mem_range_self i)) (m i)
  refine ⟨s, fun x hx => ?_, hs, fun j => ?_⟩
  · obtain ⟨c, rfl⟩ := hs x hx
    exact ha c
  · change a (algebraMap K L (f j)) ∈ Q
    rw [← (hrep j).2, map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply P K L,
      ← IsScalarTower.algebraMap_apply P K L]
    exact Q.div_mem (hpol U Finset.subset_union_left j) (hpol V Finset.subset_union_right j)

open Polynomial Module

lemma finite_integralClosure_of_separable_overring
    (A B K L M : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    [Field K] [Field L] [Field M]
    [Algebra A L] [Algebra A B] [Algebra B K] [IsFractionRing B K]
    [Algebra B M] [Algebra K M] [IsScalarTower B K M]
    [Algebra A M] [Algebra L M] [IsScalarTower A L M] [IsScalarTower A B M]
    [Module.Finite A B] [Module.Finite K M] [Algebra.IsSeparable K M] :
    Module.Finite A (integralClosure A L) := by
  let C := integralClosure B M
  have : Module.Finite B C := IsIntegralClosure.finite B K M C
  let : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A C M := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A M a = algebraMap B M (algebraMap A B a)
    exact IsScalarTower.algebraMap_apply A B M a
  have : Module.Finite A C := Module.Finite.trans B C
  let g := (IsScalarTower.toAlgHom A L M).comp (integralClosure A L).val
  let f : integralClosure A L →ₗ[A] C :=
    { toFun := fun x => ⟨g x, (x.2.map (IsScalarTower.toAlgHom A L M)).tower_top⟩
      map_add' := fun x y => Subtype.ext (g.map_add x y)
      map_smul' := fun a x => Subtype.ext <| by
        change g (a • x) = (algebraMap C M) (a • (⟨g x, _⟩ : C))
        rw [show g (a • x) = a • g x from g.toLinearMap.map_smul a x]
        simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A C M]
        rfl }
  exact Module.Finite.of_injective f fun x y h =>
    Subtype.ext <| (algebraMap L M).injective <| congrArg Subtype.val h

lemma exists_uniform_pow_isSeparable (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] (p : ℕ) [ExpChar K p] : ∃ n : ℕ, ∀ x : L, IsSeparable K (x ^ p ^ n) := by
  let S := separableClosure K L
  have : ExpChar S p := expChar_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨n, hn⟩ := (IsPurelyInseparable.hasExponent_iff' S L p).mp inferInstance
  exact ⟨n, fun x => by obtain ⟨y, hy⟩ := hn x; exact hy ▸ y.2⟩

lemma isSeparable_of_mapped_coeffs
    {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L]
    (Q : Type*) [Field Q] [Algebra Q E] (a : L →+* E) (x : L)
    (hx : IsSeparable K x)
    (hc : ∀ n ∈ (minpoly K x).support,
      a (algebraMap K L ((minpoly K x).coeff n)) ∈ Set.range (algebraMap Q E)) :
    IsSeparable Q (a x) := by
  let f := a.comp (algebraMap K L)
  let P := (minpoly K x).map f
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts (f := algebraMap Q E) P).mp <|
    (P.lifts_iff_coeff_lifts).mpr <| by
      intro n
      rw [show P.coeff n = f ((minpoly K x).coeff n) from coeff_map f n]
      by_cases hn : n ∈ (minpoly K x).support
      · exact hc n hn
      · use 0
        simp [notMem_support_iff.mp hn]
  have hsep : P.Separable := Polynomial.Separable.map hx
  have hsep' : q.Separable := (Polynomial.separable_map (algebraMap Q E)).mp (hq ▸ hsep)
  apply Polynomial.Separable.of_dvd hsep'
  apply minpoly.dvd
  change eval₂ (algebraMap Q E) (a x) q = 0
  rw [← eval_map, hq]
  change eval (a x) ((minpoly K x).map (a.comp (algebraMap K L))) = 0
  rw [← map_map, eval_map, eval₂_at_apply, eval_map]
  change a (aeval x (minpoly K x)) = 0
  rw [minpoly.aeval, map_zero]

set_option maxHeartbeats 700000 in
lemma finite_adjoin_overring_many {σ : Type*} [Finite σ]
    (k A E : Type*) [Field k] [CommRing A] [IsNoetherianRing A] [Field E]
    [Algebra k A] [Algebra k E] [Algebra A E] [IsScalarTower k A E]
    (s : Finset E) (u : σ → E) (hs : ∀ x ∈ s, IsIntegral k x) (hu : ∀ i, IsIntegral A (u i))
    [Algebra A (Algebra.adjoin (IntermediateField.adjoin k (s : Set E)) (Set.range u))]
    [IsScalarTower A (Algebra.adjoin (IntermediateField.adjoin k (s : Set E)) (Set.range u)) E] :
    Module.Finite A (Algebra.adjoin (IntermediateField.adjoin k (s : Set E)) (Set.range u)) := by
  let B := IntermediateField.adjoin k (s : Set E)
  let R := Algebra.adjoin B (Set.range u)
  let D := Algebra.adjoin A ((s : Set E) ∪ Set.range u)
  have : Module.Finite A D := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral (s.finite_toSet.union (Set.finite_range u))
    rintro x (hx | ⟨i, rfl⟩)
    · exact (hs x hx).tower_top
    · exact hu i
  have hB : B.toSubalgebra ≤ D.restrictScalars k := by
    change (IntermediateField.adjoin k (s : Set E)).toSubalgebra ≤ D.restrictScalars k
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun x hx => (hs x hx).isAlgebraic)]
    exact Algebra.adjoin_le (fun x hx => Algebra.subset_adjoin (Or.inl hx))
  let D' : Subalgebra B E :=
    { D.toSubring with algebraMap_mem' := fun b => hB b.2 }
  have hR : R ≤ D' := Algebra.adjoin_le (fun x hx => Algebra.subset_adjoin (Or.inr hx))
  let f : R →ₗ[A] D :=
    { toFun := fun x => ⟨(x : E), hR x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => Subtype.ext <| by
        change (Algebra.linearMap R E).restrictScalars A (a • x) =
          (Algebra.linearMap D E).restrictScalars A (a • (⟨(x : E), _⟩ : D))
        rw [map_smul, map_smul]
        rfl }
  exact Module.Finite.of_injective f fun x y h => Subtype.ext (congrArg (fun d : D => (d : E)) h)

set_option maxHeartbeats 2500000 in
lemma finite_normalization_polynomial_pos {σ : Type*} [Finite σ]
    (k K L : Type*) [Field k] [Field K] [Field L] [Algebra k L]
    [Algebra (MvPolynomial σ k) L] [IsScalarTower k (MvPolynomial σ k) L]
    [Algebra (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]
    [Algebra K L] [IsScalarTower (MvPolynomial σ k) K L] [Module.Finite K L]
    (hPL : Function.Injective (algebraMap (MvPolynomial σ k) L))
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    Module.Finite (MvPolynomial σ k) (integralClosure (MvPolynomial σ k) L) := by
  classical
  let P := MvPolynomial σ k
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective P K) p
  obtain ⟨n, hn⟩ := exists_uniform_pow_isSeparable K L p
  let d := p ^ n
  let E := AlgebraicClosure L
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  have : PerfectRing E p := PerfectField.toPerfectRing p
  let a : L →+* E := (iterateFrobeniusEquiv E p n).symm.toRingHom.comp (algebraMap L E)
  have hpow (x : L) : a x ^ d = algebraMap L E x := by
    rw [← iterateFrobeniusEquiv_def]
    exact (iterateFrobeniusEquiv E p n).apply_symm_apply (algebraMap L E x)
  have hd : 0 < d := pow_pos (Fact.out : p.Prime).pos _
  have ha (c : k) : IsIntegral k (a (algebraMap k L c)) := by
    apply IsIntegral.of_pow hd
    rw [hpow, ← IsScalarTower.algebraMap_apply k L E]
    exact isIntegral_algebraMap
  let ι := Module.Free.ChooseBasisIndex K L
  let b : Basis ι K L := Module.Free.chooseBasis K L
  let pol (i : ι) := minpoly K (b i ^ d)
  let J := (i : ι) × ↥(pol i).support
  obtain ⟨s, hs, hsC, hcoeff⟩ := finite_mv_coeffs (σ := σ) a (fun j : J => (pol j.1).coeff j.2) ha
  let t (i : σ) := algebraMap P L (MvPolynomial.X i)
  let u (i : σ) := a (t i)
  let B := IntermediateField.adjoin k (s : Set E)
  let Q := IntermediateField.adjoin B (Set.range u)
  let R := Algebra.adjoin B (Set.range u)
  let C : IntermediateField k E :=
    { (a.comp (algebraMap k L)).fieldRange with
      algebraMap_mem' := fun c => by
        refine ⟨c ^ d, ?_⟩
        change a (algebraMap k L (c ^ d)) = algebraMap k E c
        rw [map_pow (algebraMap k L), map_pow a, hpow, IsScalarTower.algebraMap_apply k L E] }
  have hBC : B ≤ C := IntermediateField.adjoin_le_iff.mpr hsC
  have huind : AlgebraicIndependent B u := aeval_image_generators_injective a B hBC hPL
  have hsep (i : ι) : IsSeparable Q (algebraMap L E (b i)) := by
    have H := isSeparable_of_mapped_coeffs Q a (b i ^ d) (hn (b i))
      (fun j hj => ⟨⟨_, hcoeff ⟨i, j, hj⟩⟩, rfl⟩)
    rwa [map_pow a, hpow] at H
  let aPE : Algebra P E := ((algebraMap L E).comp (algebraMap P L)).toAlgebra
  let : SMul P E := aPE.toSMul
  let : SMul L E := (inferInstance : Algebra L E).toSMul
  let : SMul k E := (inferInstance : Algebra k E).toSMul
  have : IsScalarTower P L E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k P E := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k E c = algebraMap L E (algebraMap P L (algebraMap k P c))
    rw [← IsScalarTower.algebraMap_apply k P L, ← IsScalarTower.algebraMap_apply k L E]
  have hPE (f : P) : algebraMap P E f ∈ R := by
    have heq := MvPolynomial.eval₂_comp_left (algebraMap L E) (algebraMap k L) t f
    rw [eval₂_tower_generators] at heq
    simp only [← IsScalarTower.algebraMap_eq k L E, Function.comp_def] at heq
    have huPow : (fun i => algebraMap L E (t i)) = (fun i => u i ^ d) :=
      funext (fun i => (hpow (t i)).symm)
    rw [huPow] at heq
    rw [IsScalarTower.algebraMap_apply P L E, heq, MvPolynomial.eval₂_eq]
    refine R.sum_mem fun m _ => R.mul_mem ?_ ?_
    · rw [IsScalarTower.algebraMap_apply k B E]
      exact R.algebraMap_mem _
    · exact R.prod_mem fun i _ => R.pow_mem (R.pow_mem
        (Algebra.subset_adjoin (Set.mem_range_self (f := u) i)) d) (m i)
  let : Algebra P R := ((algebraMap P E).codRestrict R.toSubring hPE).toAlgebra
  have : IsScalarTower P R E := IsScalarTower.of_algebraMap_eq' rfl
  have hu (i : σ) : IsIntegral P (u i) := by
    refine ⟨X ^ d - Polynomial.C (MvPolynomial.X i), monic_X_pow_sub_C _ (ne_of_gt hd), ?_⟩
    change aeval (u i) (X ^ d - Polynomial.C (MvPolynomial.X i)) = 0
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mpr (hpow (t i))
  have : Module.Finite P R := finite_adjoin_overring_many k P E s u hs hu
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv huind.aevalEquiv.toRingEquiv
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv _ huind.aevalEquiv.toRingEquiv
  have hK (x : K) : algebraMap L E (algebraMap K L x) ∈ Q := by
    obtain ⟨f, g, -, heq⟩ := IsFractionRing.div_surjective P x
    rw [← heq, map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply P K L,
      ← IsScalarTower.algebraMap_apply P K L]
    exact Q.div_mem (IntermediateField.algebra_adjoin_le_adjoin B (Set.range u) (hPE f))
      (IntermediateField.algebra_adjoin_le_adjoin B (Set.range u) (hPE g))
  let g (i : ι) := algebraMap L E (b i)
  let M := IntermediateField.adjoin Q (Set.range g)
  have : Finite (Set.range g) := (Set.finite_range g).to_subtype
  have : Module.Finite Q M := IntermediateField.finiteDimensional_adjoin
    (fun _ ⟨i, hi⟩ => hi ▸ (hsep i).isIntegral)
  have : Algebra.IsSeparable Q M := (IntermediateField.isSeparable_adjoin_iff_isSeparable _ _).mpr
    (fun _ ⟨i, hi⟩ => hi ▸ hsep i)
  have hM (x : L) : algebraMap L E x ∈ M := by
    let := Fintype.ofFinite ι
    rw [← b.sum_repr x, map_sum]
    refine M.sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact M.mul_mem (M.algebraMap_mem (⟨_, hK (b.repr x i)⟩ : Q))
      (IntermediateField.subset_adjoin Q _ (Set.mem_range_self (f := g) i))
  let aLM : Algebra L M := ((algebraMap L E).codRestrict M.toSubring hM).toAlgebra
  let aPM : Algebra P M := ((algebraMap L M).comp (algebraMap P L)).toAlgebra
  let : SMul L M := aLM.toSMul
  let : SMul P M := aPM.toSMul
  let : SMul P L := (inferInstance : Algebra P L).toSMul
  have : IsScalarTower P L M := IsScalarTower.of_algebraMap_eq' rfl
  let aRM : Algebra R M := ((algebraMap Q M).comp (algebraMap R Q)).toAlgebra
  let : SMul R M := aRM.toSMul
  have : IsScalarTower R Q M := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower P R M := IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
  exact finite_integralClosure_of_separable_overring P R Q L M

set_option maxHeartbeats 950000 in
lemma finite_normalization_extension (k R K L : Type*) [Field k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [Module.Finite K L] :
    Module.Finite R (integralClosure R L) := by
  obtain ⟨n, f, hfinj, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  let P := MvPolynomial (Fin n) k
  let : Algebra P R := f.toRingHom.toAlgebra
  have : Module.Finite P R := RingHom.finite_algebraMap.mp hfin
  let g : P →+* K := (algebraMap R K).comp f.toRingHom
  have hginj : Function.Injective g := (IsFractionRing.injective R K).comp hfinj
  let : Algebra P K := g.toAlgebra
  have : IsScalarTower P R K := IsScalarTower.of_algebraMap_eq' rfl
  let K₀ := FractionRing P
  let : Algebra K₀ K := (IsFractionRing.lift hginj : K₀ →+* K).toAlgebra
  have : IsScalarTower P K₀ K := IsScalarTower.of_algebraMap_eq (fun a =>
    (IsFractionRing.lift_algebraMap hginj a).symm)
  have : Module.Finite K₀ K := finite_fraction_extension P R K₀ K hfinj
  let : Algebra P L := ((algebraMap K L).comp g).toAlgebra
  let : Algebra K₀ L := ((algebraMap K L).comp (algebraMap K₀ K)).toAlgebra
  let : Algebra k L := ((algebraMap R L).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower K₀ K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower P R L := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap K L (algebraMap R K (f a)) = algebraMap R L (f a)
    exact (IsScalarTower.algebraMap_apply R K L _).symm)
  have : IsScalarTower k P L := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply P R L]
    change algebraMap R L (algebraMap k R c) = algebraMap R L (f (algebraMap k P c))
    rw [f.commutes])
  have : IsScalarTower P K₀ L := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap K L (g a) = algebraMap K L (algebraMap K₀ K (algebraMap P K₀ a))
    exact congrArg (algebraMap K L) (IsFractionRing.lift_algebraMap hginj a).symm)
  have : Module.Finite K₀ L := Module.Finite.trans K L
  have hPL : Function.Injective (algebraMap P L) := (algebraMap K L).injective.comp hginj
  have : Module.Finite P (integralClosure P L) := by
    have : CharP k (ringChar k) := ringChar.charP k
    rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
    · have : Fact (ringChar k).Prime := ⟨hp⟩
      exact finite_normalization_polynomial_pos (σ := Fin n) k K₀ L hPL (ringChar k)
    · have : CharP k 0 := h0 ▸ ringChar.charP k
      have : CharZero k := CharP.charP_to_charZero k
      exact IsIntegralClosure.finite P K₀ L _
  exact finite_normalization_tower P R L

lemma finite_normalization_affine (k R L : Type*) [Field k]
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Field L] [Algebra R L] [IsFractionRing R L] : Module.Finite R (integralClosure R L) :=
  finite_normalization_extension k R L L

open IsLocalRing

lemma height_le_under {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (Q : Ideal B) [Q.IsPrime] : Q.height ≤ (Q.under A).height := by
  let q : PrimeSpectrum B := ⟨Q, ‹Q.IsPrime›⟩
  let f := PrimeSpectrum.comap (algebraMap A B)
  change q.asIdeal.height ≤ (f q).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight, ← WithBot.coe_le_coe,
    Order.height_eq_krullDim_Iic, Order.height_eq_krullDim_Iic]
  refine Order.krullDim_le_of_strictMono (fun (P : Set.Iic q) ↦ (⟨f P.1, ?_⟩ : Set.Iic (f q))) ?_
  · exact Ideal.comap_mono P.2
  · intro P P' h
    have h' : P.1.asIdeal < P'.1.asIdeal := h
    let : P.1.asIdeal.IsPrime := P.1.2
    exact Ideal.IsIntegral.comap_lt_comap h'

lemma regular_at_prime_of_normal {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (P : Ideal A) [P.IsPrime] (h : P.height ≤ 1) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let B := Localization.AtPrime P
  have hh : ringKrullDim B ≤ 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P B]
    exact WithBot.coe_le_coe.mpr h
  have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr hh
  have : Ring.DimensionLEOne B := ⟨fun hne hp ↦ hp.isMaximal_of_ne_bot hne⟩
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_isLocalization B P.primeCompl
    P.primeCompl_le_nonZeroDivisors
  have : IsDedekindDomain B := { (inferInstance : IsNoetherian B B),
    (inferInstance : IsIntegrallyClosed B), (inferInstance : Ring.DimensionLEOne B) with }
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing B

lemma uniformize_normal {k F : Type*} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (A : Subalgebra k F) [Algebra.FiniteType k A]
    [IsFractionRing A F] [IsIntegrallyClosed A] (hA : ∀ a : A, (a : F) ∈ 𝒪)
    (hP : (𝒪.centerOn A hA).height ≤ 1) : 𝒪.HasLocalUniformization k := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact ⟨A, hA, inferInstance, inferInstance, regular_at_prime_of_normal _ hP⟩

lemma uniformize_codim_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (A : Subalgebra k F) [Algebra.FiniteType k A]
    [IsFractionRing A F] (hA : ∀ a : A, (a : F) ∈ 𝒪)
    (hP : (𝒪.centerOn A hA).height ≤ 1) : 𝒪.HasLocalUniformization k := by
  have : Module.Finite A (integralClosure A F) := finite_normalization_affine k A F
  let : Algebra A 𝒪 := (A.val.toRingHom.codRestrict 𝒪 hA).toAlgebra
  have : IsScalarTower A 𝒪 F := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure A F
  let B := C.restrictScalars k
  let : Algebra A B := (inferInstance : Algebra A C)
  let : Algebra k C := (inferInstance : Algebra k B)
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' rfl
  have hFT : Algebra.FiniteType k C := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k A) (inferInstance : Algebra.FiniteType A C)
  have : Algebra.FiniteType k B := hFT
  have hFrac : IsFractionRing C F := IsIntegralClosure.isFractionRing_of_finite_extension A F F C
  have : IsFractionRing B F := hFrac
  have : IsIntegrallyClosed C := (isIntegrallyClosed_iff F).mpr fun h ↦
    ⟨IsIntegralClosure.mk' C _ (isIntegral_trans (R := A) _ h),
      IsIntegralClosure.algebraMap_mk' _ _ _⟩
  have : IsIntegrallyClosed B := ‹IsIntegrallyClosed C›
  have hBO (x : B) : (x : F) ∈ 𝒪 := by
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed 𝒪)
      (x.2.tower_top : IsIntegral 𝒪 (x : F))
    exact hy ▸ y.2
  have hInt : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A F
  have : Algebra.IsIntegral A B := hInt
  have hcenter : (𝒪.centerOn B hBO).under A = 𝒪.centerOn A hA := rfl
  exact uniformize_normal 𝒪 B hBO ((height_le_under (A := A) _).trans (hcenter ▸ hP))

end Normalization

lemma isPrincipalIdealRing_adjoin_singleton
    (B E : Type*) [Field B] [Field E] [Algebra B E] (u : E) :
    IsPrincipalIdealRing (Algebra.adjoin B ({u} : Set E)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact IsPrincipalIdealRing.of_surjective (aeval u).rangeRestrict.toRingHom
    (AlgHom.rangeRestrict_surjective _)

private lemma uniformize_algebraic
    (k F : Type*) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    [Algebra.IsAlgebraic k F] (𝒪 : ValuationSubring F)
    (hk : ∀ c : k, algebraMap k F c ∈ 𝒪) : 𝒪.HasLocalUniformization k := by
  let : Algebra k 𝒪 := ((algebraMap k F).codRestrict 𝒪.toSubring hk).toAlgebra
  have : IsScalarTower k 𝒪 F := IsScalarTower.of_algebraMap_eq' rfl
  have htop : 𝒪 = ⊤ := by
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    have hxk := (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed 𝒪)
      (hxk.tower_top : IsIntegral 𝒪 x)
    exact hy ▸ y.2
  subst htop
  have : Module.Finite k F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let A : Subalgebra k F := ⊤
  have : Algebra.FiniteType k A := Algebra.FiniteType.equiv
    (inferInstance : Algebra.FiniteType k F) (Subalgebra.topEquiv (R := k)).symm
  have : IsFractionRing A F := IsFractionRing.of_field _ _ fun x =>
    ⟨⟨x, by simp [A]⟩, 1, by simp⟩
  exact LocalUniformization.hasLocalUniformization_top A

set_option maxHeartbeats 1200000 in
private lemma uniformize_curve
    (k F : Type*) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (𝒪 : ValuationSubring F) (hk : ∀ c : k, algebraMap k F c ∈ 𝒪)
    (htr : Algebra.trdeg k F = 1) : 𝒪.HasLocalUniformization k := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k F
  have hc : s.card = 1 := by
    have hmk := hs.cardinalMk_eq_trdeg
    rw [htr, Cardinal.mk_fintype, Fintype.card_coe] at hmk
    exact_mod_cast hmk
  obtain ⟨t₀, rfl⟩ := Finset.card_eq_one.mp hc
  let t : F := if t₀ ∈ 𝒪 then t₀ else t₀⁻¹
  have ht : t ∈ 𝒪 := by
    dsimp only [t]
    split_ifs with h
    · exact h
    · exact (𝒪.mem_or_inv_mem t₀).resolve_left h
  have hK : IntermediateField.adjoin k ({t} : Set F) = IntermediateField.adjoin k ({t₀} : Set F) := by
    dsimp only [t]
    split_ifs
    · rfl
    · apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact (IntermediateField.adjoin k ({t₀} : Set F)).inv_mem
          (IntermediateField.mem_adjoin_simple_self k t₀)
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        change t₀ ∈ IntermediateField.adjoin k ({t₀⁻¹} : Set F)
        simpa only [inv_inv] using (IntermediateField.adjoin k ({t₀⁻¹} : Set F)).inv_mem
          (IntermediateField.mem_adjoin_simple_self k t₀⁻¹)
  let A := Algebra.adjoin k ({t} : Set F)
  let K := IntermediateField.adjoin k ({t} : Set F)
  have : Algebra.IsAlgebraic K F := by
    have hh := hs.isAlgebraic_field
    have hr : Set.range ((↑) : ({t₀} : Finset F) → F) = ({t₀} : Set F) := by ext x; simp
    rwa [hr, ← hK] at hh
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp k K F
  have : Module.Finite K F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : IsPrincipalIdealRing A := isPrincipalIdealRing_adjoin_singleton k F t
  have hAO : ∀ x : A, (x : F) ∈ 𝒪 := by
    intro x
    refine Algebra.adjoin_induction (p := fun y _ => y ∈ 𝒪) ?_ hk ?_ ?_ x.2
    · intro y hy
      exact Set.mem_singleton_iff.mp hy ▸ ht
    · intro x y _ _ hx hy
      exact add_mem hx hy
    · intro x y _ _ hx hy
      exact mul_mem hx hy
  let : Algebra A 𝒪 := (A.val.toRingHom.codRestrict 𝒪 hAO).toAlgebra
  have : IsScalarTower A 𝒪 F := IsScalarTower.of_algebraMap_eq' rfl
  let C := integralClosure A F
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have : Module.Finite A C := Normalization.finite_normalization_extension k A K F
  have : IsFractionRing C F := IsIntegralClosure.isFractionRing_of_finite_extension A K F C
  have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A F
  have : IsDedekindDomain C :=
    { isNoetherianRing_iff.mpr (isNoetherian_of_tower A
        (isNoetherian_of_isNoetherianRing_of_finite A C)),
      Ring.DimensionLEOne.of_isIntegral A C,
      (isIntegrallyClosed_iff F).mpr fun h =>
        ⟨IsIntegralClosure.mk' C _ (isIntegral_trans (R := A) _ h),
          IsIntegralClosure.algebraMap_mk' _ _ _⟩ with }
  let B := C.restrictScalars k
  have hBO : ∀ x : B, (x : F) ∈ 𝒪 := by
    intro x
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed 𝒪)
      (x.2.tower_top : IsIntegral 𝒪 (x : F))
    exact hy ▸ y.2
  have : IsDedekindDomain B := ‹IsDedekindDomain C›
  have : IsFractionRing B F := ‹IsFractionRing C F›
  have : Algebra.FiniteType A C := inferInstance
  let : Algebra k C := (inferInstance : Algebra k B)
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' rfl
  have hFT : Algebra.FiniteType k C := Algebra.FiniteType.trans
    (‹Algebra.FiniteType k A›) (‹Algebra.FiniteType A C›)
  have : Algebra.FiniteType k B := hFT
  exact ValuationSubring.hasLocalUniformization_of_isRegularRing 𝒪 B hBO

end FiniteNormalization

private lemma local_uniformization_of_trdeg_le_three_type0
    (h1 : H1) (h2 : H2)
    (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪)
    (hF : Algebra.trdeg k F ≤ 3) : 𝒪.HasLocalUniformization k := by
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k F)
  have hle : d ≤ 3 := by
    rw [hd] at hF
    exact_mod_cast hF
  by_cases h : ∃ (A : Subalgebra k F) (hA : ∀ a : A, (a : F) ∈ 𝒪),
      Algebra.FiniteType k A ∧ IsFractionRing A F ∧ (𝒪.centerOn A hA).height ≤ 1
  · obtain ⟨A, hA, hfin, hfield, hheight⟩ := h
    exact Normalization.uniformize_codim_one 𝒪 A hA hheight
  have hdeep (A : Subalgebra k F) [Algebra.FiniteType k A] [IsFractionRing A F]
      (hA : ∀ a : A, (a : F) ∈ 𝒪) : 1 < (𝒪.centerOn A hA).height :=
    lt_of_not_ge (fun hheight => h ⟨A, hA, inferInstance, inferInstance, hheight⟩)
  interval_cases d
  · have : Algebra.IsAlgebraic k F := trdeg_eq_zero_iff.mp (by simpa using hd)
    exact uniformize_algebraic k F 𝒪 hk
  · exact uniformize_curve k F 𝒪 hk (by simpa using hd)
  · exact h1 k F 𝒪 hk (by exact_mod_cast hd) (fun A _ _ hA => hdeep A hA)
  · exact h2 k F 𝒪 hk (by exact_mod_cast hd) (fun A _ _ hA => hdeep A hA)

section

open scoped TensorProduct Pointwise

/- Section 1: Affine models, fraction fields, and transport of HasLocalUniformization -/

private lemma isFractionRing_of_adjoin_eq_top
    {k : Type*} {F : Type*} [Field k] [Field F] [Algebra k F]
    (A : Subalgebra k F)
    (hgen : IntermediateField.adjoin k (A : Set F) = ⊤) :
    IsFractionRing A F := by
  let S : IntermediateField k F :=
    { carrier := { x : F | ∃ (a b : A), b ≠ 0 ∧ (b : F) * x = (a : F) }
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast
        calc ((b₁ : F) * (b₂ : F)) * (x * y)
            = ((b₁ : F) * x) * ((b₂ : F) * y) := by ring
          _ = (a₁ : F) * (a₂ : F) := by rw [h₁, h₂]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast
        calc ((b₁ : F) * (b₂ : F)) * (x + y)
            = ((b₁ : F) * x) * (b₂ : F) + ((b₂ : F) * y) * (b₁ : F) := by ring
          _ = (a₁ : F) * (b₂ : F) + (a₂ : F) * (b₁ : F) := by rw [h₁, h₂]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro x ⟨a, b, hb, h⟩
        by_cases hx : x = 0
        · subst hx
          exact ⟨0, 1, one_ne_zero, by simp⟩
        · have ha : a ≠ 0 := by
            intro ha0
            have hb0 : (b : F) ≠ 0 := fun h0 => hb (Subtype.ext h0)
            have hmul : (b : F) * x = 0 := by simpa [ha0] using h
            exact (mul_ne_zero hb0 hx) hmul
          refine ⟨b, a, ha, ?_⟩
          calc (a : F) * x⁻¹ = ((b : F) * x) * x⁻¹ := by rw [h]
            _ = (b : F) := by rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
      algebraMap_mem' := fun c => ⟨algebraMap k A c, 1, one_ne_zero, by simp⟩ }
  have hAS : (A : Set F) ⊆ (S : Set F) := fun x hx => ⟨⟨x, hx⟩, 1, one_ne_zero, by simp⟩
  have htop : S = ⊤ := top_le_iff.mp (hgen ▸ IntermediateField.adjoin_le_iff.mpr hAS)
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hy : (y : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    have hyF : ((y : A) : F) ≠ 0 := fun h0 => hy (Subtype.ext h0)
    exact isUnit_iff_ne_zero.mpr hyF
  · intro x
    have hx : x ∈ S := by rw [htop]; trivial
    obtain ⟨a, b, hb, h⟩ := hx
    refine ⟨(a, ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩), ?_⟩
    change x * (b : F) = (a : F)
    rw [mul_comm]
    exact h
  · intro x y hxy
    refine ⟨1, ?_⟩
    have h1 : (x : F) = (y : F) := hxy
    simp [Subtype.ext h1]

private lemma exists_affine_model_in_valuationSubring
    (k : Type*) (F : Type*) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪) :
    ∃ (A : Subalgebra k F),
      (∀ a : A, (a : F) ∈ 𝒪) ∧ Algebra.FiniteType k A ∧ IsFractionRing A F := by
  classical
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k F
  let t : Finset F := s.image fun x => if x ∈ 𝒪 then x else x⁻¹
  have ht_in : ∀ x ∈ (t : Set F), x ∈ 𝒪 := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨y, _, rfl⟩ := hx
    split_ifs with hy
    · exact hy
    · exact (𝒪.mem_or_inv_mem y).resolve_left hy
  let A : Subalgebra k F := Algebra.adjoin k (t : Set F)
  have hA_in : ∀ a : A, (a : F) ∈ 𝒪 := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx; exact ht_in x hx
    · intro c; exact hk c
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro x y _ _ hx hy; exact mul_mem hx hy
  have hfin : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite t.finite_toSet
  have htop : IntermediateField.adjoin k (A : Set F) = ⊤ := by
    rw [eq_top_iff, ← hs, IntermediateField.adjoin_le_iff]
    intro x hx
    by_cases hxo : x ∈ 𝒪
    · have hxt : x ∈ (t : Set F) := by
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨x, hx, by simp [hxo]⟩
      exact IntermediateField.subset_adjoin k (A : Set F) (Algebra.subset_adjoin hxt)
    · have hxinv_t : x⁻¹ ∈ (t : Set F) := by
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨x, hx, by simp [hxo]⟩
      have hxinv_mem : x⁻¹ ∈ IntermediateField.adjoin k (A : Set F) :=
        IntermediateField.subset_adjoin k (A : Set F) (Algebra.subset_adjoin hxinv_t)
      simpa using (IntermediateField.adjoin k (A : Set F)).inv_mem hxinv_mem
  exact ⟨A, hA_in, hfin, isFractionRing_of_adjoin_eq_top A htop⟩

private lemma mem_centerOn_iff_zero_or_inv_notMem
    {k : Type*} {F : Type*} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (A : Subalgebra k F) (hA : ∀ a : A, (a : F) ∈ 𝒪) (a : A) :
    a ∈ 𝒪.centerOn A hA ↔ (a : F) = 0 ∨ (a : F)⁻¹ ∉ 𝒪 := by
  change (⟨(a : F), hA a⟩ : 𝒪) ∈ maximalIdeal 𝒪 ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hnu
    by_cases ha0 : (a : F) = 0
    · exact Or.inl ha0
    · right
      intro hinv
      apply hnu
      refine isUnit_iff_exists_inv.mpr ⟨⟨(a : F)⁻¹, hinv⟩, Subtype.ext ?_⟩
      exact mul_inv_cancel₀ ha0
  · rintro (ha0 | hinv) hu
    · obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
      have h1 : (a : F) * (u : F) = 1 := congrArg Subtype.val hu'
      rw [ha0, zero_mul] at h1
      exact zero_ne_one h1
    · obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
      have h1 : (a : F) * (u : F) = 1 := congrArg Subtype.val hu'
      have hu_eq : (u : F) = (a : F)⁻¹ := eq_inv_of_mul_eq_one_right h1
      exact hinv (hu_eq ▸ u.2)

private lemma hasLocalUniformization_of_ringEquiv
    {k₁ k₂ F₁ F₂ : Type*} [Field k₁] [Field k₂] [Field F₁] [Field F₂]
    [Algebra k₁ F₁] [Algebra k₂ F₂]
    (ek : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcompat : ∀ c : k₁, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (ek c))
    (𝒪₁ : ValuationSubring F₁) (𝒪₂ : ValuationSubring F₂)
    (h𝒪 : ∀ x : F₁, x ∈ 𝒪₁ ↔ eF x ∈ 𝒪₂)
    (hLU : 𝒪₁.HasLocalUniformization k₁) :
    𝒪₂.HasLocalUniformization k₂ := by
  classical
  obtain ⟨A₁, hA₁, hfin₁, hfrac₁, hreg₁⟩ := hLU
  let A₂ : Subalgebra k₂ F₂ :=
    { carrier := eF '' (A₁ : Set F₁)
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, A₁.mul_mem hx hy, map_mul eF x y⟩
      one_mem' := ⟨1, A₁.one_mem, map_one eF⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, A₁.add_mem hx hy, map_add eF x y⟩
      zero_mem' := ⟨0, A₁.zero_mem, map_zero eF⟩
      algebraMap_mem' := fun c => by
        refine ⟨algebraMap k₁ F₁ (ek.symm c), A₁.algebraMap_mem _, ?_⟩
        rw [hcompat, ek.apply_symm_apply] }
  have hA₂ : ∀ a : A₂, (a : F₂) ∈ 𝒪₂ := by
    rintro ⟨_, x, hx, rfl⟩
    exact (h𝒪 x).mp (hA₁ ⟨x, hx⟩)
  let eA : A₁ ≃+* A₂ :=
    { toFun := fun x => ⟨eF x.1, x.1, x.2, rfl⟩
      invFun := fun y => ⟨eF.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        rw [← hxy, eF.symm_apply_apply]
        exact hx⟩
      left_inv := fun x => Subtype.ext (eF.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eF.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul eF x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add eF x.1 y.1) }
  have hfin₂ : Algebra.FiniteType k₂ A₂ := by
    obtain ⟨s, hs⟩ := hfin₁.out
    refine ⟨⟨s.image eA, eq_top_iff.mpr fun y _ => ?_⟩⟩
    have hx : eA.symm y ∈ Algebra.adjoin k₁ (s : Set A₁) := by rw [hs]; trivial
    have hmap : ∀ x ∈ Algebra.adjoin k₁ (s : Set A₁),
        eA x ∈ Algebra.adjoin k₂ ((s.image eA : Finset A₂) : Set A₂) := by
      intro x hx'
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx'
      · intro z hz
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem eA hz))
      · intro c
        have hc : eA (algebraMap k₁ A₁ c) = algebraMap k₂ A₂ (ek c) := Subtype.ext (hcompat c)
        rw [hc]
        exact Subalgebra.algebraMap_mem _ _
      · intro u v _ _ hu hv; rw [map_add]; exact add_mem hu hv
      · intro u v _ _ hu hv; rw [map_mul]; exact mul_mem hu hv
    simpa [eA.apply_symm_apply] using hmap (eA.symm y) hx
  have hfrac₂ : IsFractionRing A₂ F₂ := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      have hy : (y : A₂) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
      exact isUnit_iff_ne_zero.mpr fun h0 => hy (Subtype.ext h0)
    · intro x
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A₁) (eF.symm x)
      have hb0 : (b : A₁) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
      have heb0 : eA b ≠ 0 := fun h => hb0 (eA.injective (by rw [h, map_zero]))
      refine ⟨(eA a, ⟨eA b, mem_nonZeroDivisors_iff_ne_zero.mpr heb0⟩), ?_⟩
      change x * eF (b : A₁).1 = eF a.1
      have h1 := congrArg eF hab
      simp only [map_mul, eF.apply_symm_apply] at h1
      exact h1
    · intro x y hxy
      exact ⟨1, by simp [Subtype.ext (show (x : F₂) = (y : F₂) from hxy)]⟩
  have hcomap : (𝒪₂.centerOn A₂ hA₂).comap eA.toRingHom = 𝒪₁.centerOn A₁ hA₁ := by
    ext a
    rw [Ideal.mem_comap, mem_centerOn_iff_zero_or_inv_notMem, mem_centerOn_iff_zero_or_inv_notMem]
    change (eF a.1 = 0 ∨ (eF a.1)⁻¹ ∉ 𝒪₂) ↔ (a.1 = 0 ∨ a.1⁻¹ ∉ 𝒪₁)
    rw [map_eq_zero_iff eF eF.injective, ← map_inv₀ eF, ← h𝒪 a.1⁻¹]
  have hpc : (𝒪₁.centerOn A₁ hA₁).primeCompl.map eA.toRingHom.toMonoidHom =
      (𝒪₂.centerOn A₂ hA₂).primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ hmem
      exact hx (by rw [← hcomap]; exact hmem)
    · intro hy
      refine ⟨eA.symm y, fun hx => hy ?_, eA.apply_symm_apply y⟩
      have h1 : eA.symm y ∈ (𝒪₂.centerOn A₂ hA₂).comap eA.toRingHom := by
        rw [hcomap]; exact hx
      rw [Ideal.mem_comap] at h1
      change eA (eA.symm y) ∈ 𝒪₂.centerOn A₂ hA₂ at h1
      rwa [eA.apply_symm_apply] at h1
  let eLoc : Localization.AtPrime (𝒪₁.centerOn A₁ hA₁) ≃+*
      Localization.AtPrime (𝒪₂.centerOn A₂ hA₂) :=
    IsLocalization.ringEquivOfRingEquiv _ _ eA hpc
  have hreg₂ : IsRegularLocalRing (Localization.AtPrime (𝒪₂.centerOn A₂ hA₂)) :=
    IsRegularLocalRing.of_ringEquiv eLoc
  exact ⟨A₂, hA₂, hfin₂, hfrac₂, hreg₂⟩

/- Section 3: Base-change preservation of IsRegularLocalRing and Mac Lane's Theorem -/

private lemma mvPoly_aeval_algHom_apply
    {R S T ι : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (g : ι → S) (P : MvPolynomial ι R) :
    f (MvPolynomial.aeval g P) = MvPolynomial.aeval (f ∘ g) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp]
    rfl

private lemma ringKrullDim_le_of_flat_local
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)] [Module.Flat R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
  refine iSup_le fun c => ?_
  have hmax : (maximalIdeal S).comap (algebraMap R S) = maximalIdeal R :=
    IsLocalRing.maximalIdeal_comap (algebraMap R S)
  have hlast_le : c.last.asIdeal ≤ maximalIdeal R :=
    IsLocalRing.le_maximalIdeal c.last.isPrime.ne_top
  by_cases heq : c.last.asIdeal = maximalIdeal R
  · have hlo : (maximalIdeal S).LiesOver c.last.asIdeal := ⟨by rw [heq, ← hmax]⟩
    obtain ⟨L, hL_len, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown c (maximalIdeal S)
    exact le_iSup_of_le L (by simp [hL_len])
  · have hlt : c.last < (⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩ : PrimeSpectrum R) :=
      lt_of_le_of_ne hlast_le fun h => heq (congrArg PrimeSpectrum.asIdeal h)
    let c1 : LTSeries (PrimeSpectrum R) :=
      c.snoc ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩ hlt
    have hlo : (maximalIdeal S).LiesOver c1.last.asIdeal := ⟨by
      show c1.last.asIdeal = (maximalIdeal S).comap (algebraMap R S)
      have hlast : c1.last.asIdeal = maximalIdeal R := by simp [c1]
      exact hlast.trans hmax.symm⟩
    obtain ⟨L, hL_len, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown c1 (maximalIdeal S)
    refine le_iSup_of_le L ?_
    have hlen : c.length ≤ L.length := by
      rw [hL_len]
      simp [c1]
    exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hlen)

private lemma isRegularLocalRing_of_flat_local_map_maximalIdeal
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing S] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)] [Module.Flat R S] [IsRegularLocalRing R]
    (hmax : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) :
    IsRegularLocalRing S := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    (isRegularLocalRing_iff R).mp inferInstance
  have hdim : ringKrullDim R ≤ ringKrullDim S := ringKrullDim_le_of_flat_local
  refine le_trans ?_ (hreg.symm ▸ hdim)
  have fg' := (maximalIdeal R).fg_of_isNoetherianRing
  have fg := Submodule.FG.finite_generators fg'
  have hspan : Ideal.span (algebraMap R S '' (maximalIdeal R).generators) = maximalIdeal S := by
    rw [← Ideal.map_span, Ideal.span, (maximalIdeal R).span_generators, hmax]
  have hle_nat : (maximalIdeal S).spanFinrank ≤ (maximalIdeal R).spanFinrank := by
    rw [← hspan, ← Submodule.FG.generators_ncard fg']
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (fg.image _)).trans
      (Set.ncard_image_le fg)
  exact_mod_cast hle_nat

private lemma isRegularLocalRing_adjoinRoot_monic_separable
    {K R : Type*} [Field K] [CommRing R] [Algebra K R] [IsRegularLocalRing R]
    (f : K[X]) (hf_monic : f.Monic) (hf_sep : IsCoprime f (Polynomial.derivative f))
    (Q : Ideal (AdjoinRoot (f.map (algebraMap K R)))) [Q.IsPrime]
    (hQ : Q.comap (algebraMap R (AdjoinRoot (f.map (algebraMap K R)))) = maximalIdeal R) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  classical
  let fR : R[X] := f.map (algebraMap K R)
  have hfR_monic : fR.Monic := hf_monic.map (algebraMap K R)
  let S := AdjoinRoot fR
  have : Module.Free R S := hfR_monic.free_adjoinRoot
  have : Module.Flat R S := inferInstance
  have : IsNoetherianRing S :=
    isNoetherianRing_of_surjective R[X] S (AdjoinRoot.mk fR) Ideal.Quotient.mk_surjective
  have : Module.Flat R (Localization.AtPrime Q) :=
    Module.Flat.trans R S (Localization.AtPrime Q)
  have : IsLocalHom (algebraMap R (Localization.AtPrime Q)) := by
    refine ⟨fun r hr => ?_⟩
    by_contra hnu
    have hrm : r ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal r).mpr hnu
    have hrQ : algebraMap R S r ∈ Q := by
      rw [← hQ] at hrm
      exact hrm
    have hrLoc : algebraMap R (Localization.AtPrime Q) r ∈
        maximalIdeal (Localization.AtPrime Q) := by
      rw [IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q),
        ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hrQ
    exact (IsLocalRing.mem_maximalIdeal _).mp hrLoc hr
  apply isRegularLocalRing_of_flat_local_map_maximalIdeal (R := R) (S := Localization.AtPrime Q)
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, IsLocalRing.maximalIdeal_comap]
  · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro q hq
    let κ := IsLocalRing.ResidueField R
    let π : R[X] →+* κ[X] := Polynomial.mapRingHom (IsLocalRing.residue R)
    have hπ_surj : Function.Surjective π := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
    let mk : R[X] →+* S := AdjoinRoot.mk fR
    have hmk_surj : Function.Surjective mk := Ideal.Quotient.mk_surjective
    let Q₀ : Ideal R[X] := Q.comap mk
    have : Q₀.IsPrime := Ideal.IsPrime.comap mk
    have hQ₀_C : Q₀.comap Polynomial.C = maximalIdeal R := by
      ext r
      rw [Ideal.mem_comap, Ideal.mem_comap, ← hQ, Ideal.mem_comap]
      rfl
    have hker_le_mapC : RingHom.ker π ≤ (maximalIdeal R).map Polynomial.C := by
      intro p hp
      rw [RingHom.mem_ker] at hp
      rw [Polynomial.as_sum_range_C_mul_X_pow p]
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
      have hci : IsLocalRing.residue R (p.coeff i) = 0 := by
        have h1 := congrArg (fun g : κ[X] => g.coeff i) hp
        simpa only [π, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] using h1
      exact (IsLocalRing.residue_eq_zero_iff _).mp hci
    have hker_le_Q₀ : RingHom.ker π ≤ Q₀ :=
      hker_le_mapC.trans (Ideal.map_le_iff_le_comap.mpr hQ₀_C.ge)
    let Qbar : Ideal κ[X] := Q₀.map π
    have hQbar_comap : Qbar.comap π = Q₀ := by
      apply le_antisymm
      · intro p hp
        rw [Ideal.mem_comap] at hp
        have hmem_img : π p ∈ π '' (Q₀ : Set R[X]) := by
          have heq : (Qbar : Set κ[X]) = π '' (Q₀ : Set R[X]) := by
            ext y
            constructor
            · intro hy
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
              · rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
              · exact ⟨0, Q₀.zero_mem, map_zero π⟩
              · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
                exact ⟨a + b, Q₀.add_mem ha hb, map_add π a b⟩
              · rintro c _ _ ⟨a, ha, rfl⟩
                obtain ⟨c₀, rfl⟩ := hπ_surj c
                exact ⟨c₀ * a, Q₀.mul_mem_left c₀ ha, map_mul π c₀ a⟩
            · rintro ⟨a, ha, rfl⟩; exact Ideal.mem_map_of_mem π ha
          exact heq ▸ hp
        obtain ⟨a, ha, hap⟩ := hmem_img
        have hsub : p - a ∈ RingHom.ker π := by
          rw [RingHom.mem_ker, map_sub, hap, sub_self]
        have hadd : p = (p - a) + a := by ring
        rw [hadd]
        exact Q₀.add_mem (hker_le_Q₀ hsub) ha
      · exact Ideal.le_comap_map
    have hQbar_prime : Qbar.IsPrime := by
      constructor
      · intro htop
        have h1 : (1 : R[X]) ∈ Qbar.comap π := by rw [Ideal.mem_comap, map_one, htop]; trivial
        rw [hQbar_comap] at h1
        exact (inferInstance : Q₀.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem Q₀ h1 isUnit_one)
      · intro x y hxy
        obtain ⟨x₀, rfl⟩ := hπ_surj x
        obtain ⟨y₀, rfl⟩ := hπ_surj y
        rw [← map_mul] at hxy
        have hmem : x₀ * y₀ ∈ Q₀ := hQbar_comap ▸ hxy
        rcases (inferInstance : Q₀.IsPrime).mem_or_mem hmem with hx | hy
        · exact Or.inl (Ideal.mem_map_of_mem π hx)
        · exact Or.inr (Ideal.mem_map_of_mem π hy)
    let fbar : κ[X] := π fR
    have hfbar_eq : fbar = f.map ((IsLocalRing.residue R).comp (algebraMap K R)) := by
      change fR.map (IsLocalRing.residue R) = _
      dsimp only [fR]
      rw [Polynomial.map_map]
    have hfbar_mem : fbar ∈ Qbar := by
      refine Ideal.mem_map_of_mem π ?_
      change mk fR ∈ Q
      rw [AdjoinRoot.mk_self]
      exact Q.zero_mem
    obtain ⟨gbar, hQbar_span⟩ := IsPrincipalIdealRing.principal Qbar
    have hgbar_nunit : ¬ IsUnit gbar := by
      intro hu
      apply hQbar_prime.ne_top
      rw [hQbar_span]
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_singleton gbar)) hu
    have hgbar_dvd_fbar : gbar ∣ fbar := by
      rw [hQbar_span, Ideal.mem_span_singleton] at hfbar_mem
      exact hfbar_mem
    obtain ⟨hbar, hfbar_fac⟩ := hgbar_dvd_fbar
    have hhbar_nmem : hbar ∉ Qbar := by
      intro hh
      rw [hQbar_span, Ideal.mem_span_singleton] at hh
      obtain ⟨w, rfl⟩ := hh
      obtain ⟨u, v, huv⟩ := hf_sep
      let φK : K →+* κ := (IsLocalRing.residue R).comp (algebraMap K R)
      have huv_bar : u.map φK * fbar + v.map φK * Polynomial.derivative fbar = 1 := by
        have h1 := congrArg (Polynomial.map φK) huv
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at h1
        rw [← Polynomial.derivative_map, ← hfbar_eq] at h1
        exact h1
      have hdg1 : gbar ∣ fbar := ⟨gbar * w, hfbar_fac⟩
      have hdg2 : gbar ∣ Polynomial.derivative fbar := by
        rw [hfbar_fac, Polynomial.derivative_mul, Polynomial.derivative_mul]
        refine dvd_add ?_ ?_
        · exact ⟨Polynomial.derivative gbar * w, by ring⟩
        · exact ⟨Polynomial.derivative gbar * w + gbar * Polynomial.derivative w, by ring⟩
      have hd1 : gbar ∣ 1 := by
        rw [← huv_bar]
        exact dvd_add (dvd_mul_of_dvd_right hdg1 _) (dvd_mul_of_dvd_right hdg2 _)
      exact hgbar_nunit (isUnit_of_dvd_one hd1)
    obtain ⟨h₀, hh₀⟩ := hπ_surj hbar
    obtain ⟨q₀, hq₀⟩ := hmk_surj q
    have hq₀_mem : q₀ ∈ Q₀ := by
      change mk q₀ ∈ Q
      rwa [hq₀]
    have hπq₀_mem : π q₀ ∈ Qbar := Ideal.mem_map_of_mem π hq₀_mem
    rw [hQbar_span, Ideal.mem_span_singleton] at hπq₀_mem
    obtain ⟨cbar, hπq₀_eq⟩ := hπq₀_mem
    obtain ⟨c₀, hc₀⟩ := hπ_surj cbar
    have hprod_ker : h₀ * q₀ - c₀ * fR ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hh₀, hπq₀_eq, hc₀]
      change hbar * (gbar * cbar) - cbar * fbar = 0
      rw [hfbar_fac]
      ring
    have hprod_mapC : h₀ * q₀ - c₀ * fR ∈ (maximalIdeal R).map Polynomial.C :=
      hker_le_mapC hprod_ker
    have hprod_S : mk h₀ * q ∈ (maximalIdeal R).map (algebraMap R S) := by
      have hmk_mem : mk (h₀ * q₀ - c₀ * fR) ∈
          ((maximalIdeal R).map Polynomial.C).map mk :=
        Ideal.mem_map_of_mem mk hprod_mapC
      rw [Ideal.map_map] at hmk_mem
      have hcomp_eq : mk.comp Polynomial.C = algebraMap R S := rfl
      rw [hcomp_eq, map_sub, map_mul, map_mul, hq₀, AdjoinRoot.mk_self, mul_zero, sub_zero] at hmk_mem
      exact hmk_mem
    have hh_nmem : mk h₀ ∉ Q := by
      intro hm
      have hm0 : h₀ ∈ Q₀ := hm
      exact hhbar_nmem (hh₀ ▸ Ideal.mem_map_of_mem π hm0)
    have hunit : IsUnit (algebraMap S (Localization.AtPrime Q) (mk h₀)) :=
      IsLocalization.map_units (Localization.AtPrime Q) (⟨mk h₀, hh_nmem⟩ : Q.primeCompl)
    obtain ⟨u, hu⟩ := hunit
    have hprod_Loc : algebraMap S (Localization.AtPrime Q) (mk h₀ * q) ∈
        (maximalIdeal R).map (algebraMap R (Localization.AtPrime Q)) := by
      have h1 := Ideal.mem_map_of_mem (algebraMap S (Localization.AtPrime Q)) hprod_S
      rw [Ideal.map_map] at h1
      have hcomp : (algebraMap S (Localization.AtPrime Q)).comp (algebraMap R S) =
          algebraMap R (Localization.AtPrime Q) :=
        (IsScalarTower.algebraMap_eq R S (Localization.AtPrime Q)).symm
      rwa [hcomp] at h1
    rw [map_mul, ← hu] at hprod_Loc
    have hq_Loc : algebraMap S (Localization.AtPrime Q) q =
        (↑u⁻¹ : Localization.AtPrime Q) * (↑u * algebraMap S (Localization.AtPrime Q) q) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [Ideal.mem_comap, hq_Loc]
    exact Ideal.mul_mem_left _ _ hprod_Loc

private lemma localize_tensor_at_base_prime
    {K L R : Type*} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    (𝔭 : Ideal R) [𝔭.IsPrime]
    (Q : Ideal (L ⊗[K] R)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom = 𝔭) :
    ∃ (Q₀ : Ideal (L ⊗[K] Localization.AtPrime 𝔭)) (_ : Q₀.IsPrime),
      Q₀.comap (Algebra.TensorProduct.includeRight (R := K) (A := L)
        (B := Localization.AtPrime 𝔭)).toRingHom = maximalIdeal (Localization.AtPrime 𝔭) ∧
      Nonempty (Localization.AtPrime Q ≃+* Localization.AtPrime Q₀) := by
  classical
  let R₀ := Localization.AtPrime 𝔭
  let j : L ⊗[K] R →ₐ[L] L ⊗[K] R₀ :=
    Algebra.TensorProduct.map (AlgHom.id L L) (IsScalarTower.toAlgHom K R R₀)
  let : Algebra (L ⊗[K] R) (L ⊗[K] R₀) := j.toRingHom.toAlgebra
  let M : Submonoid (L ⊗[K] R) :=
    𝔭.primeCompl.map (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom.toMonoidHom
  have hM_loc : IsLocalization M (L ⊗[K] R₀) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, s, hs, rfl⟩
      change IsUnit (j (1 ⊗ₜ[K] s))
      have hu : IsUnit (algebraMap R R₀ s) := IsLocalization.map_units R₀ ⟨s, hs⟩
      obtain ⟨u, hu'⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨(1 : L) ⊗ₜ[K] (↑u⁻¹ : R₀), ?_⟩
      change ((1 : L) ⊗ₜ[K] algebraMap R R₀ s) * ((1 : L) ⊗ₜ[K] (↑u⁻¹ : R₀)) = 1
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hu', Units.mul_inv]
      rfl
    · intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨(0, 1), by simp⟩
      | tmul l r₀ =>
        obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj 𝔭.primeCompl r₀
        refine ⟨(l ⊗ₜ[K] r, ⟨(1 : L) ⊗ₜ[K] s.1, s.1, s.2, rfl⟩), ?_⟩
        change (l ⊗ₜ[K] r₀) * ((1 : L) ⊗ₜ[K] algebraMap R R₀ s.1) = l ⊗ₜ[K] algebraMap R R₀ r
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hrs]
      | add z₁ z₂ ih₁ ih₂ =>
        obtain ⟨⟨x₁, m₁⟩, h₁⟩ := ih₁
        obtain ⟨⟨x₂, m₂⟩, h₂⟩ := ih₂
        refine ⟨(x₁ * m₂.1 + x₂ * m₁.1, m₁ * m₂), ?_⟩
        change (z₁ + z₂) * j (m₁.1 * m₂.1) = j (x₁ * m₂.1 + x₂ * m₁.1)
        rw [map_mul, map_add, map_mul, map_mul, add_mul]
        have h1' : z₁ * j m₁.1 = j x₁ := h₁
        have h2' : z₂ * j m₂.1 = j x₂ := h₂
        calc z₁ * (j m₁.1 * j m₂.1) + z₂ * (j m₁.1 * j m₂.1)
            = (z₁ * j m₁.1) * j m₂.1 + (z₂ * j m₂.1) * j m₁.1 := by ring
          _ = j x₁ * j m₂.1 + j x₂ * j m₁.1 := by rw [h1', h2']
    · intro x y hxy
      let b := Module.Free.chooseBasis K L
      let ι := Module.Free.ChooseBasisIndex K L
      let eR : L ⊗[K] R ≃ₗ[K] (ι →₀ R) :=
        ((b.repr.rTensor R).trans (TensorProduct.finsuppLeft K K K R ι)).trans
          (Finsupp.mapRange.linearEquiv (TensorProduct.lid K R))
      let eR₀ : L ⊗[K] R₀ ≃ₗ[K] (ι →₀ R₀) :=
        ((b.repr.rTensor R₀).trans (TensorProduct.finsuppLeft K K K R₀ ι)).trans
          (Finsupp.mapRange.linearEquiv (TensorProduct.lid K R₀))
      have heR_tmul : ∀ (l : L) (r : R) (i : ι), eR (l ⊗ₜ[K] r) i = b.repr l i • r := by
        intro l r i
        simp only [eR, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
          Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
          TensorProduct.finsuppLeft_apply_tmul_apply, TensorProduct.lid_tmul]
      have heR₀_tmul : ∀ (l : L) (r₀ : R₀) (i : ι), eR₀ (l ⊗ₜ[K] r₀) i = b.repr l i • r₀ := by
        intro l r₀ i
        simp only [eR₀, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
          Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
          TensorProduct.finsuppLeft_apply_tmul_apply, TensorProduct.lid_tmul]
      have hcomm : ∀ (w : L ⊗[K] R) (i : ι), eR₀ (j w) i = algebraMap R R₀ (eR w i) := by
        intro w i
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul l r =>
          change eR₀ (l ⊗ₜ[K] algebraMap R R₀ r) i = algebraMap R R₀ (eR (l ⊗ₜ[K] r) i)
          rw [heR₀_tmul, heR_tmul, Algebra.smul_def, Algebra.smul_def, map_mul,
            IsScalarTower.algebraMap_apply K R R₀]
        | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
      let w : L ⊗[K] R := x - y
      have hjw : j w = 0 := by
        change j (x - y) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hxy
      have hex_s : ∀ i ∈ (eR w).support, ∃ s : 𝔭.primeCompl, s.1 * (eR w i) = 0 := by
        intro i _
        have h0 : algebraMap R R₀ (eR w i) = 0 := by
          rw [← hcomm w i, hjw, map_zero, Finsupp.zero_apply]
        obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := 𝔭.primeCompl)
          (by simpa using h0 : algebraMap R R₀ (eR w i) = algebraMap R R₀ 0)
        exact ⟨s, by simpa using hs⟩
      choose sfn hsfn using hex_s
      let sProd : 𝔭.primeCompl := ∏ i ∈ (eR w).support.attach, sfn i.1 i.2
      refine ⟨⟨(1 : L) ⊗ₜ[K] sProd.1, sProd.1, sProd.2, rfl⟩, ?_⟩
      apply sub_eq_zero.mp
      rw [← mul_sub]
      apply eR.injective
      rw [map_zero]
      ext i
      have hmul_eR : ∀ (r : R) (u : L ⊗[K] R),
          eR (((1 : L) ⊗ₜ[K] r) * u) i = r * eR u i := by
        intro r u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul l a =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, heR_tmul, heR_tmul,
            Algebra.smul_def, Algebra.smul_def]
          ring
        | add u₁ u₂ h₁ h₂ => simp [mul_add, h₁, h₂]
      rw [hmul_eR, Finsupp.zero_apply]
      by_cases hi : i ∈ (eR w).support
      · have hdvd : (sfn i hi).1 ∣ sProd.1 := by
          have hmem : (⟨i, hi⟩ : { j // j ∈ (eR w).support }) ∈ (eR w).support.attach :=
            Finset.mem_attach _ _
          have h1 := Finset.dvd_prod_of_mem (fun p : { j // j ∈ (eR w).support } => (sfn p.1 p.2).1) hmem
          simpa [sProd, Submonoid.coe_finsetProd] using h1
        obtain ⟨c, hc⟩ := hdvd
        rw [hc, mul_comm _ c, mul_assoc]
        change c * ((sfn i hi).1 * eR w i) = 0
        rw [hsfn i hi, mul_zero]
      · rw [Finsupp.notMem_support_iff.mp hi, mul_zero]
  have hdisj : Disjoint (M : Set (L ⊗[K] R)) (Q : Set (L ⊗[K] R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hmem
    exact hs (hQ ▸ hmem)
  let Q₀ : Ideal (L ⊗[K] R₀) := Q.map j.toRingHom
  have hQ₀_prime : Q₀.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M (L ⊗[K] R₀) Q inferInstance hdisj
  have hQ₀_comap_j : Q₀.comap j.toRingHom = Q :=
    IsLocalization.under_map_of_isPrime_disjoint M (L ⊗[K] R₀) inferInstance hdisj
  have hQ₀_comap_R₀ : Q₀.comap (Algebra.TensorProduct.includeRight (R := K) (A := L)
      (B := R₀)).toRingHom = maximalIdeal R₀ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply le_antisymm
    · intro r₀ hr₀
      obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔭.primeCompl r₀
      have h1 : (1 : L) ⊗ₜ[K] algebraMap R R₀ r ∈ Q₀ := by
        have hmul : (1 : L) ⊗ₜ[K] algebraMap R R₀ r =
            ((1 : L) ⊗ₜ[K] IsLocalization.mk' R₀ r s) * ((1 : L) ⊗ₜ[K] algebraMap R R₀ s.1) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm, IsLocalization.mk'_spec']
        rw [hmul]
        exact Q₀.mul_mem_right _ hr₀
      have hrp : r ∈ 𝔭 := by
        rw [← hQ, Ideal.mem_comap, ← hQ₀_comap_j, Ideal.mem_comap]
        exact h1
      have hmk : IsLocalization.mk' R₀ r s =
          IsLocalization.mk' R₀ 1 s * algebraMap R R₀ r := by
        rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
      rw [hmk]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hrp)
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, Ideal.mem_comap]
      have hrQ : (1 : L) ⊗ₜ[K] r ∈ Q := by
        rw [← hQ] at hr
        exact hr
      exact Ideal.mem_map_of_mem j.toRingHom hrQ
  have hLoc : IsLocalization Q.primeCompl (Localization.AtPrime Q₀) := by
    have h1 : IsLocalization (Q₀.comap j.toRingHom).primeCompl (Localization.AtPrime Q₀) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
        (Localization.AtPrime Q₀) Q₀
    have hpc_eq : (Q₀.comap j.toRingHom).primeCompl = Q.primeCompl := by
      ext z
      simp only [Ideal.mem_primeCompl_iff, hQ₀_comap_j]
    exact hpc_eq ▸ h1
  let eLoc : Localization.AtPrime Q ≃+* Localization.AtPrime Q₀ :=
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
      (Localization.AtPrime Q₀)).toRingEquiv
  exact ⟨Q₀, hQ₀_prime, hQ₀_comap_R₀, ⟨eLoc⟩⟩

private lemma isRegularLocalRing_baseChange_simple_transcendental
    {K L R : Type*} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    (t : L) (ht_trans : ¬ IsIntegral K t) (ht_gen : IntermediateField.adjoin K ({t} : Set L) = ⊤)
    (𝔭 : Ideal R) [𝔭.IsPrime] [IsRegularLocalRing (Localization.AtPrime 𝔭)]
    (Q : Ideal (L ⊗[K] R)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom = 𝔭) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  classical
  obtain ⟨Q₀, hQ₀_prime, hQ₀_comap, ⟨eLoc⟩⟩ := localize_tensor_at_base_prime 𝔭 Q hQ
  let R₀ := Localization.AtPrime 𝔭
  have haeval_inj : Function.Injective (Polynomial.aeval (R := K) t) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact ht_trans (IsAlgebraic.isIntegral ⟨p, hp0, hp⟩)
  let : Algebra K[X] L := (Polynomial.aeval (R := K) t).toRingHom.toAlgebra
  have : IsScalarTower K K[X] L :=
    IsScalarTower.of_algebraMap_eq fun c => (Polynomial.aeval_C t c).symm
  have hfrac_KL : IsFractionRing K[X] L := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      have hy0 : (y : K[X]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
      refine isUnit_iff_ne_zero.mpr fun h0 => hy0 ?_
      change Polynomial.aeval t y.1 = 0 at h0
      exact haeval_inj (by rw [h0, map_zero])
    · intro x
      have hx : x ∈ IntermediateField.adjoin K ({t} : Set L) := by rw [ht_gen]; trivial
      rw [IntermediateField.mem_adjoin_simple_iff] at hx
      obtain ⟨p, q, hpq⟩ := hx
      by_cases hq0 : q = 0
      · rw [hq0, map_zero, div_zero] at hpq
        exact ⟨(0, 1), by simp [← hpq]⟩
      · refine ⟨(p, ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq0⟩), ?_⟩
        change x * Polynomial.aeval t q = Polynomial.aeval t p
        have hqne : Polynomial.aeval t q ≠ 0 := fun h0 => hq0 (haeval_inj (by simpa using h0))
        rw [hpq, div_mul_cancel₀ _ hqne]
    · intro x y hxy
      exact ⟨1, by simp [haeval_inj hxy]⟩
  let fPoly : R₀[X] →ₐ[K] L ⊗[K] R₀ :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K K[X] L) (AlgHom.id K R₀)).comp
      ((Algebra.TensorProduct.comm K R₀ K[X]).toAlgHom.comp
        ((polyEquivTensor K R₀).toAlgHom))
  let : Algebra R₀[X] (L ⊗[K] R₀) := fPoly.toRingHom.toAlgebra
  let M : Submonoid R₀[X] :=
    (nonZeroDivisors K[X]).map (Polynomial.mapRingHom (algebraMap K R₀)).toMonoidHom
  have hfPoly_map : ∀ p : K[X], fPoly (p.map (algebraMap K R₀)) = (Polynomial.aeval t p) ⊗ₜ[K] (1 : R₀) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂, TensorProduct.add_tmul]
    | monomial n c =>
      have h1 : polyEquivTensor K R₀ (Polynomial.monomial n (algebraMap K R₀ c)) =
          (algebraMap K R₀ c) ⊗ₜ[K] (Polynomial.X ^ n : K[X]) := by
        apply (polyEquivTensor K R₀).symm.injective
        rw [AlgEquiv.symm_apply_apply, polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.map_pow,
          Polynomial.map_X, Algebra.smul_def, Polynomial.algebraMap_eq,
          Polynomial.C_mul_X_pow_eq_monomial]
      change (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K K[X] L) (AlgHom.id K R₀))
        ((Algebra.TensorProduct.comm K R₀ K[X])
          (polyEquivTensor K R₀ ((Polynomial.monomial n c).map (algebraMap K R₀)))) = _
      rw [Polynomial.map_monomial, h1, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.map_tmul]
      change (Polynomial.aeval t (Polynomial.X ^ n)) ⊗ₜ[K] (algebraMap K R₀ c) =
        (Polynomial.aeval t (Polynomial.monomial n c)) ⊗ₜ[K] (1 : R₀)
      rw [Polynomial.aeval_monomial, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
  have hfPoly_C : ∀ r₀ : R₀, fPoly (Polynomial.C r₀) = (1 : L) ⊗ₜ[K] r₀ := by
    intro r₀
    have h1 : polyEquivTensor K R₀ (Polynomial.C r₀) = r₀ ⊗ₜ[K] (1 : K[X]) := by
      apply (polyEquivTensor K R₀).symm.injective
      rw [AlgEquiv.symm_apply_apply, polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.map_one,
        Algebra.smul_def, mul_one, Polynomial.algebraMap_eq]
    change (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K K[X] L) (AlgHom.id K R₀))
      ((Algebra.TensorProduct.comm K R₀ K[X]) (polyEquivTensor K R₀ (Polynomial.C r₀))) = _
    rw [h1, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul]
    simp
  have hM_loc : IsLocalization M (L ⊗[K] R₀) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, p, hp, rfl⟩
      change IsUnit (fPoly (p.map (algebraMap K R₀)))
      rw [hfPoly_map]
      have hp0 : p ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hp
      have hpL : Polynomial.aeval t p ≠ 0 := fun h0 => hp0 (haeval_inj (by simpa using h0))
      refine isUnit_iff_exists_inv.mpr ⟨(Polynomial.aeval t p)⁻¹ ⊗ₜ[K] (1 : R₀), ?_⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hpL, one_mul]
      rfl
    · intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨(0, 1), by simp⟩
      | tmul l r₀ =>
        obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors K[X]) l
        refine ⟨(Polynomial.C r₀ * p.map (algebraMap K R₀),
          ⟨q.1.map (algebraMap K R₀), q.1, q.2, rfl⟩), ?_⟩
        change (l ⊗ₜ[K] r₀) * fPoly (q.1.map (algebraMap K R₀)) =
          fPoly (Polynomial.C r₀ * p.map (algebraMap K R₀))
        rw [map_mul, hfPoly_C, hfPoly_map, hfPoly_map, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have hpq' : l * Polynomial.aeval t q.1 = Polynomial.aeval t p := hpq
        rw [hpq']
      | add z₁ z₂ ih₁ ih₂ =>
        obtain ⟨⟨x₁, m₁⟩, h₁⟩ := ih₁
        obtain ⟨⟨x₂, m₂⟩, h₂⟩ := ih₂
        refine ⟨(x₁ * m₂.1 + x₂ * m₁.1, m₁ * m₂), ?_⟩
        change (z₁ + z₂) * fPoly (m₁.1 * m₂.1) = fPoly (x₁ * m₂.1 + x₂ * m₁.1)
        rw [map_mul, map_add, map_mul, map_mul, add_mul]
        have h1' : z₁ * fPoly m₁.1 = fPoly x₁ := h₁
        have h2' : z₂ * fPoly m₂.1 = fPoly x₂ := h₂
        calc z₁ * (fPoly m₁.1 * fPoly m₂.1) + z₂ * (fPoly m₁.1 * fPoly m₂.1)
            = (z₁ * fPoly m₁.1) * fPoly m₂.1 + (z₂ * fPoly m₂.1) * fPoly m₁.1 := by ring
          _ = fPoly x₁ * fPoly m₂.1 + fPoly x₂ * fPoly m₁.1 := by rw [h1', h2']
    · intro x y hxy
      have hinj_map : Function.Injective
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K K[X] L) (AlgHom.id K R₀)) := by
        have hlin : (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K K[X] L)
            (AlgHom.id K R₀)).toLinearMap =
            LinearMap.rTensor R₀ (IsScalarTower.toAlgHom K K[X] L).toLinearMap := by
          ext p r₀; simp
        intro a b hab
        have h1 : LinearMap.rTensor R₀ (IsScalarTower.toAlgHom K K[X] L).toLinearMap a =
            LinearMap.rTensor R₀ (IsScalarTower.toAlgHom K K[X] L).toLinearMap b := by
          rw [← hlin]
          exact hab
        exact Module.Flat.rTensor_preserves_injective_linearMap _ haeval_inj h1
      have hxy' : x = y := (polyEquivTensor K R₀).injective
        ((Algebra.TensorProduct.comm K R₀ K[X]).injective (hinj_map hxy))
      exact ⟨1, by simp [hxy']⟩
  let Qpoly : Ideal R₀[X] := Q₀.comap fPoly.toRingHom
  have : Qpoly.IsPrime := Ideal.IsPrime.comap fPoly.toRingHom
  have hQpoly_C : Qpoly.comap Polynomial.C = maximalIdeal R₀ := by
    ext r₀
    rw [Ideal.mem_comap, Ideal.mem_comap, ← hQ₀_comap, Ideal.mem_comap]
    change fPoly (Polynomial.C r₀) ∈ Q₀ ↔ (1 : L) ⊗ₜ[K] r₀ ∈ Q₀
    rw [hfPoly_C]
  have hRegPoly : IsRegularLocalRing (Localization.AtPrime Qpoly) :=
    Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal R₀ Qpoly hQpoly_C
  have hLocPoly : IsLocalization.AtPrime (Localization.AtPrime Q₀) Qpoly :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime Q₀) Q₀
  let ePolyLoc : Localization.AtPrime Qpoly ≃+* Localization.AtPrime Q₀ :=
    (IsLocalization.algEquiv Qpoly.primeCompl (Localization.AtPrime Qpoly)
      (Localization.AtPrime Q₀)).toRingEquiv
  have hRegQ₀ : IsRegularLocalRing (Localization.AtPrime Q₀) :=
    @IsRegularLocalRing.of_ringEquiv _ _ hRegPoly _ _ ePolyLoc
  exact @IsRegularLocalRing.of_ringEquiv _ _ hRegQ₀ _ _ eLoc.symm

private lemma isRegularLocalRing_baseChange_simple_separable
    {K L R : Type*} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    (α : L) (hsep : IsSeparable K α) (hα_gen : IntermediateField.adjoin K ({α} : Set L) = ⊤)
    (𝔭 : Ideal R) [𝔭.IsPrime] [IsRegularLocalRing (Localization.AtPrime 𝔭)]
    (Q : Ideal (L ⊗[K] R)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom = 𝔭) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  classical
  obtain ⟨Q₀, hQ₀_prime, hQ₀_comap, ⟨eLoc⟩⟩ := localize_tensor_at_base_prime 𝔭 Q hQ
  let R₀ := Localization.AtPrime 𝔭
  let f : K[X] := minpoly K α
  have hα : IsIntegral K α := hsep.isIntegral
  have hf_monic : f.Monic := minpoly.monic hα
  have hf_sep : IsCoprime f (Polynomial.derivative f) := hsep
  let eL : AdjoinRoot f ≃ₐ[K] L :=
    (IntermediateField.adjoinRootEquivAdjoin K hα).trans
      ((IntermediateField.equivOfEq hα_gen).trans IntermediateField.topEquiv)
  let e1 : L ⊗[K] R₀ ≃ₐ[K] R₀ ⊗[K] AdjoinRoot f :=
    (Algebra.TensorProduct.congr eL.symm (AlgEquiv.refl)).trans
      (Algebra.TensorProduct.comm K (AdjoinRoot f) R₀)
  let fR₀ : R₀[X] := f.map (algebraMap K R₀)
  let fwd : R₀ ⊗[K] AdjoinRoot f →ₐ[R₀] AdjoinRoot fR₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId R₀ (AdjoinRoot fR₀))
      (AdjoinRoot.liftAlgHom f (Algebra.ofId K (AdjoinRoot fR₀))
        (AdjoinRoot.root fR₀) (by
          rw [Polynomial.eval₂_eq_eval_map]
          have hmap : f.map (algebraMap K (AdjoinRoot fR₀)) =
              fR₀.map (AdjoinRoot.of fR₀) := by
            dsimp only [fR₀]
            rw [Polynomial.map_map]
            rfl
          change Polynomial.eval (AdjoinRoot.root fR₀) (f.map (algebraMap K (AdjoinRoot fR₀))) = 0
          rw [hmap, ← Polynomial.eval₂_eq_eval_map, AdjoinRoot.eval₂_root]))
      (fun _ _ => Commute.all _ _)
  let bwd : AdjoinRoot fR₀ →ₐ[R₀] R₀ ⊗[K] AdjoinRoot f :=
    AdjoinRoot.liftAlgHom fR₀ (Algebra.TensorProduct.includeLeft : R₀ →ₐ[R₀] R₀ ⊗[K] AdjoinRoot f)
      ((1 : R₀) ⊗ₜ[K] AdjoinRoot.root f) (by
        dsimp only [fR₀]
        rw [Polynomial.eval₂_map]
        have hcomp : (Algebra.TensorProduct.includeLeft (R := K) (S := R₀) (A := R₀)
            (B := AdjoinRoot f)).toRingHom.comp (algebraMap K R₀) =
            (Algebra.TensorProduct.includeRight (R := K) (A := R₀)
              (B := AdjoinRoot f)).toRingHom.comp (algebraMap K (AdjoinRoot f)) := by
          ext c
          change (algebraMap K R₀ c) ⊗ₜ[K] (1 : AdjoinRoot f) =
            (1 : R₀) ⊗ₜ[K] (algebraMap K (AdjoinRoot f) c)
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul]
        change Polynomial.eval₂ ((Algebra.TensorProduct.includeLeft (R := K) (S := R₀) (A := R₀)
            (B := AdjoinRoot f)).toRingHom.comp (algebraMap K R₀))
          ((1 : R₀) ⊗ₜ[K] AdjoinRoot.root f) f = 0
        have hroot_eq : (1 : R₀) ⊗ₜ[K] AdjoinRoot.root f =
            (Algebra.TensorProduct.includeRight (R := K) (A := R₀)
              (B := AdjoinRoot f)).toRingHom (AdjoinRoot.root f) := rfl
        rw [hcomp, hroot_eq, ← Polynomial.hom_eval₂]
        have hroot : Polynomial.eval₂ (algebraMap K (AdjoinRoot f)) (AdjoinRoot.root f) f = 0 :=
          AdjoinRoot.eval₂_root f
        rw [hroot, map_zero])
  let e2 : R₀ ⊗[K] AdjoinRoot f ≃ₐ[R₀] AdjoinRoot fR₀ :=
    AlgEquiv.ofAlgHom fwd bwd
      (by
        apply AdjoinRoot.algHom_ext
        simp [fwd, bwd])
      (by
        apply Algebra.TensorProduct.ext'
        intro r₀ x
        induction x using AdjoinRoot.induction_on with
        | ih p =>
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ => simp [map_add, TensorProduct.tmul_add, h₁, h₂]
          | monomial n c =>
            have hmk_mon : AdjoinRoot.mk f (Polynomial.monomial n c) =
                AdjoinRoot.of f c * AdjoinRoot.root f ^ n := by
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
              rfl
            rw [hmk_mon]
            simp only [fwd, bwd, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul,
              map_mul, map_pow, AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_root,
              Algebra.ofId_apply, IsScalarTower.algebraMap_apply K R₀ (AdjoinRoot fR₀),
              AlgHom.commutes]
            change (r₀ ⊗ₜ[K] (1 : AdjoinRoot f)) *
              (((algebraMap K R₀ c) ⊗ₜ[K] (1 : AdjoinRoot f)) *
                ((1 : R₀) ⊗ₜ[K] AdjoinRoot.root f) ^ n) =
              r₀ ⊗ₜ[K] (AdjoinRoot.of f c * AdjoinRoot.root f ^ n)
            have hpow : ∀ m : ℕ, ((1 : R₀) ⊗ₜ[K] AdjoinRoot.root f) ^ m =
                (1 : R₀) ⊗ₜ[K] (AdjoinRoot.root f ^ m) := by
              intro m
              induction m with
              | zero => rfl
              | succ m ihm => rw [pow_succ, ihm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]
            rw [hpow n, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, one_mul, one_mul]
            rw [mul_comm r₀, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def]
            rfl)
  let eTot : L ⊗[K] R₀ ≃+* AdjoinRoot fR₀ := e1.toRingEquiv.trans e2.toRingEquiv
  have heTot_R₀ : ∀ r₀ : R₀, eTot ((1 : L) ⊗ₜ[K] r₀) = algebraMap R₀ (AdjoinRoot fR₀) r₀ := by
    intro r₀
    change e2 (e1 ((1 : L) ⊗ₜ[K] r₀)) = algebraMap R₀ (AdjoinRoot fR₀) r₀
    have h1 : e1 ((1 : L) ⊗ₜ[K] r₀) = r₀ ⊗ₜ[K] (1 : AdjoinRoot f) := by simp [e1]
    rw [h1]
    simp [e2, fwd]
  let Q_adj : Ideal (AdjoinRoot fR₀) := Q₀.comap eTot.symm.toRingHom
  have : Q_adj.IsPrime := Ideal.IsPrime.comap eTot.symm.toRingHom
  have hQ_adj_comap : Q_adj.comap (algebraMap R₀ (AdjoinRoot fR₀)) = maximalIdeal R₀ := by
    ext r₀
    rw [Ideal.mem_comap, Ideal.mem_comap, ← hQ₀_comap, Ideal.mem_comap]
    have h1 : eTot.symm (algebraMap R₀ (AdjoinRoot fR₀) r₀) = (1 : L) ⊗ₜ[K] r₀ := by
      rw [← heTot_R₀, eTot.symm_apply_apply]
    change eTot.symm (algebraMap R₀ (AdjoinRoot fR₀) r₀) ∈ Q₀ ↔ (1 : L) ⊗ₜ[K] r₀ ∈ Q₀
    rw [h1]
  have hRegAdj : IsRegularLocalRing (Localization.AtPrime Q_adj) :=
    isRegularLocalRing_adjoinRoot_monic_separable f hf_monic hf_sep Q_adj hQ_adj_comap
  have hpc : Q_adj.primeCompl.map eTot.symm.toRingHom.toMonoidHom = Q₀.primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ hmem
      exact hx hmem
    · intro hy
      refine ⟨eTot y, fun hx => hy ?_, eTot.symm_apply_apply y⟩
      have h1 : eTot.symm (eTot y) ∈ Q₀ := hx
      rwa [eTot.symm_apply_apply] at h1
  let eAdjLoc : Localization.AtPrime Q_adj ≃+* Localization.AtPrime Q₀ :=
    IsLocalization.ringEquivOfRingEquiv _ _ eTot.symm hpc
  have hRegQ₀ : IsRegularLocalRing (Localization.AtPrime Q₀) :=
    @IsRegularLocalRing.of_ringEquiv _ _ hRegAdj _ _ eAdjLoc
  exact @IsRegularLocalRing.of_ringEquiv _ _ hRegQ₀ _ _ eLoc.symm

private lemma isRegularLocalRing_baseChange_simple_step
    {k₀ K₁ K₂ B₀ : Type*} [Field k₀]
    [Field K₁] [Algebra k₀ K₁] [Field K₂] [Algebra k₀ K₂] [Algebra K₁ K₂] [IsScalarTower k₀ K₁ K₂]
    [CommRing B₀] [Algebra k₀ B₀]
    (𝔭₀ : Ideal B₀) [𝔭₀.IsPrime]
    (hIH : ∀ (Q₁ : Ideal (K₁ ⊗[k₀] B₀)) [Q₁.IsPrime],
      Q₁.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := K₁) (B := B₀)).toRingHom = 𝔭₀ →
      IsRegularLocalRing (Localization.AtPrime Q₁))
    (α : K₂) (hα : ¬ IsIntegral K₁ α ∨ IsSeparable K₁ α)
    (hgen : IntermediateField.adjoin K₁ ({α} : Set K₂) = ⊤)
    (Q : Ideal (K₂ ⊗[k₀] B₀)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := K₂) (B := B₀)).toRingHom = 𝔭₀) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  classical
  let eCancel : K₂ ⊗[K₁] (K₁ ⊗[k₀] B₀) ≃ₐ[K₂] K₂ ⊗[k₀] B₀ :=
    Algebra.TensorProduct.cancelBaseChange k₀ K₁ K₂ K₂ B₀
  let Q₂ : Ideal (K₂ ⊗[K₁] (K₁ ⊗[k₀] B₀)) := Q.comap eCancel.toRingHom
  have : Q₂.IsPrime := Ideal.IsPrime.comap eCancel.toRingHom
  let Q₁ : Ideal (K₁ ⊗[k₀] B₀) :=
    Q₂.comap (Algebra.TensorProduct.includeRight (R := K₁) (A := K₂)
      (B := K₁ ⊗[k₀] B₀)).toRingHom
  have : Q₁.IsPrime := Ideal.IsPrime.comap _
  have hQ₁_comap : Q₁.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := K₁)
      (B := B₀)).toRingHom = 𝔭₀ := by
    ext b
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, ← hQ, Ideal.mem_comap]
    change eCancel ((1 : K₂) ⊗ₜ[K₁] ((1 : K₁) ⊗ₜ[k₀] b)) ∈ Q ↔ (1 : K₂) ⊗ₜ[k₀] b ∈ Q
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  have hReg₁ : IsRegularLocalRing (Localization.AtPrime Q₁) := hIH Q₁ hQ₁_comap
  have hReg₂ : IsRegularLocalRing (Localization.AtPrime Q₂) := by
    rcases hα with htrans | hsep
    · exact isRegularLocalRing_baseChange_simple_transcendental α htrans hgen Q₁ Q₂ rfl
    · exact isRegularLocalRing_baseChange_simple_separable α hsep hgen Q₁ Q₂ rfl
  have hpc : Q₂.primeCompl.map eCancel.toRingHom.toMonoidHom = Q.primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ hmem; exact hx hmem
    · intro hy
      refine ⟨eCancel.symm y, fun hx => hy ?_, eCancel.apply_symm_apply y⟩
      have h1 : eCancel (eCancel.symm y) ∈ Q := hx
      rwa [eCancel.apply_symm_apply] at h1
  let eLoc : Localization.AtPrime Q₂ ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv _ _ eCancel.toRingEquiv hpc
  exact @IsRegularLocalRing.of_ringEquiv _ _ hReg₂ _ _ eLoc

private lemma isRegularLocalRing_baseChange_fg_transcendental
    {k₀ B₀ : Type*} [Field k₀] [CommRing B₀] [Algebra k₀ B₀]
    (𝔭₀ : Ideal B₀) [𝔭₀.IsPrime] [IsRegularLocalRing (Localization.AtPrime 𝔭₀)]
    (n : ℕ) :
    ∀ (K : Type*) [Field K] [Algebra k₀ K] (t : Finset K),
      t.card ≤ n →
      AlgebraicIndependent k₀ ((↑) : t → K) →
      IntermediateField.adjoin k₀ (t : Set K) = ⊤ →
      ∀ (Q : Ideal (K ⊗[k₀] B₀)) [Q.IsPrime],
        Q.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := K) (B := B₀)).toRingHom = 𝔭₀ →
        IsRegularLocalRing (Localization.AtPrime Q) := by
  classical
  induction n with
  | zero =>
    intro K _ _ t hcard _ hgen Q _ hQ
    have ht0 : t = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst ht0
    have htop_bot : (⊤ : IntermediateField k₀ K) = ⊥ := by
      rw [← hgen]; simp [IntermediateField.adjoin_empty]
    let eK : K ≃ₐ[k₀] k₀ :=
      IntermediateField.topEquiv.symm.trans
        ((IntermediateField.equivOfEq htop_bot).trans (IntermediateField.botEquiv k₀ K))
    let eB : K ⊗[k₀] B₀ ≃ₐ[k₀] B₀ :=
      (Algebra.TensorProduct.congr eK (AlgEquiv.refl)).trans (Algebra.TensorProduct.lid k₀ B₀)
    have hcomap : 𝔭₀.comap eB.toRingHom = Q := by
      ext z
      rw [Ideal.mem_comap, ← hQ, Ideal.mem_comap]
      have hz : z = (1 : K) ⊗ₜ[k₀] eB z := by apply eB.injective; simp [eB]
      conv_rhs => rw [hz]
      rfl
    have hpc : Q.primeCompl.map eB.toRingHom.toMonoidHom = 𝔭₀.primeCompl := by
      ext y
      simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩ hmem; exact hx (by rw [← hcomap]; exact hmem)
      · intro hy
        refine ⟨eB.symm y, fun hx => hy ?_, eB.apply_symm_apply y⟩
        have h1 : eB.symm y ∈ 𝔭₀.comap eB.toRingHom := by rw [hcomap]; exact hx
        rw [Ideal.mem_comap] at h1
        change eB (eB.symm y) ∈ 𝔭₀ at h1
        rwa [eB.apply_symm_apply] at h1
    let eLoc : Localization.AtPrime Q ≃+* Localization.AtPrime 𝔭₀ :=
      IsLocalization.ringEquivOfRingEquiv _ _ eB.toRingEquiv hpc
    exact IsRegularLocalRing.of_ringEquiv eLoc.symm
  | succ n ih =>
    intro K _ _ t hcard ht_indep hgen Q _ hQ
    by_cases ht : t.Nonempty
    · obtain ⟨a, ha⟩ := ht
      let t' : Finset K := t.erase a
      have ht'_card : t'.card ≤ n := by
        have h1 : t'.card + 1 = t.card := Finset.card_erase_add_one ha
        omega
      let K₁ : IntermediateField k₀ K := IntermediateField.adjoin k₀ (t' : Set K)
      let t₁ : Finset K₁ := t'.attach.image fun x =>
        ⟨x.1, IntermediateField.subset_adjoin k₀ (t' : Set K) x.2⟩
      have ht₁_card : t₁.card ≤ n := (Finset.card_image_le).trans (by simpa using ht'_card)
      have ht₁_indep : AlgebraicIndependent k₀ ((↑) : t₁ → K₁) := by
        rw [algebraicIndependent_iff_injective_aeval]
        rw [injective_iff_map_eq_zero]
        intro P hP
        let emb : t₁ ↪ t :=
          ⟨fun x => ⟨(x.1 : K), by
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp x.2
            have hy' : (x.1 : K) = y.1 := (congrArg Subtype.val hyx).symm
            rw [hy']
            exact Finset.mem_of_mem_erase y.2⟩,
           fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun z : t => z.1) hxy))⟩
        have hP_K : MvPolynomial.aeval ((↑) : t → K) (MvPolynomial.rename emb P) = 0 := by
          rw [MvPolynomial.aeval_rename]
          have hcomp : ((↑) : t → K) ∘ emb = fun x : t₁ => ((x.1 : K₁) : K) := rfl
          rw [hcomp]
          have h1 := congrArg (IsScalarTower.toAlgHom k₀ K₁ K) hP
          rw [map_zero, mvPoly_aeval_algHom_apply (IsScalarTower.toAlgHom k₀ K₁ K)] at h1
          exact h1
        have hren0 : MvPolynomial.rename emb P = 0 :=
          (algebraicIndependent_iff_injective_aeval.mp ht_indep) (by simpa using hP_K)
        exact MvPolynomial.rename_injective emb emb.injective (by simpa using hren0)
      have ht₁_gen : IntermediateField.adjoin k₀ (t₁ : Set K₁) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hx⟩ _
        let S : IntermediateField k₀ K :=
          { carrier := { y : K | ∃ z : IntermediateField.adjoin k₀ (t₁ : Set K₁), (z.1 : K) = y }
            mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, rfl⟩
            one_mem' := ⟨1, rfl⟩
            add_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ + z₂, rfl⟩
            zero_mem' := ⟨0, rfl⟩
            inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, rfl⟩
            algebraMap_mem' := fun c => ⟨algebraMap k₀ _ c, rfl⟩ }
        have hle : K₁ ≤ S := IntermediateField.adjoin_le_iff.mpr fun y hy => by
          have hy_t₁ : (⟨y, IntermediateField.subset_adjoin k₀ (t' : Set K) hy⟩ : K₁) ∈ t₁ :=
            Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
          exact ⟨⟨_, IntermediateField.subset_adjoin k₀ (t₁ : Set K₁) hy_t₁⟩, rfl⟩
        obtain ⟨z, hz⟩ := hle hx
        have hzx : z.1 = ⟨x, hx⟩ := Subtype.ext hz
        rw [← hzx]
        exact z.2
      have hgen_step : IntermediateField.adjoin K₁ ({a} : Set K) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ IntermediateField.adjoin k₀ (t : Set K) := by rw [hgen]; trivial
        have hle : IntermediateField.adjoin k₀ (t : Set K) ≤
            (IntermediateField.adjoin K₁ ({a} : Set K)).restrictScalars k₀ := by
          rw [IntermediateField.adjoin_le_iff]
          intro y hy
          by_cases hya : y = a
          · subst hya; exact IntermediateField.subset_adjoin K₁ _ (Set.mem_singleton y)
          · have hy' : y ∈ (t' : Set K) := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hya, hy⟩)
            have hyK₁ : y ∈ K₁ := IntermediateField.subset_adjoin k₀ _ hy'
            exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K₁ ({a} : Set K)) (⟨y, hyK₁⟩ : K₁)
        exact hle hx
      have ha_trans : ¬ IsIntegral K₁ a := by
        intro hint
        have halg_step : Algebra.IsAlgebraic K₁ K := by
          have hfin : FiniteDimensional K₁ (IntermediateField.adjoin K₁ ({a} : Set K)) :=
            IntermediateField.adjoin.finiteDimensional hint
          let eTop : K ≃ₐ[K₁] IntermediateField.adjoin K₁ ({a} : Set K) :=
            IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hgen_step.symm)
          have hfinK : FiniteDimensional K₁ K := Module.Finite.equiv eTop.symm.toLinearEquiv
          exact Algebra.IsAlgebraic.of_finite K₁ K
        have htr_K : Algebra.trdeg k₀ K = (t.card : Cardinal) := by
          have hb : IsTranscendenceBasis k₀ ((↑) : t → K) := by
            rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
            refine ⟨ht_indep, ⟨fun x => ?_⟩⟩
            let A : Subalgebra k₀ K := Algebra.adjoin k₀ (Set.range ((↑) : t → K))
            have hfrac : ∀ y : K, ∃ u v : A, (v : K) ≠ 0 ∧ (v : K) * y = (u : K) := by
              let S : IntermediateField k₀ K :=
                { carrier := { y : K | ∃ u v : A, (v : K) ≠ 0 ∧ (v : K) * y = (u : K) }
                  mul_mem' := by
                    rintro x₁ y₁ ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩
                    refine ⟨u₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
                    push_cast
                    calc ((v₁ : K) * (v₂ : K)) * (x₁ * y₁) = ((v₁ : K) * x₁) * ((v₂ : K) * y₁) := by ring
                      _ = (u₁ : K) * (u₂ : K) := by rw [h₁, h₂]
                  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
                  add_mem' := by
                    rintro x₁ y₁ ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩
                    refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
                    push_cast
                    calc ((v₁ : K) * (v₂ : K)) * (x₁ + y₁)
                        = ((v₁ : K) * x₁) * (v₂ : K) + ((v₂ : K) * y₁) * (v₁ : K) := by ring
                      _ = (u₁ : K) * (v₂ : K) + (u₂ : K) * (v₁ : K) := by rw [h₁, h₂]
                  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
                  inv_mem' := by
                    rintro x₁ ⟨u₁, v₁, hv₁, h₁⟩
                    by_cases hx₁ : x₁ = 0
                    · subst hx₁; exact ⟨0, 1, one_ne_zero, by simp⟩
                    · have hu₁ : (u₁ : K) ≠ 0 := by rw [← h₁]; exact mul_ne_zero hv₁ hx₁
                      refine ⟨v₁, u₁, hu₁, ?_⟩
                      calc (u₁ : K) * x₁⁻¹ = ((v₁ : K) * x₁) * x₁⁻¹ := by rw [h₁]
                        _ = (v₁ : K) := by rw [mul_assoc, mul_inv_cancel₀ hx₁, mul_one]
                  algebraMap_mem' := fun c => ⟨algebraMap k₀ A c, 1, one_ne_zero, by simp⟩ }
              have hleS : IntermediateField.adjoin k₀ (t : Set K) ≤ S :=
                IntermediateField.adjoin_le_iff.mpr fun y hy =>
                  ⟨⟨y, Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩⟩, 1, one_ne_zero, by simp⟩
              intro y; exact hleS (by rw [hgen]; trivial)
            obtain ⟨u, v, hv0, huv⟩ := hfrac x
            refine ⟨Polynomial.C v * Polynomial.X - Polynomial.C u, ?_, ?_⟩
            · intro h0
              have h1 := congrArg (fun p => Polynomial.coeff p 1) h0
              simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
                Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at h1
              exact hv0 (congrArg Subtype.val h1)
            · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
              change (v : K) * x - (u : K) = 0
              rw [huv, sub_self]
          simpa [Cardinal.mk_fintype] using hb.cardinalMk_eq_trdeg.symm
        have htr_K₁ : Algebra.trdeg k₀ K₁ = (t₁.card : Cardinal) := by
          have hb : IsTranscendenceBasis k₀ ((↑) : t₁ → K₁) := by
            rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
            refine ⟨ht₁_indep, ⟨fun x => ?_⟩⟩
            let A : Subalgebra k₀ K₁ := Algebra.adjoin k₀ (Set.range ((↑) : t₁ → K₁))
            have hfrac : ∀ y : K₁, ∃ u v : A, (v : K₁) ≠ 0 ∧ (v : K₁) * y = (u : K₁) := by
              let S : IntermediateField k₀ K₁ :=
                { carrier := { y : K₁ | ∃ u v : A, (v : K₁) ≠ 0 ∧ (v : K₁) * y = (u : K₁) }
                  mul_mem' := by
                    rintro x₁ y₁ ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩
                    refine ⟨u₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
                    push_cast
                    calc ((v₁ : K₁) * (v₂ : K₁)) * (x₁ * y₁) = ((v₁ : K₁) * x₁) * ((v₂ : K₁) * y₁) := by ring
                      _ = (u₁ : K₁) * (u₂ : K₁) := by rw [h₁, h₂]
                  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
                  add_mem' := by
                    rintro x₁ y₁ ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩
                    refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
                    push_cast
                    calc ((v₁ : K₁) * (v₂ : K₁)) * (x₁ + y₁)
                        = ((v₁ : K₁) * x₁) * (v₂ : K₁) + ((v₂ : K₁) * y₁) * (v₁ : K₁) := by ring
                      _ = (u₁ : K₁) * (v₂ : K₁) + (u₂ : K₁) * (v₁ : K₁) := by rw [h₁, h₂]
                  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
                  inv_mem' := by
                    rintro x₁ ⟨u₁, v₁, hv₁, h₁⟩
                    by_cases hx₁ : x₁ = 0
                    · subst hx₁; exact ⟨0, 1, one_ne_zero, by simp⟩
                    · have hu₁ : (u₁ : K₁) ≠ 0 := by rw [← h₁]; exact mul_ne_zero hv₁ hx₁
                      refine ⟨v₁, u₁, hu₁, ?_⟩
                      calc (u₁ : K₁) * x₁⁻¹ = ((v₁ : K₁) * x₁) * x₁⁻¹ := by rw [h₁]
                        _ = (v₁ : K₁) := by rw [mul_assoc, mul_inv_cancel₀ hx₁, mul_one]
                  algebraMap_mem' := fun c => ⟨algebraMap k₀ A c, 1, one_ne_zero, by simp⟩ }
              have hleS : IntermediateField.adjoin k₀ (t₁ : Set K₁) ≤ S :=
                IntermediateField.adjoin_le_iff.mpr fun y hy =>
                  ⟨⟨y, Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩⟩, 1, one_ne_zero, by simp⟩
              intro y; exact hleS (by rw [ht₁_gen]; trivial)
            obtain ⟨u, v, hv0, huv⟩ := hfrac x
            refine ⟨Polynomial.C v * Polynomial.X - Polynomial.C u, ?_, ?_⟩
            · intro h0
              have h1 := congrArg (fun p => Polynomial.coeff p 1) h0
              simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
                Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at h1
              exact hv0 (congrArg Subtype.val h1)
            · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
              change (v : K₁) * x - (u : K₁) = 0
              rw [huv, sub_self]
          simpa [Cardinal.mk_fintype] using hb.cardinalMk_eq_trdeg.symm
        have hadd : Algebra.trdeg k₀ K₁ + Algebra.trdeg K₁ K = Algebra.trdeg k₀ K := trdeg_add_eq k₀ K₁
        have htr0 : Algebra.trdeg K₁ K = 0 := trdeg_eq_zero_iff.mpr halg_step
        rw [htr_K₁, htr_K, htr0, add_zero] at hadd
        have hcard_eq : t₁.card = t.card := by exact_mod_cast hadd
        have ht₁_le_t' : t₁.card ≤ t'.card := (Finset.card_image_le).trans (by simp)
        have ht'_lt : t'.card < t.card := Finset.card_erase_lt_of_mem ha
        omega
      exact isRegularLocalRing_baseChange_simple_step (K₁ := K₁) (K₂ := K) 𝔭₀
        (fun Q₁ _ hQ₁ => ih K₁ t₁ ht₁_card ht₁_indep ht₁_gen Q₁ hQ₁) a (Or.inl ha_trans) hgen_step Q hQ
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      exact ih K t (by simp [ht0]) ht_indep hgen Q hQ

private lemma isRegularLocalRing_baseChange_fg_separable
    {k₀ B₀ : Type*} [Field k₀] [CommRing B₀] [Algebra k₀ B₀]
    (𝔭₀ : Ideal B₀) [𝔭₀.IsPrime] [IsRegularLocalRing (Localization.AtPrime 𝔭₀)]
    (n : ℕ) :
    ∀ (K : Type*) [Field K] [Algebra k₀ K] [Algebra.IsSeparable k₀ K] (s : Finset K),
      s.card ≤ n →
      IntermediateField.adjoin k₀ (s : Set K) = ⊤ →
      ∀ (Q : Ideal (K ⊗[k₀] B₀)) [Q.IsPrime],
        Q.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := K) (B := B₀)).toRingHom = 𝔭₀ →
        IsRegularLocalRing (Localization.AtPrime Q) := by
  classical
  induction n with
  | zero =>
    intro K _ _ _ s hcard hgen Q _ hQ
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hs0
    have htop_bot : (⊤ : IntermediateField k₀ K) = ⊥ := by
      rw [← hgen]; simp [IntermediateField.adjoin_empty]
    let eK : K ≃ₐ[k₀] k₀ :=
      IntermediateField.topEquiv.symm.trans
        ((IntermediateField.equivOfEq htop_bot).trans (IntermediateField.botEquiv k₀ K))
    let eB : K ⊗[k₀] B₀ ≃ₐ[k₀] B₀ :=
      (Algebra.TensorProduct.congr eK (AlgEquiv.refl)).trans (Algebra.TensorProduct.lid k₀ B₀)
    have hcomap : 𝔭₀.comap eB.toRingHom = Q := by
      ext z
      rw [Ideal.mem_comap, ← hQ, Ideal.mem_comap]
      have hz : z = (1 : K) ⊗ₜ[k₀] eB z := by apply eB.injective; simp [eB]
      conv_rhs => rw [hz]
      rfl
    have hpc : Q.primeCompl.map eB.toRingHom.toMonoidHom = 𝔭₀.primeCompl := by
      ext y
      simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩ hmem; exact hx (by rw [← hcomap]; exact hmem)
      · intro hy
        refine ⟨eB.symm y, fun hx => hy ?_, eB.apply_symm_apply y⟩
        have h1 : eB.symm y ∈ 𝔭₀.comap eB.toRingHom := by rw [hcomap]; exact hx
        rw [Ideal.mem_comap] at h1
        change eB (eB.symm y) ∈ 𝔭₀ at h1
        rwa [eB.apply_symm_apply] at h1
    let eLoc : Localization.AtPrime Q ≃+* Localization.AtPrime 𝔭₀ :=
      IsLocalization.ringEquivOfRingEquiv _ _ eB.toRingEquiv hpc
    exact IsRegularLocalRing.of_ringEquiv eLoc.symm
  | succ n ih =>
    intro K _ _ _ s hcard hgen Q _ hQ
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha⟩ := hs
      let s' : Finset K := s.erase a
      have hs'_card : s'.card ≤ n := by
        have h1 : s'.card + 1 = s.card := Finset.card_erase_add_one ha
        omega
      let K₁ : IntermediateField k₀ K := IntermediateField.adjoin k₀ (s' : Set K)
      have : Algebra.IsSeparable k₀ K₁ := Algebra.isSeparable_tower_bot_of_isSeparable k₀ K₁ K
      let s₁ : Finset K₁ := s'.attach.image fun x =>
        ⟨x.1, IntermediateField.subset_adjoin k₀ (s' : Set K) x.2⟩
      have hs₁_card : s₁.card ≤ n := (Finset.card_image_le).trans (by simpa using hs'_card)
      have hs₁_gen : IntermediateField.adjoin k₀ (s₁ : Set K₁) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hx⟩ _
        let S : IntermediateField k₀ K :=
          { carrier := { y : K | ∃ z : IntermediateField.adjoin k₀ (s₁ : Set K₁), (z.1 : K) = y }
            mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, rfl⟩
            one_mem' := ⟨1, rfl⟩
            add_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ + z₂, rfl⟩
            zero_mem' := ⟨0, rfl⟩
            inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, rfl⟩
            algebraMap_mem' := fun c => ⟨algebraMap k₀ _ c, rfl⟩ }
        have hle : K₁ ≤ S := IntermediateField.adjoin_le_iff.mpr fun y hy => by
          have hy_s₁ : (⟨y, IntermediateField.subset_adjoin k₀ (s' : Set K) hy⟩ : K₁) ∈ s₁ :=
            Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
          exact ⟨⟨_, IntermediateField.subset_adjoin k₀ (s₁ : Set K₁) hy_s₁⟩, rfl⟩
        obtain ⟨z, hz⟩ := hle hx
        have hzx : z.1 = ⟨x, hx⟩ := Subtype.ext hz
        rw [← hzx]
        exact z.2
      have hgen_step : IntermediateField.adjoin K₁ ({a} : Set K) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ IntermediateField.adjoin k₀ (s : Set K) := by rw [hgen]; trivial
        have hle : IntermediateField.adjoin k₀ (s : Set K) ≤
            (IntermediateField.adjoin K₁ ({a} : Set K)).restrictScalars k₀ := by
          rw [IntermediateField.adjoin_le_iff]
          intro y hy
          by_cases hya : y = a
          · subst hya; exact IntermediateField.subset_adjoin K₁ _ (Set.mem_singleton y)
          · have hy' : y ∈ (s' : Set K) := Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hya, hy⟩)
            have hyK₁ : y ∈ K₁ := IntermediateField.subset_adjoin k₀ _ hy'
            exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K₁ ({a} : Set K)) (⟨y, hyK₁⟩ : K₁)
        exact hle hx
      have ha_sep : IsSeparable K₁ a := IsSeparable.tower_top K₁ (Algebra.IsSeparable.isSeparable k₀ a)
      exact isRegularLocalRing_baseChange_simple_step (K₁ := K₁) (K₂ := K) 𝔭₀
        (fun Q₁ _ hQ₁ => ih K₁ s₁ hs₁_card hs₁_gen Q₁ hQ₁) a (Or.inr ha_sep) hgen_step Q hQ
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      exact ih K s (by simp [hs0]) hgen Q hQ

private lemma isRegularLocalRing_baseChange_tower_separable
    {k₀ T K B₀ : Type*} [Field k₀] [Field T] [Field K]
    [Algebra k₀ T] [Algebra k₀ K] [Algebra T K] [IsScalarTower k₀ T K]
    [Algebra.IsSeparable T K]
    [CommRing B₀] [Algebra k₀ B₀]
    (𝔭₀ : Ideal B₀) [𝔭₀.IsPrime] [IsRegularLocalRing (Localization.AtPrime 𝔭₀)]
    (t : Finset T) (ht_indep : AlgebraicIndependent k₀ ((↑) : t → T))
    (ht_gen : IntermediateField.adjoin k₀ (t : Set T) = ⊤)
    (s : Finset K) (hs_gen : IntermediateField.adjoin T (s : Set K) = ⊤)
    (Q : Ideal (K ⊗[k₀] B₀)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := K) (B := B₀)).toRingHom = 𝔭₀) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  classical
  let eCancel : K ⊗[T] (T ⊗[k₀] B₀) ≃ₐ[K] K ⊗[k₀] B₀ :=
    Algebra.TensorProduct.cancelBaseChange k₀ T K K B₀
  let Q₂ : Ideal (K ⊗[T] (T ⊗[k₀] B₀)) := Q.comap eCancel.toRingHom
  have : Q₂.IsPrime := Ideal.IsPrime.comap eCancel.toRingHom
  let Q₁ : Ideal (T ⊗[k₀] B₀) :=
    Q₂.comap (Algebra.TensorProduct.includeRight (R := T) (A := K)
      (B := T ⊗[k₀] B₀)).toRingHom
  have : Q₁.IsPrime := Ideal.IsPrime.comap _
  have hQ₁_comap : Q₁.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := T)
      (B := B₀)).toRingHom = 𝔭₀ := by
    ext b
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, ← hQ, Ideal.mem_comap]
    change eCancel ((1 : K) ⊗ₜ[T] ((1 : T) ⊗ₜ[k₀] b)) ∈ Q ↔ (1 : K) ⊗ₜ[k₀] b ∈ Q
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  have hReg₁ : IsRegularLocalRing (Localization.AtPrime Q₁) :=
    isRegularLocalRing_baseChange_fg_transcendental 𝔭₀ t.card T t le_rfl ht_indep ht_gen Q₁ hQ₁_comap
  have hReg₂ : IsRegularLocalRing (Localization.AtPrime Q₂) :=
    isRegularLocalRing_baseChange_fg_separable Q₁ s.card K s le_rfl hs_gen Q₂ rfl
  have hpc : Q₂.primeCompl.map eCancel.toRingHom.toMonoidHom = Q.primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ hmem; exact hx hmem
    · intro hy
      refine ⟨eCancel.symm y, fun hx => hy ?_, eCancel.apply_symm_apply y⟩
      have h1 : eCancel (eCancel.symm y) ∈ Q := hx
      rwa [eCancel.apply_symm_apply] at h1
  let eLoc : Localization.AtPrime Q₂ ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv _ _ eCancel.toRingEquiv hpc
  exact @IsRegularLocalRing.of_ringEquiv _ _ hReg₂ _ _ eLoc

private lemma flat_tensor_sub_field
    {k₀ k₁ k B₀ : Type*} [Field k₀] [Field k₁] [Field k]
    [Algebra k₀ k₁] [Algebra k₀ k] [Algebra k₁ k] [IsScalarTower k₀ k₁ k]
    [CommRing B₀] [Algebra k₀ B₀]
    [Algebra (k₁ ⊗[k₀] B₀) (k ⊗[k₀] B₀)]
    (halg : ∀ r, algebraMap (k₁ ⊗[k₀] B₀) (k ⊗[k₀] B₀) r =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k₀ k₁ k) (AlgHom.id k₀ B₀) r) :
    Module.Flat (k₁ ⊗[k₀] B₀) (k ⊗[k₀] B₀) := by
  let eCancel : k ⊗[k₁] (k₁ ⊗[k₀] B₀) ≃ₐ[k] k ⊗[k₀] B₀ :=
    Algebra.TensorProduct.cancelBaseChange k₀ k₁ k k B₀
  have : Module.Flat k₁ k := inferInstance
  have : Module.Flat (k₁ ⊗[k₀] B₀) ((k₁ ⊗[k₀] B₀) ⊗[k₁] k) :=
    Module.Flat.baseChange k₁ (k₁ ⊗[k₀] B₀) k
  let eDirect : ((k₁ ⊗[k₀] B₀) ⊗[k₁] k) ≃ₗ[k₁ ⊗[k₀] B₀] (k ⊗[k₀] B₀) :=
    { toFun := fun x => eCancel (TensorProduct.comm k₁ (k₁ ⊗[k₀] B₀) k x)
      invFun := fun y => TensorProduct.comm k₁ k (k₁ ⊗[k₀] B₀) (eCancel.symm y)
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul a c =>
          simp only [RingHom.id_apply, TensorProduct.smul_tmul', TensorProduct.comm_tmul,
            smul_eq_mul]
          rw [Algebra.smul_def r (eCancel (c ⊗ₜ[k₁] a)), halg r]
          change eCancel (c ⊗ₜ[k₁] (r * a)) =
            Algebra.TensorProduct.map (IsScalarTower.toAlgHom k₀ k₁ k) (AlgHom.id k₀ B₀) r *
              eCancel (c ⊗ₜ[k₁] a)
          have hmul : c ⊗ₜ[k₁] (r * a) = ((1 : k) ⊗ₜ[k₁] r) * (c ⊗ₜ[k₁] a) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [hmul, map_mul]
          congr 1
          induction r using TensorProduct.induction_on with
          | zero => simp
          | tmul c₁ b =>
            dsimp only [eCancel]
            rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.map_tmul]
            change (c₁ • (1 : k)) ⊗ₜ[k₀] b = (algebraMap k₁ k c₁) ⊗ₜ[k₀] b
            rw [Algebra.smul_def, mul_one]
          | add r₁ r₂ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
        | add x y hx hy => simp [smul_add, hx, hy] }
  exact Module.Flat.of_linearEquiv eDirect.symm

private lemma isLocalHom_localization_map_atPrime
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Q : Ideal S) [Q.IsPrime] (Q₁ : Ideal R) [Q₁.IsPrime]
    (hQ₁_def : Q₁ = Q.comap f)
    (hpc_le : Q₁.primeCompl ≤ Submonoid.comap f.toMonoidHom Q.primeCompl) :
    IsLocalHom (IsLocalization.map (Localization.AtPrime Q) f hpc_le :
      Localization.AtPrime Q₁ →+* Localization.AtPrime Q) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq Q₁.primeCompl x
  by_contra hnu
  have ham : IsLocalization.mk' (Localization.AtPrime Q₁) a s ∈
      maximalIdeal (Localization.AtPrime Q₁) := (IsLocalRing.mem_maximalIdeal _).mpr hnu
  have haQ₁ : a ∈ Q₁ := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime Q₁) Q₁,
      Ideal.under_def, Ideal.mem_comap]
    have hmul : algebraMap R (Localization.AtPrime Q₁) a =
        algebraMap R (Localization.AtPrime Q₁) s.1 *
          IsLocalization.mk' (Localization.AtPrime Q₁) a s :=
      (IsLocalization.mk'_spec' _ a s).symm
    rw [hmul]
    exact Ideal.mul_mem_left _ _ ham
  have haQ : f a ∈ Q := by rw [hQ₁_def] at haQ₁; exact haQ₁
  have hmap_mem : IsLocalization.map (Localization.AtPrime Q) f hpc_le
      (IsLocalization.mk' (Localization.AtPrime Q₁) a s) ∈
      maximalIdeal (Localization.AtPrime Q) := by
    have hmk1 : IsLocalization.map (Localization.AtPrime Q) f hpc_le
        (IsLocalization.mk' (Localization.AtPrime Q₁) a s) =
        IsLocalization.mk' (Localization.AtPrime Q) (f a) (⟨f s.1, hpc_le s.2⟩ : Q.primeCompl) :=
      IsLocalization.map_mk' hpc_le a s
    rw [hmk1, ← Localization.AtPrime.map_eq_maximalIdeal]
    have hmk : IsLocalization.mk' (Localization.AtPrime Q) (f a) (⟨f s.1, hpc_le s.2⟩ : Q.primeCompl) =
        IsLocalization.mk' (Localization.AtPrime Q) (1 : S) (⟨f s.1, hpc_le s.2⟩ : Q.primeCompl) *
          algebraMap S (Localization.AtPrime Q) (f a) := by
      rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
    rw [hmk]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ haQ)
  exact (IsLocalRing.mem_maximalIdeal _).mp hmap_mem hx

private lemma isRegularLocalRing_of_flat_localization_map_aux
    {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.Flat R S]
    (Q : Ideal S) [Q.IsPrime] (Q₁ : Ideal R) [Q₁.IsPrime]
    (hQ_eq_map : Q₁.map (algebraMap R S) = Q)
    [IsRegularLocalRing (Localization.AtPrime Q₁)]
    (locMap : Localization.AtPrime Q₁ →+* Localization.AtPrime Q)
    (h1 : ∀ x : R, locMap (algebraMap R (Localization.AtPrime Q₁) x) =
      algebraMap S (Localization.AtPrime Q) (algebraMap R S x))
    [IsLocalHom locMap] :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let : Algebra (Localization.AtPrime Q₁) (Localization.AtPrime Q) := locMap.toAlgebra
  have : IsScalarTower R (Localization.AtPrime Q₁) (Localization.AtPrime Q) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q)]
      exact (h1 x).symm
  have hFlat_total : Module.Flat R (Localization.AtPrime Q) :=
    Module.Flat.trans R S (Localization.AtPrime Q)
  have hFlat_loc : Module.Flat (Localization.AtPrime Q₁) (Localization.AtPrime Q) :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime Q₁) Q₁.primeCompl
      (Localization.AtPrime Q)).mpr hFlat_total
  apply isRegularLocalRing_of_flat_local_map_maximalIdeal
    (R := Localization.AtPrime Q₁) (S := Localization.AtPrime Q)
  have hcomp : locMap.comp (algebraMap R (Localization.AtPrime Q₁)) =
      (algebraMap S (Localization.AtPrime Q)).comp (algebraMap R S) :=
    RingHom.ext h1
  calc (maximalIdeal (Localization.AtPrime Q₁)).map locMap
      = (Q₁.map (algebraMap R (Localization.AtPrime Q₁))).map locMap := by
        rw [Localization.AtPrime.map_eq_maximalIdeal]
    _ = Q₁.map (locMap.comp (algebraMap R (Localization.AtPrime Q₁))) := Ideal.map_map _ _
    _ = Q₁.map ((algebraMap S (Localization.AtPrime Q)).comp (algebraMap R S)) :=
        congrArg (fun f => Q₁.map f) hcomp
    _ = (Q₁.map (algebraMap R S)).map (algebraMap S (Localization.AtPrime Q)) :=
        (Ideal.map_map _ _).symm
    _ = Q.map (algebraMap S (Localization.AtPrime Q)) :=
        congrArg (fun I => I.map (algebraMap S (Localization.AtPrime Q))) hQ_eq_map
    _ = maximalIdeal (Localization.AtPrime Q) := Localization.AtPrime.map_eq_maximalIdeal

private lemma isRegularLocalRing_of_flat_localization_map
    {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing S]
    [Algebra R S] [Module.Flat R S]
    (Q : Ideal S) [Q.IsPrime] (Q₁ : Ideal R) [Q₁.IsPrime]
    (hQ₁_def : Q₁ = Q.comap (algebraMap R S))
    (hQ_eq_map : Q₁.map (algebraMap R S) = Q)
    [IsRegularLocalRing (Localization.AtPrime Q₁)] :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  have hpc_le : Q₁.primeCompl ≤ Submonoid.comap (algebraMap R S).toMonoidHom Q.primeCompl := by
    intro x hx
    change algebraMap R S x ∉ Q
    intro hmem
    exact hx (by rw [hQ₁_def]; exact hmem)
  have : IsLocalHom (IsLocalization.map (Localization.AtPrime Q) (algebraMap R S) hpc_le :
      Localization.AtPrime Q₁ →+* Localization.AtPrime Q) :=
    isLocalHom_localization_map_atPrime (algebraMap R S) Q Q₁ hQ₁_def hpc_le
  exact isRegularLocalRing_of_flat_localization_map_aux Q Q₁ hQ_eq_map
    (IsLocalization.map (Localization.AtPrime Q) (algebraMap R S) hpc_le)
    (fun x => IsLocalization.map_eq hpc_le x)

private lemma isRegularLocalRing_baseChange_sub_field
    {k₀ k₁ k B₀ : Type*} [Field k₀] [Field k₁] [Field k]
    [Algebra k₀ k₁] [Algebra k₀ k] [Algebra k₁ k] [IsScalarTower k₀ k₁ k]
    [CommRing B₀] [Algebra k₀ B₀] [Algebra.FiniteType k₀ B₀]
    (Q : Ideal (k ⊗[k₀] B₀)) [Q.IsPrime]
    (Q₁ : Ideal (k₁ ⊗[k₀] B₀)) [Q₁.IsPrime]
    (hQ₁_def : Q₁ = Q.comap (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k₀ k₁ k) (AlgHom.id k₀ B₀)).toRingHom)
    (hQ_eq_map : Q₁.map (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k₀ k₁ k) (AlgHom.id k₀ B₀)).toRingHom = Q)
    [IsRegularLocalRing (Localization.AtPrime Q₁)] :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  have : Algebra.FiniteType k (k ⊗[k₀] B₀) := inferInstance
  have : IsNoetherianRing (k ⊗[k₀] B₀) := Algebra.FiniteType.isNoetherianRing k (k ⊗[k₀] B₀)
  let : Algebra (k₁ ⊗[k₀] B₀) (k ⊗[k₀] B₀) :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k₀ k₁ k) (AlgHom.id k₀ B₀)).toRingHom.toAlgebra
  have : Module.Flat (k₁ ⊗[k₀] B₀) (k ⊗[k₀] B₀) := flat_tensor_sub_field fun _ => rfl
  exact isRegularLocalRing_of_flat_localization_map Q Q₁ hQ₁_def hQ_eq_map

private lemma isRegularLocalRing_baseChange_field_aux
    {k₀ T K₁ k B₀ : Type*} [Field k₀] [Field T] [Field K₁] [Field k]
    [Algebra k₀ T] [Algebra k₀ K₁] [Algebra T K₁] [IsScalarTower k₀ T K₁]
    [Algebra k₀ k] [Algebra K₁ k] [IsScalarTower k₀ K₁ k]
    [Algebra.IsSeparable T K₁]
    [CommRing B₀] [Algebra k₀ B₀] [Algebra.FiniteType k₀ B₀]
    (𝔭₀ : Ideal B₀) [𝔭₀.IsPrime] [IsRegularLocalRing (Localization.AtPrime 𝔭₀)]
    (t₁ : Finset T) (ht₁_indep : AlgebraicIndependent k₀ ((↑) : t₁ → T))
    (ht₁_gen : IntermediateField.adjoin k₀ (t₁ : Set T) = ⊤)
    (s₁ : Finset K₁) (hs₁_gen : IntermediateField.adjoin T (s₁ : Set K₁) = ⊤)
    (Q : Ideal (k ⊗[k₀] B₀)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := k) (B := B₀)).toRingHom = 𝔭₀)
    (g : Finset (k ⊗[k₀] B₀)) (hg_span : Ideal.span (g : Set (k ⊗[k₀] B₀)) = Q)
    (hg_mem : ∀ q ∈ g, q ∈ Set.range (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k₀ K₁ k) (AlgHom.id k₀ B₀))) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  classical
  let ι : K₁ ⊗[k₀] B₀ →ₐ[k₀] k ⊗[k₀] B₀ :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k₀ K₁ k) (AlgHom.id k₀ B₀)
  let Q₁ : Ideal (K₁ ⊗[k₀] B₀) := Q.comap ι.toRingHom
  have : Q₁.IsPrime := Ideal.IsPrime.comap ι.toRingHom
  have hQ₁_comap : Q₁.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := K₁)
      (B := B₀)).toRingHom = 𝔭₀ := by
    ext b
    rw [Ideal.mem_comap, Ideal.mem_comap, ← hQ, Ideal.mem_comap]
    have h1 : ι.toRingHom (Algebra.TensorProduct.includeRight (R := k₀) (A := K₁) (B := B₀) b) =
        Algebra.TensorProduct.includeRight (R := k₀) (A := k) (B := B₀) b := by
      change ι ((1 : K₁) ⊗ₜ[k₀] b) = (1 : k) ⊗ₜ[k₀] b
      dsimp only [ι]
      rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    change ι.toRingHom (Algebra.TensorProduct.includeRight (R := k₀) (A := K₁) (B := B₀) b) ∈ Q ↔
      Algebra.TensorProduct.includeRight (R := k₀) (A := k) (B := B₀) b ∈ Q
    rw [h1]
  have hReg₁ : IsRegularLocalRing (Localization.AtPrime Q₁) :=
    isRegularLocalRing_baseChange_tower_separable 𝔭₀ t₁ ht₁_indep ht₁_gen s₁ hs₁_gen Q₁ hQ₁_comap
  have hQ_eq_map : Q₁.map ι.toRingHom = Q := by
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr le_rfl
    · rw [← hg_span, Ideal.span_le]
      intro q hqg
      obtain ⟨y', hy'⟩ := hg_mem q hqg
      have hy'_mem : y' ∈ Q₁ := by
        rw [Ideal.mem_comap]
        change ι y' ∈ Q
        rw [hy', ← hg_span]
        exact Ideal.subset_span hqg
      rw [← hy']
      exact Ideal.mem_map_of_mem ι.toRingHom hy'_mem
  exact isRegularLocalRing_baseChange_sub_field Q Q₁ rfl hQ_eq_map

private lemma isRegularLocalRing_baseChange_field_of_separating
    {k₀ k B₀ : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    [CommRing B₀] [Algebra k₀ B₀] [Algebra.FiniteType k₀ B₀]
    (hfg : ∀ s : Finset k, ∃ t : Finset k, t ⊆ s ∧
      AlgebraicIndependent k₀ ((↑) : t → k) ∧
      ∀ x ∈ s, IsSeparable (IntermediateField.adjoin k₀ (t : Set k)) x)
    (𝔭₀ : Ideal B₀) [𝔭₀.IsPrime] [IsRegularLocalRing (Localization.AtPrime 𝔭₀)]
    (Q : Ideal (k ⊗[k₀] B₀)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := k) (B := B₀)).toRingHom = 𝔭₀) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  classical
  have : Algebra.FiniteType k (k ⊗[k₀] B₀) := inferInstance
  have : IsNoetherianRing (k ⊗[k₀] B₀) := Algebra.FiniteType.isNoetherianRing k (k ⊗[k₀] B₀)
  obtain ⟨g, hg_span⟩ := Q.fg_of_isNoetherianRing
  have hex_fin : ∀ x : k ⊗[k₀] B₀, ∃ s : Finset k,
      x ∈ Set.range (Algebra.TensorProduct.map
        (IntermediateField.adjoin k₀ (s : Set k)).val (AlgHom.id k₀ B₀)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨∅, 0, map_zero _⟩
    | tmul c b =>
      refine ⟨{c}, (⟨c, IntermediateField.subset_adjoin k₀ _ (by simp)⟩) ⊗ₜ[k₀] b, rfl⟩
    | add x₁ x₂ ih₁ ih₂ =>
      obtain ⟨s₁, y₁, hy₁⟩ := ih₁
      obtain ⟨s₂, y₂, hy₂⟩ := ih₂
      refine ⟨s₁ ∪ s₂, ?_⟩
      let K₁ := IntermediateField.adjoin k₀ (s₁ : Set k)
      let K₂ := IntermediateField.adjoin k₀ (s₂ : Set k)
      let K₁₂ := IntermediateField.adjoin k₀ ((s₁ ∪ s₂ : Finset k) : Set k)
      have h1 : K₁ ≤ K₁₂ := IntermediateField.adjoin.mono k₀ _ _ (by simp)
      have h2 : K₂ ≤ K₁₂ := IntermediateField.adjoin.mono k₀ _ _ (by simp)
      let i₁ : K₁ ⊗[k₀] B₀ →ₐ[k₀] K₁₂ ⊗[k₀] B₀ :=
        Algebra.TensorProduct.map (IntermediateField.inclusion h1) (AlgHom.id k₀ B₀)
      let i₂ : K₂ ⊗[k₀] B₀ →ₐ[k₀] K₁₂ ⊗[k₀] B₀ :=
        Algebra.TensorProduct.map (IntermediateField.inclusion h2) (AlgHom.id k₀ B₀)
      refine ⟨i₁ y₁ + i₂ y₂, ?_⟩
      rw [map_add]
      have hc₁ : (Algebra.TensorProduct.map K₁₂.val (AlgHom.id k₀ B₀)) (i₁ y₁) =
          (Algebra.TensorProduct.map K₁.val (AlgHom.id k₀ B₀)) y₁ := by
        change ((Algebra.TensorProduct.map K₁₂.val (AlgHom.id k₀ B₀)).comp i₁) y₁ = _
        congr 1; ext <;> rfl
      have hc₂ : (Algebra.TensorProduct.map K₁₂.val (AlgHom.id k₀ B₀)) (i₂ y₂) =
          (Algebra.TensorProduct.map K₂.val (AlgHom.id k₀ B₀)) y₂ := by
        change ((Algebra.TensorProduct.map K₁₂.val (AlgHom.id k₀ B₀)).comp i₂) y₂ = _
        congr 1; ext <;> rfl
      rw [hc₁, hc₂, hy₁, hy₂]
  choose sOf hsOf using hex_fin
  let s : Finset k := g.biUnion sOf
  obtain ⟨t, ht_sub, ht_indep, hs_sep⟩ := hfg s
  let T : IntermediateField k₀ k := IntermediateField.adjoin k₀ (t : Set k)
  let k₁ : IntermediateField k₀ k := IntermediateField.adjoin k₀ (s : Set k)
  have hT_le : T ≤ k₁ := IntermediateField.adjoin.mono k₀ _ _ (Finset.coe_subset.mpr ht_sub)
  let : Algebra T k₁ := (IntermediateField.inclusion hT_le).toRingHom.toAlgebra
  have : IsScalarTower k₀ T k₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower T k₁ k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let t₁ : Finset T := t.attach.image fun x =>
    ⟨x.1, IntermediateField.subset_adjoin k₀ (t : Set k) x.2⟩
  have ht₁_indep : AlgebraicIndependent k₀ ((↑) : t₁ → T) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    let eT : t₁ ≃ t :=
      Equiv.ofBijective
        (fun x => ⟨(x.1 : k), by
          obtain ⟨y, _, hyx⟩ := Finset.mem_image.mp x.2
          have : (x.1 : k) = y.1 := (congrArg Subtype.val hyx).symm
          rw [this]; exact y.2⟩)
        ⟨fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : t => z.1) h)),
         fun y => ⟨⟨⟨y.1, IntermediateField.subset_adjoin k₀ (t : Set k) y.2⟩,
           Finset.mem_image.mpr ⟨y, Finset.mem_attach _ _, rfl⟩⟩, Subtype.ext rfl⟩⟩
    have hP_k : MvPolynomial.aeval ((↑) : t → k) (MvPolynomial.rename eT P) = 0 := by
      rw [MvPolynomial.aeval_rename]
      have hcomp : ((↑) : t → k) ∘ eT = fun x : t₁ => ((x.1 : T) : k) := rfl
      rw [hcomp]
      have h1 := congrArg (IsScalarTower.toAlgHom k₀ T k) hP
      rw [map_zero, mvPoly_aeval_algHom_apply (IsScalarTower.toAlgHom k₀ T k)] at h1
      exact h1
    have hren0 : MvPolynomial.rename eT P = 0 :=
      (algebraicIndependent_iff_injective_aeval.mp ht_indep) (by rw [hP_k, map_zero])
    exact MvPolynomial.rename_injective eT eT.injective (by simpa using hren0)
  have ht₁_gen : IntermediateField.adjoin k₀ (t₁ : Set T) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    let S : IntermediateField k₀ k :=
      { carrier := { y : k | ∃ z : IntermediateField.adjoin k₀ (t₁ : Set T), (z.1 : k) = y }
        mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, rfl⟩
        one_mem' := ⟨1, rfl⟩
        add_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ + z₂, rfl⟩
        zero_mem' := ⟨0, rfl⟩
        inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, rfl⟩
        algebraMap_mem' := fun c => ⟨algebraMap k₀ _ c, rfl⟩ }
    have hle : T ≤ S := IntermediateField.adjoin_le_iff.mpr fun y hy => by
      have hy_t₁ : (⟨y, IntermediateField.subset_adjoin k₀ (t : Set k) hy⟩ : T) ∈ t₁ :=
        Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
      exact ⟨⟨_, IntermediateField.subset_adjoin k₀ (t₁ : Set T) hy_t₁⟩, rfl⟩
    obtain ⟨z, hz⟩ := hle hx
    have hzx : z.1 = ⟨x, hx⟩ := Subtype.ext hz
    rw [← hzx]; exact z.2
  let s₁ : Finset k₁ := s.attach.image fun x =>
    ⟨x.1, IntermediateField.subset_adjoin k₀ (s : Set k) x.2⟩
  have hs₁_gen : IntermediateField.adjoin T (s₁ : Set k₁) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    let S : IntermediateField k₀ k :=
      { carrier := { y : k | ∃ z : IntermediateField.adjoin T (s₁ : Set k₁), (z.1 : k) = y }
        mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, rfl⟩
        one_mem' := ⟨1, rfl⟩
        add_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ + z₂, rfl⟩
        zero_mem' := ⟨0, rfl⟩
        inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, rfl⟩
        algebraMap_mem' := fun c => ⟨algebraMap k₀ _ c, rfl⟩ }
    have hle : k₁ ≤ S := IntermediateField.adjoin_le_iff.mpr fun y hy => by
      have hy_s₁ : (⟨y, IntermediateField.subset_adjoin k₀ (s : Set k) hy⟩ : k₁) ∈ s₁ :=
        Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
      exact ⟨⟨_, IntermediateField.subset_adjoin T (s₁ : Set k₁) hy_s₁⟩, rfl⟩
    obtain ⟨z, hz⟩ := hle hx
    have hzx : z.1 = ⟨x, hx⟩ := Subtype.ext hz
    rw [← hzx]; exact z.2
  have hsep_Tk₁ : Algebra.IsSeparable T k₁ := by
    have hgen_sep : ∀ y ∈ (s₁ : Set k₁), IsSeparable T y := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hx_sep : IsSeparable T x.1 := hs_sep x.1 x.2
      have hmin_eq : minpoly T (⟨x.1, IntermediateField.subset_adjoin k₀ (s : Set k) x.2⟩ : k₁) =
          minpoly T x.1 :=
        (minpoly.algHom_eq (IsScalarTower.toAlgHom T k₁ k) (IsScalarTower.toAlgHom T k₁ k).injective _).symm
      change (minpoly T (⟨x.1, IntermediateField.subset_adjoin k₀ (s : Set k) x.2⟩ : k₁)).Separable
      rw [hmin_eq]
      exact hx_sep
    have h1 : Algebra.IsSeparable T (IntermediateField.adjoin T (s₁ : Set k₁)) :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable T k₁).mpr hgen_sep
    let eTop : k₁ ≃ₐ[T] IntermediateField.adjoin T (s₁ : Set k₁) :=
      IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hs₁_gen.symm)
    exact Algebra.IsSeparable.of_algHom T _ eTop.toAlgHom
  have hg_mem : ∀ q ∈ g, q ∈ Set.range (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k₀ k₁ k) (AlgHom.id k₀ B₀)) := by
    intro q hqg
    obtain ⟨y, hy⟩ := hsOf q
    have hle : IntermediateField.adjoin k₀ ((sOf q : Finset k) : Set k) ≤ k₁ :=
      IntermediateField.adjoin.mono k₀ _ _ (by
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, hqg, hx⟩))
    refine ⟨Algebra.TensorProduct.map (IntermediateField.inclusion hle) (AlgHom.id k₀ B₀) y, ?_⟩
    refine Eq.trans ?_ hy
    change ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom k₀ k₁ k) (AlgHom.id k₀ B₀)).comp
      (Algebra.TensorProduct.map (IntermediateField.inclusion hle) (AlgHom.id k₀ B₀))) y = _
    congr 1; ext <;> rfl
  exact isRegularLocalRing_baseChange_field_aux (T := T) (K₁ := k₁) 𝔭₀
    t₁ ht₁_indep ht₁_gen s₁ hs₁_gen Q hQ g hg_span hg_mem

private lemma exists_minimal_pow_span
    {k₀ : Type*} [Field k₀] (p : ℕ) [Fact p.Prime] [CharP k₀ p]
    (U : Finset k₀) :
    ∃ E : Finset k₀,
      (∀ a ∈ U, ∃ c : E → k₀, ∑ e : E, (c e) ^ p * e.1 = a) ∧
      (∀ c : E → k₀, ∑ e : E, (c e) ^ p * e.1 = 0 → ∀ e : E, c e = 0) := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ E : Finset k₀, E.card = m ∧ ∀ a ∈ U, ∃ c : E → k₀, ∑ e : E, (c e) ^ p * e.1 = a
  have hex : ∃ m, P m := by
    refine ⟨U.card, U, rfl, fun a ha => ?_⟩
    refine ⟨fun e => if e.1 = a then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro e _ hea
      have hne : e.1 ≠ a := fun h => hea (Subtype.ext h)
      dsimp only
      rw [if_neg hne, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let m₀ := Nat.find hex
  obtain ⟨E, hE_card, hE_span⟩ := Nat.find_spec hex
  refine ⟨E, hE_span, ?_⟩
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨e₀, he₀⟩ := hne
  let E' : Finset k₀ := E.erase e₀.1
  have hE'_card : E'.card < m₀ := by
    dsimp only [m₀]
    rw [← hE_card]
    exact Finset.card_erase_lt_of_mem e₀.2
  have hneg_pow : ∀ x : k₀, -(x ^ p) = (-x) ^ p := fun x => by
    have h1 := (frobenius k₀ p).map_neg x
    simpa [frobenius_def] using h1.symm
  have hsum_er : ∀ (g : E → k₀),
      ∑ e ∈ Finset.univ.erase e₀, g e = ∑ e : E', g ⟨e.1, Finset.mem_of_mem_erase e.2⟩ := by
    intro g
    refine Finset.sum_bij
      (fun (e : E) (he : e ∈ Finset.univ.erase e₀) =>
        (⟨e.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩⟩ : E'))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => Subtype.ext (congrArg (fun z : E' => z.1) h))
      (fun b _ => ⟨⟨b.1, Finset.mem_of_mem_erase b.2⟩,
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  have he₀_repr : e₀.1 = ∑ e : E', (-(c ⟨e.1, Finset.mem_of_mem_erase e.2⟩) / c e₀) ^ p * e.1 := by
    have hsplit : (c e₀) ^ p * e₀.1 +
        ∑ e ∈ Finset.univ.erase e₀, (c e) ^ p * e.1 = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun e : E => (c e) ^ p * e.1) (Finset.mem_univ e₀)
      exact h1.trans hc
    have hmul : (c e₀) ^ p * e₀.1 = -(∑ e ∈ Finset.univ.erase e₀, (c e) ^ p * e.1) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hc0p : (c e₀) ^ p ≠ 0 := pow_ne_zero p he₀
    have heq1 : e₀.1 = ∑ e ∈ Finset.univ.erase e₀,
        (-(c e) / c e₀) ^ p * e.1 := by
      apply mul_left_cancel₀ hc0p
      rw [hmul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [div_pow, ← hneg_pow, neg_div, neg_mul, mul_neg, ← mul_assoc, mul_div_cancel₀ _ hc0p]
    exact heq1.trans (hsum_er fun e => (-(c e) / c e₀) ^ p * e.1)
  have hE'_span : ∀ a ∈ U, ∃ d : E' → k₀, ∑ e : E', (d e) ^ p * e.1 = a := by
    intro a ha
    obtain ⟨f, hf⟩ := hE_span a ha
    let d : E' → k₀ := fun e =>
      f ⟨e.1, Finset.mem_of_mem_erase e.2⟩ +
        f e₀ * (-(c ⟨e.1, Finset.mem_of_mem_erase e.2⟩) / c e₀)
    refine ⟨d, ?_⟩
    have hf_split : ∑ e : E, (f e) ^ p * e.1 =
        (f e₀) ^ p * e₀.1 + ∑ e : E', (f ⟨e.1, Finset.mem_of_mem_erase e.2⟩) ^ p * e.1 := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun e : E => (f e) ^ p * e.1) (Finset.mem_univ e₀)).symm
      exact h1.trans (congrArg ((f e₀) ^ p * e₀.1 + ·) (hsum_er fun e => (f e) ^ p * e.1))
    have hstep : (f e₀) ^ p * e₀.1 =
        ∑ e : E', (f e₀) ^ p * ((-(c ⟨e.1, Finset.mem_of_mem_erase e.2⟩) / c e₀) ^ p * e.1) := by
      rw [← Finset.mul_sum]
      exact congrArg ((f e₀) ^ p * ·) he₀_repr
    rw [← hf, hf_split, hstep, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [d]
    have hadd : (f ⟨e.1, Finset.mem_of_mem_erase e.2⟩ +
        f e₀ * (-(c ⟨e.1, Finset.mem_of_mem_erase e.2⟩) / c e₀)) ^ p =
        (f ⟨e.1, Finset.mem_of_mem_erase e.2⟩) ^ p +
        (f e₀) ^ p * (-(c ⟨e.1, Finset.mem_of_mem_erase e.2⟩) / c e₀) ^ p := by
      have h1 := (frobenius k₀ p).map_add (f ⟨e.1, Finset.mem_of_mem_erase e.2⟩)
        (f e₀ * (-(c ⟨e.1, Finset.mem_of_mem_erase e.2⟩) / c e₀))
      simpa [frobenius_def, mul_pow] using h1
    rw [hadd]
    ring
  exact Nat.find_min hex hE'_card ⟨E', rfl, hE'_span⟩

private lemma exists_separating_trBasis_of_macLane
    {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    (p : ℕ) [Fact p.Prime] [CharP k₀ p] [CharP k p]
    (hML : ∀ (r : ℕ) (e : Fin r → k₀) (z : Fin r → k),
      (∑ i, (z i) ^ p * algebraMap k₀ k (e i) = 0) →
      (∃ i, z i ≠ 0) →
      ∃ c : Fin r → k₀, (∃ i, c i ≠ 0) ∧ ∑ i, (c i) ^ p * e i = 0) :
    ∀ (n : ℕ) (s : Finset k), s.card ≤ n →
      ∃ t : Finset k, t ⊆ s ∧
        AlgebraicIndependent k₀ ((↑) : t → k) ∧
        ∀ x ∈ s, IsSeparable (IntermediateField.adjoin k₀ (t : Set k)) x := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hcard
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hs0
    refine ⟨∅, Finset.Subset.refl _, ?_, fun _ hx => (Finset.notMem_empty _ hx).elim⟩
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    have hP_C : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      have hm0 : m = 0 := by ext i; exact (Finset.notMem_empty _ i.2).elim
      rw [hm0, MvPolynomial.coeff_C, if_pos rfl]
    rw [hP_C, MvPolynomial.aeval_C] at hP
    have hc0 : P.coeff 0 = 0 := (algebraMap k₀ k).injective (by simpa using hP)
    rw [hP_C, hc0, map_zero]
  | succ n ih =>
    intro s hcard
    by_cases hindep : AlgebraicIndependent k₀ ((↑) : s → k)
    · refine ⟨s, Finset.Subset.refl _, hindep, fun x hx => ?_⟩
      have hxT : x ∈ IntermediateField.adjoin k₀ (s : Set k) :=
        IntermediateField.subset_adjoin k₀ (s : Set k) hx
      simpa using (isSeparable_algebraMap (F := IntermediateField.adjoin k₀ (s : Set k)) (K := k) ⟨x, hxT⟩)
    · rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hindep
      push Not at hindep
      let DProp : ℕ → Prop := fun d =>
        ∃ P : MvPolynomial s k₀, P ≠ 0 ∧ MvPolynomial.aeval ((↑) : s → k) P = 0 ∧ P.totalDegree = d
      have hexD : ∃ d, DProp d := by
        obtain ⟨P, hP_ev, hP0⟩ := hindep
        exact ⟨P.totalDegree, P, hP0, hP_ev, rfl⟩
      let d₀ := Nat.find hexD
      obtain ⟨P, hP0, hP_ev, hP_deg⟩ := Nat.find_spec hexD
      have hP_deg_pos : 0 < P.totalDegree := by
        by_contra h0
        have hd0 : P.totalDegree = 0 := by omega
        have hPC : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
        rw [hPC, MvPolynomial.aeval_C] at hP_ev
        have hc0 : P.coeff 0 = 0 := (algebraMap k₀ k).injective (by simpa using hP_ev)
        exact hP0 (by rw [hPC, hc0, map_zero])
      have hex_pderiv : ∃ i₀ : s, MvPolynomial.pderiv i₀ P ≠ 0 := by
        by_contra hall
        push Not at hall
        have hdvd_all : ∀ m ∈ P.support, ∀ i : s, p ∣ m i := by
          intro m hm i
          by_cases hmi : m i = 0
          · rw [hmi]; exact dvd_zero p
          · have hcoeff0 : (MvPolynomial.pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by
              rw [hall i, MvPolynomial.coeff_zero]
            have hcoeff_eq : (MvPolynomial.pderiv i P).coeff (m - Finsupp.single i 1) =
                P.coeff m * (m i : k₀) := by
              conv_lhs => rw [P.as_sum]
              rw [map_sum, MvPolynomial.coeff_sum]
              rw [Finset.sum_eq_single m]
              · rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
              · intro m' _ hm'm
                rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial]
                split_ifs with heq
                · by_cases hm'i : m' i = 0
                  · rw [hm'i, Nat.cast_zero, mul_zero]
                  · exfalso
                    apply hm'm
                    ext j
                    have h1 : (m' - Finsupp.single i (1 : ℕ)) j = (m - Finsupp.single i (1 : ℕ)) j :=
                      congrArg (fun f : s →₀ ℕ => f j) heq
                    by_cases hji : j = i
                    · subst hji
                      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h1
                      omega
                    · simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji] using h1
                · rfl
              · intro hm'; exact (hm' hm).elim
            -- Clean direct computation of pderiv coeff at m - single i 1:
            rw [hcoeff_eq] at hcoeff0
            have hPm0 : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
            have hmi0 : (m i : k₀) = 0 := (mul_eq_zero.mp hcoeff0).resolve_left hPm0
            exact (CharP.cast_eq_zero_iff k₀ p (m i)).mp hmi0
        let qm : (s →₀ ℕ) → (s →₀ ℕ) := fun m => m.mapRange (· / p) (Nat.zero_div p)
        have hqm_eq : ∀ m ∈ P.support, ∀ i : s, m i = p * qm m i := by
          intro m hm i
          change m i = p * (m i / p)
          exact (Nat.mul_div_cancel' (hdvd_all m hm i)).symm
        let U : Finset k₀ := P.support.image P.coeff
        obtain ⟨E, hE_span, hE_indep⟩ := exists_minimal_pow_span p U
        choose cOf hcOf using fun m (hm : m ∈ P.support) =>
          hE_span (P.coeff m) (Finset.mem_image_of_mem P.coeff hm)
        let QOf : E → MvPolynomial s k₀ := fun e =>
          ∑ m ∈ P.support.attach, MvPolynomial.monomial (qm m.1) (cOf m.1 m.2 e)
        have hsum_zero : ∑ e : E, (MvPolynomial.aeval ((↑) : s → k) (QOf e)) ^ p *
            algebraMap k₀ k e.1 = 0 := by
          have h1 : MvPolynomial.aeval ((↑) : s → k) P =
              ∑ e : E, (MvPolynomial.aeval ((↑) : s → k) (QOf e)) ^ p * algebraMap k₀ k e.1 := by
            conv_lhs => rw [P.as_sum, map_sum, ← Finset.sum_attach P.support]
            have hQe_pow : ∀ e : E, (MvPolynomial.aeval ((↑) : s → k) (QOf e)) ^ p =
                ∑ m ∈ P.support.attach,
                  (algebraMap k₀ k (cOf m.1 m.2 e)) ^ p *
                    (m.1.prod fun i k' => (i : k) ^ k') := by
              intro e
              dsimp only [QOf]
              rw [map_sum]
              have hfrob : (∑ m ∈ P.support.attach,
                  MvPolynomial.aeval ((↑) : s → k) (MvPolynomial.monomial (qm m.1) (cOf m.1 m.2 e))) ^ p =
                  ∑ m ∈ P.support.attach,
                    (MvPolynomial.aeval ((↑) : s → k) (MvPolynomial.monomial (qm m.1) (cOf m.1 m.2 e))) ^ p := by
                have h := map_sum (frobenius k p)
                  (fun m : { m // m ∈ P.support } =>
                    MvPolynomial.aeval ((↑) : s → k) (MvPolynomial.monomial (qm m.1) (cOf m.1 m.2 e)))
                  P.support.attach
                simpa only [frobenius_def] using h
              rw [hfrob]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [MvPolynomial.aeval_monomial, mul_pow]
              congr 1
              rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
              have hsupp : (qm m.1).support = m.1.support := by
                ext i
                simp only [Finsupp.mem_support_iff, ne_eq]
                have hmul := hqm_eq m.1 m.2 i
                constructor
                · intro hne h0; rw [h0] at hmul; exact hne (by
                    have := (mul_eq_zero.mp hmul.symm).resolve_left (Fact.out : p.Prime).ne_zero
                    exact this)
                · intro hne h0; rw [h0, mul_zero] at hmul; exact hne hmul
              rw [hsupp]
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [← pow_mul, mul_comm, ← hqm_eq m.1 m.2 i]
            simp_rw [hQe_pow, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [MvPolynomial.aeval_monomial, ← hcOf m.1 m.2, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [map_mul, map_pow]
            ring
          rw [← h1, hP_ev]
        have hQ_ev_zero : ∀ e : E, MvPolynomial.aeval ((↑) : s → k) (QOf e) = 0 := by
          by_contra hne
          push Not at hne
          let eEquiv : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
          have hsum_fin : ∑ i : Fin E.card,
              (MvPolynomial.aeval ((↑) : s → k) (QOf (eEquiv i))) ^ p *
                algebraMap k₀ k (eEquiv i).1 = 0 := by
            rw [← hsum_zero]
            exact Equiv.sum_comp eEquiv (fun e => (MvPolynomial.aeval ((↑) : s → k) (QOf e)) ^ p *
              algebraMap k₀ k e.1)
          obtain ⟨e₀, he₀⟩ := hne
          obtain ⟨c, ⟨i₀, hi₀⟩, hc⟩ := hML E.card (fun i => (eEquiv i).1)
            (fun i => MvPolynomial.aeval ((↑) : s → k) (QOf (eEquiv i)))
            hsum_fin ⟨eEquiv.symm e₀, by simpa using he₀⟩
          have hcE : ∑ e : E, (c (eEquiv.symm e)) ^ p * e.1 = 0 := by
            rw [← hc]
            simpa using (Equiv.sum_comp eEquiv (fun e => (c (eEquiv.symm e)) ^ p * e.1)).symm
          have hall0 := hE_indep (fun e => c (eEquiv.symm e)) hcE (eEquiv i₀)
          simp at hall0
          exact hi₀ hall0
        obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hP0)
        have hex_e₀ : ∃ e₀ : E, cOf m₀ hm₀ e₀ ≠ 0 := by
          by_contra hall0
          push Not at hall0
          have h0 : P.coeff m₀ = 0 := by
            rw [← hcOf m₀ hm₀]
            exact Finset.sum_eq_zero fun e _ => by rw [hall0 e, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
          exact (MvPolynomial.mem_support_iff.mp hm₀) h0
        obtain ⟨e₀, he₀⟩ := hex_e₀
        have hQe₀_ne0 : QOf e₀ ≠ 0 := by
          intro h0
          have hcoeff0 : (QOf e₀).coeff (qm m₀) = 0 := by rw [h0, MvPolynomial.coeff_zero]
          dsimp only [QOf] at hcoeff0
          rw [MvPolynomial.coeff_sum] at hcoeff0
          rw [Finset.sum_eq_single ⟨m₀, hm₀⟩] at hcoeff0
          · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hcoeff0
            exact he₀ hcoeff0
          · intro m _ hmne
            rw [MvPolynomial.coeff_monomial, if_neg]
            intro hqeq
            apply hmne
            apply Subtype.ext
            ext i
            rw [hqm_eq m.1 m.2 i, hqm_eq m₀ hm₀ i, hqeq]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        have hQe₀_deg : (QOf e₀).totalDegree < d₀ := by
          dsimp only [d₀]
          rw [← hP_deg]
          have hle_mul : p * (QOf e₀).totalDegree ≤ P.totalDegree := by
            by_cases hemp : (QOf e₀).support = ∅
            · simp [MvPolynomial.totalDegree, hemp]
            · obtain ⟨q, hq, hqmax⟩ := Finset.exists_mem_eq_sup (QOf e₀).support
                (Finset.nonempty_iff_ne_empty.mpr hemp) (fun d : s →₀ ℕ => d.sum fun _ k => k)
              rw [MvPolynomial.totalDegree, hqmax]
              have hq_mem : ∃ m ∈ P.support, qm m = q := by
                have hcoeff : (QOf e₀).coeff q ≠ 0 := MvPolynomial.mem_support_iff.mp hq
                dsimp only [QOf] at hcoeff
                rw [MvPolynomial.coeff_sum] at hcoeff
                obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
                rw [MvPolynomial.coeff_monomial] at hm
                split_ifs at hm with hqm'
                · exact ⟨m.1, m.2, hqm'⟩
                · exact (hm rfl).elim
              obtain ⟨m, hm, rfl⟩ := hq_mem
              have hsum_deg : p * (qm m).sum (fun _ k => k) = m.sum (fun _ k => k) := by
                rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
                have hsupp : (qm m).support = m.support := by
                  ext i
                  simp only [Finsupp.mem_support_iff, ne_eq]
                  have hmul := hqm_eq m hm i
                  constructor
                  · intro hne h0; rw [h0] at hmul; exact hne
                      ((mul_eq_zero.mp hmul.symm).resolve_left (Fact.out : p.Prime).ne_zero)
                  · intro hne h0; rw [h0, mul_zero] at hmul; exact hne hmul
                rw [hsupp]
                exact Finset.sum_congr rfl fun i _ => (hqm_eq m hm i).symm
              rw [hsum_deg]
              exact Finset.le_sup (f := fun d : s →₀ ℕ => d.sum fun _ k => k) hm
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          have h2d : 2 * (QOf e₀).totalDegree ≤ p * (QOf e₀).totalDegree :=
            Nat.mul_le_mul_right _ hp2
          omega
        exact Nat.find_min hexD hQe₀_deg ⟨QOf e₀, hQe₀_ne0, hQ_ev_zero e₀, rfl⟩
      obtain ⟨i₀, hi₀⟩ := hex_pderiv
      have hpderiv_deg : (MvPolynomial.pderiv i₀ P).totalDegree < d₀ := by
        dsimp only [d₀]
        rw [← hP_deg]
        have hlt_all : ∀ q ∈ (MvPolynomial.pderiv i₀ P).support,
            q.sum (fun _ k => k) < P.totalDegree := by
          intro q hq
          have hcoeff : (MvPolynomial.pderiv i₀ P).coeff q ≠ 0 := MvPolynomial.mem_support_iff.mp hq
          conv_lhs at hcoeff => rw [P.as_sum]
          rw [map_sum, MvPolynomial.coeff_sum] at hcoeff
          obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
          rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial] at hmne
          split_ifs at hmne with hq_eq
          · subst hq_eq
            have hmi_pos : 0 < m i₀ := by
              by_contra h0
              have hmi0 : m i₀ = 0 := by omega
              rw [hmi0, Nat.cast_zero, mul_zero] at hmne
              exact hmne rfl
            have hsum_lt : (m - Finsupp.single i₀ 1).sum (fun _ k => k) < m.sum (fun _ k => k) := by
              have hadd : (m - Finsupp.single i₀ 1) + Finsupp.single i₀ 1 = m := by
                ext j
                by_cases hji : j = i₀
                · subst hji; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
                · simp [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji]
              have h1 : ((m - Finsupp.single i₀ 1) + Finsupp.single i₀ 1).sum (fun _ k => k) =
                  (m - Finsupp.single i₀ 1).sum (fun _ k => k) + (Finsupp.single i₀ 1).sum (fun _ k => k) :=
                Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
              rw [hadd, Finsupp.sum_single_index rfl] at h1
              omega
            exact lt_of_lt_of_le hsum_lt (Finset.le_sup (f := fun d : s →₀ ℕ => d.sum fun _ k => k) hm)
          · exact (hmne rfl).elim
        rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hP_deg_pos]
        exact hlt_all
      have hpderiv_ev : MvPolynomial.aeval ((↑) : s → k) (MvPolynomial.pderiv i₀ P) ≠ 0 := fun h0 =>
        Nat.find_min hexD hpderiv_deg ⟨MvPolynomial.pderiv i₀ P, hi₀, h0, rfl⟩
      let s' : Finset k := s.erase i₀.1
      have hs'_card : s'.card ≤ n := by
        have h1 : s'.card + 1 = s.card := Finset.card_erase_add_one i₀.2
        omega
      let K' : IntermediateField k₀ k := IntermediateField.adjoin k₀ (s' : Set k)
      let evToPoly : MvPolynomial s k₀ →ₐ[k₀] K'[X] :=
        MvPolynomial.aeval fun j : s =>
          if h : j = i₀ then Polynomial.X
          else Polynomial.C ⟨j.1, IntermediateField.subset_adjoin k₀ (s' : Set k)
            (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hval => h (Subtype.ext hval), j.2⟩))⟩
      let f : K'[X] := evToPoly P
      have hf_ev_all : ∀ Q : MvPolynomial s k₀,
          Polynomial.aeval i₀.1 (evToPoly Q) = MvPolynomial.aeval ((↑) : s → k) Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp [evToPoly]
        | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        | mul_X p₁ j h₁ =>
          rw [map_mul, map_mul, map_mul, h₁]
          congr 1
          dsimp only [evToPoly]
          rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          split_ifs with h
          · subst h; simp
          · simp
      have hf_ev : Polynomial.aeval i₀.1 f = MvPolynomial.aeval ((↑) : s → k) P := hf_ev_all P
      have hf_deriv_ev : Polynomial.aeval i₀.1 (Polynomial.derivative f) =
          MvPolynomial.aeval ((↑) : s → k) (MvPolynomial.pderiv i₀ P) := by
        have hderiv_comm : ∀ Q : MvPolynomial s k₀,
            Polynomial.derivative (evToPoly Q) = evToPoly (MvPolynomial.pderiv i₀ Q) := by
          intro Q
          induction Q using MvPolynomial.induction_on with
          | C c => simp [evToPoly]
          | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
          | mul_X q₁ j h₁ =>
            rw [map_mul, Polynomial.derivative_mul, h₁, Derivation.leibniz, map_add,
              smul_eq_mul, smul_eq_mul, map_mul, map_mul]
            by_cases h : j = i₀
            · subst h
              rw [MvPolynomial.pderiv_X_self]
              dsimp only [evToPoly]
              rw [MvPolynomial.aeval_X, dif_pos rfl, Polynomial.derivative_X, map_one]
              ring
            · rw [MvPolynomial.pderiv_X_of_ne h]
              dsimp only [evToPoly]
              rw [MvPolynomial.aeval_X, dif_neg h, Polynomial.derivative_C, map_zero]
              ring
        dsimp only [f]
        rw [hderiv_comm P]
        exact hf_ev_all (MvPolynomial.pderiv i₀ P)
      have hf_zero : Polynomial.aeval i₀.1 f = 0 := hf_ev.trans hP_ev
      have hf_deriv_ne : Polynomial.aeval i₀.1 (Polynomial.derivative f) ≠ 0 := by
        rw [hf_deriv_ev]; exact hpderiv_ev
      have hf_ne0 : f ≠ 0 := fun h0 => by
        rw [h0, Polynomial.derivative_zero, map_zero] at hf_deriv_ne
        exact hf_deriv_ne rfl
      have hi₀_int : IsIntegral K' i₀.1 := IsAlgebraic.isIntegral ⟨f, hf_ne0, hf_zero⟩
      have hi₀_sep_K' : IsSeparable K' i₀.1 := by
        obtain ⟨r, hr⟩ := minpoly.dvd K' i₀.1 hf_zero
        have hd_ne : Polynomial.derivative (minpoly K' i₀.1) ≠ 0 := by
          intro h0
          have h1 : Polynomial.derivative f = minpoly K' i₀.1 * Polynomial.derivative r := by
            rw [hr, Polynomial.derivative_mul, h0, zero_mul, zero_add]
          rw [h1, map_mul, minpoly.aeval, zero_mul] at hf_deriv_ne
          exact hf_deriv_ne rfl
        exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hi₀_int)).mpr hd_ne
      obtain ⟨t, ht_sub, ht_indep, hs'_sep⟩ := ih s' hs'_card
      let T : IntermediateField k₀ k := IntermediateField.adjoin k₀ (t : Set k)
      have hT_le_K' : T ≤ K' := IntermediateField.adjoin.mono k₀ _ _ (Finset.coe_subset.mpr ht_sub)
      let : Algebra T K' := (IntermediateField.inclusion hT_le_K').toRingHom.toAlgebra
      have : IsScalarTower T K' k := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hK'_sep_T : Algebra.IsSeparable T K' := by
        let s'₁ : Finset K' := s'.attach.image fun x =>
          ⟨x.1, IntermediateField.subset_adjoin k₀ (s' : Set k) x.2⟩
        have hs'₁_gen : IntermediateField.adjoin T (s'₁ : Set K') = ⊤ := by
          rw [eq_top_iff]
          rintro ⟨x, hx⟩ _
          let S : IntermediateField k₀ k :=
            { carrier := { y : k | ∃ z : IntermediateField.adjoin T (s'₁ : Set K'), (z.1 : k) = y }
              mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, rfl⟩
              one_mem' := ⟨1, rfl⟩
              add_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ + z₂, rfl⟩
              zero_mem' := ⟨0, rfl⟩
              inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, rfl⟩
              algebraMap_mem' := fun c => ⟨algebraMap k₀ _ c, rfl⟩ }
          have hle : K' ≤ S := IntermediateField.adjoin_le_iff.mpr fun y hy => by
            have hy_s'₁ : (⟨y, IntermediateField.subset_adjoin k₀ (s' : Set k) hy⟩ : K') ∈ s'₁ :=
              Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
            exact ⟨⟨_, IntermediateField.subset_adjoin T (s'₁ : Set K') hy_s'₁⟩, rfl⟩
          obtain ⟨z, hz⟩ := hle hx
          have hzx : z.1 = ⟨x, hx⟩ := Subtype.ext hz
          rw [← hzx]; exact z.2
        have hgen_sep : ∀ y ∈ (s'₁ : Set K'), IsSeparable T y := by
          intro y hy
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          have hmin : minpoly T (⟨x.1, IntermediateField.subset_adjoin k₀ (s' : Set k) x.2⟩ : K') =
              minpoly T x.1 :=
            (minpoly.algHom_eq (IsScalarTower.toAlgHom T K' k) (IsScalarTower.toAlgHom T K' k).injective _).symm
          change (minpoly T _).Separable
          rw [hmin]
          exact hs'_sep x.1 x.2
        have h1 := (IntermediateField.isSeparable_adjoin_iff_isSeparable T K').mpr hgen_sep
        let eTop : K' ≃ₐ[T] IntermediateField.adjoin T (s'₁ : Set K') :=
          IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hs'₁_gen.symm)
        exact Algebra.IsSeparable.of_algHom T _ eTop.toAlgHom
      have hi₀_sep_T : IsSeparable T i₀.1 := by
        let L : IntermediateField K' k := IntermediateField.adjoin K' ({i₀.1} : Set k)
        let : Algebra T L := ((algebraMap K' L).comp (algebraMap T K')).toAlgebra
        have : IsScalarTower T K' L := IsScalarTower.of_algebraMap_eq fun _ => rfl
        have : IsScalarTower T L k := IsScalarTower.of_algebraMap_eq fun _ => rfl
        have : Algebra.IsSeparable K' L :=
          (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K' k).mpr hi₀_sep_K'
        have : Algebra.IsSeparable T L := Algebra.IsSeparable.trans T K' L
        have hsepL : IsSeparable T (⟨i₀.1, IntermediateField.subset_adjoin K' _ (Set.mem_singleton i₀.1)⟩ : L) :=
          Algebra.IsSeparable.isSeparable T _
        have hmin : minpoly T (⟨i₀.1, IntermediateField.subset_adjoin K' _ (Set.mem_singleton i₀.1)⟩ : L) =
            minpoly T i₀.1 :=
          (minpoly.algHom_eq (IsScalarTower.toAlgHom T L k) (IsScalarTower.toAlgHom T L k).injective _).symm
        change (minpoly T i₀.1).Separable
        rw [← hmin]
        exact hsepL
      refine ⟨t, ht_sub.trans (Finset.erase_subset i₀.1 s), ht_indep, fun x hx => ?_⟩
      by_cases hxi : x = i₀.1
      · subst hxi; exact hi₀_sep_T
      · exact hs'_sep x (Finset.mem_erase.mpr ⟨hxi, hx⟩)

private lemma exists_separating_trBasis_of_charZero
    {k₀ k : Type*} [Field k₀] [CharZero k₀] [Field k] [Algebra k₀ k]
    (s : Finset k) :
    ∃ t : Finset k, t ⊆ s ∧
      AlgebraicIndependent k₀ ((↑) : t → k) ∧
      ∀ x ∈ s, IsSeparable (IntermediateField.adjoin k₀ (t : Set k)) x := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ t : Finset k, t ⊆ s ∧ t.card = m ∧ AlgebraicIndependent k₀ ((↑) : t → k)
  have hbdd : ∀ m, P m → m ≤ s.card := by
    rintro m ⟨t, ht_sub, rfl, _⟩
    exact Finset.card_le_card ht_sub
  have hex_max : ∃ t : Finset k, t ⊆ s ∧ AlgebraicIndependent k₀ ((↑) : t → k) ∧
      ∀ t' : Finset k, t' ⊆ s → AlgebraicIndependent k₀ ((↑) : t' → k) → t'.card ≤ t.card := by
    let good : Finset (Finset k) := s.powerset.filter fun t => AlgebraicIndependent k₀ ((↑) : t → k)
    have hgood_ne : good.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset s), ?_⟩⟩
      rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
      intro Q hQ
      have hQC : Q = MvPolynomial.C (Q.coeff 0) := by
        ext m; have hm0 : m = 0 := by ext i; exact (Finset.notMem_empty _ i.2).elim
        rw [hm0, MvPolynomial.coeff_C, if_pos rfl]
      rw [hQC, MvPolynomial.aeval_C] at hQ
      have hc0 : Q.coeff 0 = 0 := (algebraMap k₀ k).injective (by simpa using hQ)
      rw [hQC, hc0, map_zero]
    obtain ⟨t, ht_mem, ht_max⟩ := Finset.exists_max_image good Finset.card hgood_ne
    obtain ⟨ht_sub, ht_indep⟩ := Finset.mem_filter.mp ht_mem
    refine ⟨t, Finset.mem_powerset.mp ht_sub, ht_indep, fun t' ht'_sub ht'_indep =>
      ht_max t' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht'_sub, ht'_indep⟩)⟩
  obtain ⟨t, ht_sub, ht_indep, ht_max⟩ := hex_max
  refine ⟨t, ht_sub, ht_indep, fun x hx => ?_⟩
  let T : IntermediateField k₀ k := IntermediateField.adjoin k₀ (t : Set k)
  have : CharZero T := charZero_of_injective_algebraMap (algebraMap k₀ T).injective
  by_cases hxt : x ∈ t
  · have hxT : x ∈ T := IntermediateField.subset_adjoin k₀ (t : Set k) hxt
    simpa using (isSeparable_algebraMap (F := T) (K := k) ⟨x, hxT⟩)
  · let tIns : Finset k := insert x t
    have hnot_indep : ¬ AlgebraicIndependent k₀ ((↑) : tIns → k) := by
      intro hind
      have hle := ht_max tIns (Finset.insert_subset hx ht_sub) hind
      dsimp only [tIns] at hle
      rw [Finset.card_insert_of_notMem hxt] at hle
      omega
    have hx_alg : IsAlgebraic T x := by
      rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hnot_indep
      push Not at hnot_indep
      obtain ⟨Q, hQ_ev, hQ0⟩ := hnot_indep
      let xIns : tIns := ⟨x, Finset.mem_insert_self x t⟩
      let evPoly : MvPolynomial tIns k₀ →ₐ[k₀] T[X] :=
        MvPolynomial.aeval fun j : tIns =>
          if h : j = xIns then Polynomial.X
          else Polynomial.C ⟨j.1, IntermediateField.subset_adjoin k₀ (t : Set k)
            ((Finset.mem_insert.mp j.2).resolve_left (fun hv => h (Subtype.ext hv)))⟩
      let f : T[X] := evPoly Q
      have hf_ev : Polynomial.aeval x f = 0 := by
        have h1 : ∀ R : MvPolynomial tIns k₀,
            Polynomial.aeval x (evPoly R) = MvPolynomial.aeval ((↑) : tIns → k) R := by
          intro R
          induction R using MvPolynomial.induction_on with
          | C c => simp [evPoly]
          | add r₁ r₂ h₁ h₂ => simp [map_add, h₁, h₂]
          | mul_X r₁ j h₁ =>
            rw [map_mul, map_mul, map_mul, h₁]
            congr 1
            dsimp only [evPoly]
            rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
            split_ifs with h
            · subst h; simp [xIns]
            · simp
        rw [h1 Q, hQ_ev]
      have hf_ne0 : f ≠ 0 := by
        intro hf0
        apply hQ0
        ext m
        rw [MvPolynomial.coeff_zero]
        have hcoeff0 : f.coeff (m xIns) = 0 := by rw [hf0, Polynomial.coeff_zero]
        let P_k : MvPolynomial t k₀ :=
          ∑ m' ∈ Q.support.filter (fun m' => m' xIns = m xIns),
            MvPolynomial.monomial (Finsupp.onFinset t.attach (fun j => m' ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
              (fun j _ => Finset.mem_attach _ _)) (Q.coeff m')
        have hPk_ev : (f.coeff (m xIns) : k) = MvPolynomial.aeval ((↑) : t → k) P_k := by
          dsimp only [f, P_k]
          conv_lhs => rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
          rw [map_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m' _ => ?_
          have hmon : evPoly (MvPolynomial.monomial m' (Q.coeff m')) =
              Polynomial.monomial (m' xIns)
                ⟨MvPolynomial.aeval ((↑) : t → k)
                  (MvPolynomial.monomial (Finsupp.onFinset t.attach
                    (fun j => m' ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
                    (fun j _ => Finset.mem_attach _ _)) (Q.coeff m')), by
                  rw [MvPolynomial.aeval_monomial]
                  refine mul_mem (T.algebraMap_mem _) ?_
                  rw [Finsupp.prod]
                  exact prod_mem fun j _ => pow_mem (IntermediateField.subset_adjoin k₀ _ j.2) _⟩ := by
            dsimp only [evPoly]
            rw [MvPolynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
            have hprod_mem : Finsupp.prod (Finsupp.onFinset t.attach
                (fun j => m' ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
                (fun j _ => Finset.mem_attach _ _)) (fun j e => (j : k) ^ e) ∈ T := by
              rw [Finsupp.prod]
              exact prod_mem fun j _ => pow_mem (IntermediateField.subset_adjoin k₀ _ j.2) _
            have hprod : m'.prod (fun j e => (if h : j = xIns then Polynomial.X else
                Polynomial.C (⟨j.1, IntermediateField.subset_adjoin k₀ (t : Set k)
                  ((Finset.mem_insert.mp j.2).resolve_left (fun hv => h (Subtype.ext hv)))⟩ : T)) ^ e) =
                Polynomial.C (⟨Finsupp.prod (Finsupp.onFinset t.attach
                  (fun j => m' ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
                  (fun j _ => Finset.mem_attach _ _)) (fun j e => (j : k) ^ e), hprod_mem⟩ : T) *
                Polynomial.X ^ (m' xIns) := by
              rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ xIns)]
              rw [dif_pos rfl, mul_comm]
              congr 1
              have hEqT : (⟨Finsupp.prod (Finsupp.onFinset t.attach
                    (fun j => m' ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
                    (fun j _ => Finset.mem_attach _ _)) (fun j e => (j : k) ^ e), hprod_mem⟩ : T) =
                  ∏ j : t, (⟨(j : k), IntermediateField.subset_adjoin k₀ _ j.2⟩ : T) ^
                    m' ⟨j.1, Finset.mem_insert_of_mem j.2⟩ := by
                apply Subtype.ext
                change Finsupp.prod (Finsupp.onFinset t.attach
                    (fun j => m' ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
                    (fun j _ => Finset.mem_attach _ _)) (fun j e => (j : k) ^ e) =
                  ((∏ j : t, (⟨(j : k), IntermediateField.subset_adjoin k₀ _ j.2⟩ : T) ^
                    m' ⟨j.1, Finset.mem_insert_of_mem j.2⟩ : T) : k)
                rw [SubmonoidClass.coe_finsetProd,
                  Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
                refine Finset.prod_congr rfl fun j _ => ?_
                simp [Finsupp.onFinset_apply]
              rw [hEqT, map_prod]
              refine Finset.prod_bij (fun (j : tIns) hj =>
                  (⟨j.1, (Finset.mem_insert.mp j.2).resolve_left
                    (fun hv => (Finset.mem_erase.mp hj).1 (Subtype.ext hv))⟩ : t))
                (fun _ _ => Finset.mem_univ _)
                (fun a₁ _ a₂ _ h => Subtype.ext (congrArg (fun z : t => z.1) h))
                (fun b _ => ⟨⟨b.1, Finset.mem_insert_of_mem b.2⟩,
                  Finset.mem_erase.mpr ⟨fun h => hxt (by
                    have h1 : b.1 = x := congrArg (fun z : tIns => z.1) h
                    exact h1 ▸ b.2), Finset.mem_univ _⟩,
                  Subtype.ext rfl⟩)
                (fun j hj => by
                  rw [dif_neg (Finset.mem_erase.mp hj).1, ← map_pow])
            have hC : algebraMap k₀ T[X] (Q.coeff m') = Polynomial.C (algebraMap k₀ T (Q.coeff m')) := rfl
            rw [hprod, ← mul_assoc, hC, ← map_mul]
            congr 2; apply Subtype.ext
            simp [MvPolynomial.aeval_monomial]
          rw [hmon, Polynomial.coeff_monomial]
          split_ifs with heq
          · rfl
          · rfl
        rw [hcoeff0] at hPk_ev
        have hPk0 : P_k = 0 :=
          (algebraicIndependent_iff_injective_aeval.mp ht_indep) (by simpa using hPk_ev.symm)
        have hcoeff_m : P_k.coeff (Finsupp.onFinset t.attach
            (fun j => m ⟨j.1, Finset.mem_insert_of_mem j.2⟩) (fun j _ => Finset.mem_attach _ _)) = 0 := by
          rw [hPk0, MvPolynomial.coeff_zero]
        by_cases hmQ : m ∈ Q.support
        · dsimp only [P_k] at hcoeff_m
          rw [MvPolynomial.coeff_sum] at hcoeff_m
          rw [Finset.sum_eq_single m] at hcoeff_m
          · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hcoeff_m
            exact hcoeff_m
          · intro m' hm' hm'm
            rw [MvPolynomial.coeff_monomial, if_neg]
            intro hfeq
            apply hm'm
            ext j
            by_cases hj : j = xIns
            · subst hj; exact (Finset.mem_filter.mp hm').2
            · have hjt : j.1 ∈ t := (Finset.mem_insert.mp j.2).resolve_left (fun hv => hj (Subtype.ext hv))
              have h1 := congrArg (fun f => f ⟨j.1, hjt⟩) hfeq
              simpa [Finsupp.onFinset_apply] using h1
          · intro hmem
            exact (hmem (Finset.mem_filter.mpr ⟨hmQ, rfl⟩)).elim
        · exact MvPolynomial.notMem_support_iff.mp hmQ
      exact ⟨f, hf_ne0, hf_ev⟩
    exact (minpoly.irreducible hx_alg.isIntegral).separable

/- Section 4: Transcendence-degree descent, countable Skolem closure, and main -/

private lemma trdeg_le_of_tensor_injective
    {k₀ k : Type u} {F₀ F : Type v}
    [Field k₀] [Field k] [Field F₀] [Field F]
    [Algebra k₀ k] [Algebra k₀ F₀] [Algebra k₀ F] [Algebra k F] [Algebra F₀ F]
    [IsScalarTower k₀ k F] [IsScalarTower k₀ F₀ F]
    (hμF_inj : Function.Injective
      (Algebra.TensorProduct.lift (Algebra.ofId k F) (IsScalarTower.toAlgHom k₀ F₀ F)
        (fun _ _ => Commute.all _ _))) :
    Algebra.trdeg k₀ F₀ ≤ Algebra.trdeg k F := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k₀ F₀
  rw [← hs.cardinalMk_eq_trdeg]
  let μF : k ⊗[k₀] F₀ →ₐ[k] F :=
    Algebra.TensorProduct.lift (Algebra.ofId k F) (IsScalarTower.toAlgHom k₀ F₀ F)
      (fun _ _ => Commute.all _ _)
  have hind : AlgebraicIndependent k (fun x : s => algebraMap F₀ F x.1) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    let b := Module.Basis.ofVectorSpace k₀ k
    let I : Finset (Module.Basis.ofVectorSpaceIndex k₀ k) :=
      P.support.biUnion fun m => (b.repr (P.coeff m)).support
    let P_of : Module.Basis.ofVectorSpaceIndex k₀ k → MvPolynomial s k₀ := fun i =>
      ∑ m ∈ P.support, MvPolynomial.monomial m (b.repr (P.coeff m) i)
    have hP_of_coeff : ∀ i m, (P_of i).coeff m = if m ∈ P.support then b.repr (P.coeff m) i else 0 := by
      intro i m
      dsimp only [P_of]
      rw [MvPolynomial.coeff_sum]
      split_ifs with hm
      · rw [Finset.sum_eq_single m]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl]
        · intro m' _ hm'm
          rw [MvPolynomial.coeff_monomial, if_neg hm'm]
        · intro h; exact (h hm).elim
      · refine Finset.sum_eq_zero fun m' hm' => ?_
        rw [MvPolynomial.coeff_monomial, if_neg (fun (h : m' = m) => hm (h ▸ hm'))]
    have hP_eq : P = ∑ i ∈ I, MvPolynomial.C (b i) * MvPolynomial.map (algebraMap k₀ k) (P_of i) := by
      ext m
      rw [MvPolynomial.coeff_sum]
      have hterm : ∀ i, (MvPolynomial.C (b i) * MvPolynomial.map (algebraMap k₀ k) (P_of i)).coeff m =
          (b.repr (P.coeff m) i) • b i := by
        intro i
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hP_of_coeff]
        split_ifs with hm
        · rw [Algebra.smul_def, mul_comm]
        · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, mul_zero, map_zero,
            Finsupp.zero_apply, zero_smul]
      simp_rw [hterm]
      by_cases hm : m ∈ P.support
      · have hsub : (b.repr (P.coeff m)).support ⊆ I :=
          Finset.subset_biUnion_of_mem (fun m' => (b.repr (P.coeff m')).support) hm
        rw [← Finset.sum_subset hsub (fun i _ hi => by
          rw [Finsupp.notMem_support_iff.mp hi, zero_smul])]
        have hlc := b.linearCombination_repr (P.coeff m)
        rw [Finsupp.linearCombination_apply] at hlc
        exact hlc.symm
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_zero, Finsupp.zero_apply, zero_smul]
    have haev_map : ∀ Q : MvPolynomial s k₀,
        MvPolynomial.aeval (fun x : s => algebraMap F₀ F x.1) (MvPolynomial.map (algebraMap k₀ k) Q) =
          algebraMap F₀ F (MvPolynomial.aeval ((↑) : s → F₀) Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          ← IsScalarTower.algebraMap_apply k₀ k F, IsScalarTower.algebraMap_apply k₀ F₀ F]
      | add Q₁ Q₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, map_add, h₁, h₂]
      | mul_X Q₁ j h₁ =>
        rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.aeval_X,
          map_mul, MvPolynomial.aeval_X, map_mul, h₁]
    let z : k ⊗[k₀] F₀ := ∑ i ∈ I, (b i) ⊗ₜ[k₀] (MvPolynomial.aeval ((↑) : s → F₀) (P_of i))
    have hz_eval : μF z = 0 := by
      dsimp only [z]
      rw [map_sum]
      have hsum : ∑ i ∈ I, μF ((b i) ⊗ₜ[k₀] (MvPolynomial.aeval ((↑) : s → F₀) (P_of i))) =
          MvPolynomial.aeval (fun x : s => algebraMap F₀ F x.1) P := by
        conv_rhs => rw [hP_eq, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, MvPolynomial.aeval_C, haev_map]
        rfl
      rw [hsum, hP]
    have hz0 : z = 0 := hμF_inj (hz_eval.trans (map_zero μF).symm)
    have hP_of_zero : ∀ i₀ ∈ I, P_of i₀ = 0 := by
      intro i₀ hi₀
      let φ : k ⊗[k₀] F₀ →ₗ[k₀] F₀ :=
        TensorProduct.lift (LinearMap.mk₂ k₀ (fun c y => (b.repr c i₀) • y)
          (fun c₁ c₂ y => by rw [map_add, Finsupp.add_apply, add_smul])
          (fun r c y => by rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul])
          (fun c y₁ y₂ => by rw [smul_add])
          (fun r c y => smul_comm _ _ _))
      have hφ0 : φ z = 0 := by rw [hz0, map_zero]
      dsimp only [z] at hφ0
      rw [map_sum] at hφ0
      rw [Finset.sum_eq_single i₀] at hφ0
      · have h1 : φ ((b i₀) ⊗ₜ[k₀] (MvPolynomial.aeval ((↑) : s → F₀) (P_of i₀))) =
            MvPolynomial.aeval ((↑) : s → F₀) (P_of i₀) := by
          change (b.repr (b i₀) i₀) • MvPolynomial.aeval ((↑) : s → F₀) (P_of i₀) = _
          rw [b.repr_self, Finsupp.single_eq_same, one_smul]
        rw [h1] at hφ0
        exact (algebraicIndependent_iff_injective_aeval.mp hs.1) (by rw [hφ0, map_zero])
      · intro i _ hii₀
        change (b.repr (b i) i₀) • MvPolynomial.aeval ((↑) : s → F₀) (P_of i) = 0
        rw [b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hii₀), zero_smul]
      · intro h; exact (h hi₀).elim
    rw [hP_eq]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hP_of_zero i hi, map_zero, mul_zero]
  exact hind.cardinalMk_le_trdeg

private lemma trdeg_le_of_ringEquiv
    {k₁ F₁ : Type} {k₂ : Type u} {F₂ : Type v}
    [Field k₁] [Field F₁] [Algebra k₁ F₁]
    [Field k₂] [Field F₂] [Algebra k₂ F₂]
    (ek : k₁ ≃+* k₂) (eF : F₁ ≃+* F₂)
    (hcomm : ∀ c : k₁, eF (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (ek c))
    (n : ℕ) (hF₂ : Algebra.trdeg k₂ F₂ ≤ n) :
    Algebra.trdeg k₁ F₁ ≤ n := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k₁ F₁
  rw [← hs.cardinalMk_eq_trdeg]
  let f₂ : ULift.{v} s → F₂ := fun x => eF x.down.1
  have hf₂ : AlgebraicIndependent k₂ f₂ := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    let P₁ : MvPolynomial s k₁ := MvPolynomial.map ek.symm.toRingHom (MvPolynomial.rename ULift.down P)
    have hev : ∀ Q : MvPolynomial (ULift.{v} s) k₂,
        eF (MvPolynomial.aeval ((↑) : s → F₁) (MvPolynomial.map ek.symm.toRingHom (MvPolynomial.rename ULift.down Q))) =
          MvPolynomial.aeval f₂ Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.rename_C, MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C, hcomm]
        change algebraMap k₂ F₂ (ek (ek.symm c)) = algebraMap k₂ F₂ c
        rw [ek.apply_symm_apply]
      | add p q hp hq =>
        rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
      | mul_X p j hp =>
        rw [map_mul, MvPolynomial.rename_X, map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.aeval_X,
          map_mul, map_mul, MvPolynomial.aeval_X, hp]
    have hP₁_ev : MvPolynomial.aeval ((↑) : s → F₁) P₁ = 0 :=
      eF.injective (by rw [hev P, hP, map_zero])
    have hP₁0 : P₁ = 0 := (algebraicIndependent_iff_injective_aeval.mp hs.1) (by rw [hP₁_ev, map_zero])
    have hren0 : MvPolynomial.rename ULift.down P = 0 := by
      have h1 := congrArg (MvPolynomial.map ek.toRingHom) hP₁0
      dsimp only [P₁] at h1
      rw [MvPolynomial.map_map, map_zero] at h1
      have hid : ek.toRingHom.comp ek.symm.toRingHom = RingHom.id k₂ := by
        ext c; exact ek.apply_symm_apply c
      rw [hid, MvPolynomial.map_id] at h1
      exact h1
    exact MvPolynomial.rename_injective ULift.down ULift.down_injective (by rw [hren0, map_zero])
  have hle : Cardinal.mk (ULift.{v} s) ≤ (n : Cardinal.{v}) := hf₂.cardinalMk_le_trdeg.trans hF₂
  rw [Cardinal.mk_uLift] at hle
  have hnat : (n : Cardinal.{v}) = Cardinal.lift.{v, 0} (n : Cardinal.{0}) := by simp
  rw [hnat] at hle
  exact Cardinal.lift_le.mp hle

private lemma countable_subfield_closure
    {K : Type*} [Field K] (S : Set K) (hS : S.Countable) :
    Countable (Subfield.closure S) := by
  let step : Set K → Set K := fun T =>
    T ∪ (T + T) ∪ (-T) ∪ (T * T) ∪ (Inv.inv '' T)
  have hstep : ∀ T : Set K, T.Countable → (step T).Countable := by
    intro T hT
    have hadd : (T + T).Countable := by
      have h1 : (T ×ˢ T).Countable := hT.prod hT
      have h2 : ((fun p : K × K => p.1 + p.2) '' (T ×ˢ T)).Countable := h1.image _
      have heq : (T + T) = (fun p : K × K => p.1 + p.2) '' (T ×ˢ T) := by
        ext x; simp [Set.mem_add]
      rwa [heq]
    have hneg : (-T).Countable := by
      have heq : (-T) = (fun x : K => -x) '' T := by ext x; simp
      rw [heq]; exact hT.image _
    have hmul : (T * T).Countable := by
      have h1 : (T ×ˢ T).Countable := hT.prod hT
      have h2 : ((fun p : K × K => p.1 * p.2) '' (T ×ˢ T)).Countable := h1.image _
      have heq : (T * T) = (fun p : K × K => p.1 * p.2) '' (T ×ˢ T) := by
        ext x; simp [Set.mem_mul]
      rwa [heq]
    exact (((hT.union hadd).union hneg).union hmul).union (hT.image _)
  let seq : ℕ → Set K := Nat.rec (S ∪ {0, 1}) (fun _ T => step T)
  have hseq_mono : ∀ n, seq n ⊆ seq (n + 1) := fun n x hx =>
    Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hseq_le : ∀ {m n}, m ≤ n → seq m ⊆ seq n := by
    intro m n hmn
    induction hmn with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans (hseq_mono _)
  have hseq_cnt : ∀ n, (seq n).Countable := by
    intro n
    induction n with
    | zero => exact hS.union ((Set.countable_singleton 0).union (Set.countable_singleton 1))
    | succ n ih => exact hstep _ ih
  let U : Subfield K :=
    { carrier := ⋃ n, seq n
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
      add_mem' := by
        rintro x y hx hy
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inl (Or.inr ?_)))⟩
        exact ⟨x, hseq_le (le_max_left m n) hm, y, hseq_le (le_max_right m n) hn, rfl⟩
      neg_mem' := by
        rintro x hx
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        refine Set.mem_iUnion.mpr ⟨m + 1, Or.inl (Or.inl (Or.inr ?_))⟩
        exact Set.neg_mem_neg.mpr hm
      mul_mem' := by
        rintro x y hx hy
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inr ?_)⟩
        exact ⟨x, hseq_le (le_max_left m n) hm, y, hseq_le (le_max_right m n) hn, rfl⟩
      inv_mem' := by
        rintro x hx
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨m + 1, Or.inr ⟨x, hm, rfl⟩⟩ }
  have hle : Subfield.closure S ≤ U :=
    Subfield.closure_le.mpr fun x hx => Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  have hU_cnt : (U : Set K).Countable := Set.countable_iUnion hseq_cnt
  exact (hU_cnt.mono hle).to_subtype

private lemma exists_countable_separating_subfield
    {k : Type*} [Field k] (C : Finset k) :
    ∃ (k₀ : Subfield k), Countable k₀ ∧ (C : Set k) ⊆ (k₀ : Set k) ∧
      ∀ s : Finset k, ∃ t : Finset k, t ⊆ s ∧
        AlgebraicIndependent k₀ ((↑) : t → k) ∧
        ∀ x ∈ s, IsSeparable (IntermediateField.adjoin k₀ (t : Set k)) x := by
  classical
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
  · let p : ℕ := ringChar k
    have : Fact p.Prime := ⟨hp⟩
    have : CharP k p := ringChar.charP k
    let wit : ∀ (K : Subfield k), (Σ r : ℕ, Fin r → K) → Set k := fun K pair =>
      if h : ∃ z : Fin pair.1 → k, (∃ i, z i ≠ 0) ∧ ∑ i, (z i) ^ p * (pair.2 i : k) = 0 then
        Set.range (Classical.choose h)
      else ∅
    let nextSubfield : Subfield k → Subfield k := fun K =>
      Subfield.closure ((K : Set k) ∪ ⋃ pair : (Σ r : ℕ, Fin r → K), wit K pair)
    let K : ℕ → Subfield k := fun n => nextSubfield^[n] (Subfield.closure (C : Set k))
    have hK_succ : ∀ n, K (n + 1) = nextSubfield (K n) := fun n =>
      Function.iterate_succ_apply' nextSubfield n (Subfield.closure (C : Set k))
    have hK_cnt : ∀ n, Countable ↥(K n) := by
      intro n
      induction n with
      | zero => exact countable_subfield_closure (C : Set k) C.countable_toSet
      | succ n ih =>
        rw [hK_succ n]
        have : Countable ↥(K n) := ih
        have h1 : (K n : Set k).Countable := Set.countable_coe_iff.mp ih
        have h2 : (⋃ pair : (Σ r : ℕ, Fin r → ↥(K n)), wit (K n) pair).Countable := by
          refine Set.countable_iUnion fun pair => ?_
          dsimp only [wit]
          split_ifs with h
          · exact Set.countable_range _
          · exact Set.countable_empty
        exact countable_subfield_closure _ (h1.union h2)
    have hK_mono : Monotone K := monotone_nat_of_le_succ fun n x hx => by
      rw [hK_succ n]
      exact Subfield.subset_closure (Or.inl hx)
    let k₀ : Subfield k :=
      { carrier := ⋃ n, (K n : Set k)
        mul_mem' := by
          rintro x y hx hy
          simp only [Set.mem_iUnion] at hx hy ⊢
          obtain ⟨n, hn⟩ := hx
          obtain ⟨m, hm⟩ := hy
          exact ⟨max n m, (K (max n m)).mul_mem
            (hK_mono (le_max_left n m) hn) (hK_mono (le_max_right n m) hm)⟩
        one_mem' := Set.mem_iUnion.mpr ⟨0, (K 0).one_mem⟩
        add_mem' := by
          rintro x y hx hy
          simp only [Set.mem_iUnion] at hx hy ⊢
          obtain ⟨n, hn⟩ := hx
          obtain ⟨m, hm⟩ := hy
          exact ⟨max n m, (K (max n m)).add_mem
            (hK_mono (le_max_left n m) hn) (hK_mono (le_max_right n m) hm)⟩
        zero_mem' := Set.mem_iUnion.mpr ⟨0, (K 0).zero_mem⟩
        neg_mem' := by
          rintro x hx
          simp only [Set.mem_iUnion] at hx ⊢
          obtain ⟨n, hn⟩ := hx
          exact ⟨n, (K n).neg_mem hn⟩
        inv_mem' := by
          rintro x hx
          simp only [Set.mem_iUnion] at hx ⊢
          obtain ⟨n, hn⟩ := hx
          exact ⟨n, (K n).inv_mem hn⟩ }
    have hk₀_cnt : Countable k₀ :=
      (Set.countable_iUnion fun n => Set.countable_coe_iff.mp (hK_cnt n)).to_subtype
    have hC_sub : (C : Set k) ⊆ (k₀ : Set k) := fun c hc =>
      Set.mem_iUnion.mpr ⟨0, Subfield.subset_closure hc⟩
    have : CharP k₀ p := ⟨fun n => by
      rw [← (algebraMap k₀ k).injective.eq_iff, map_natCast, map_zero]
      exact CharP.cast_eq_zero_iff k p n⟩
    have hML : ∀ (r : ℕ) (e : Fin r → k₀) (z : Fin r → k),
        (∑ i, (z i) ^ p * algebraMap k₀ k (e i) = 0) →
        (∃ i, z i ≠ 0) →
        ∃ c : Fin r → k₀, (∃ i, c i ≠ 0) ∧ ∑ i, (c i) ^ p * e i = 0 := by
      intro r e z hz hzne
      have hex_n : ∀ i : Fin r, ∃ n : ℕ, (e i : k) ∈ K n := fun i => Set.mem_iUnion.mp (e i).2
      choose nOf hnOf using hex_n
      let N : ℕ := Finset.univ.sup nOf
      let eN : Fin r → K N := fun i => ⟨(e i : k), hK_mono (Finset.le_sup (Finset.mem_univ i)) (hnOf i)⟩
      let pair : Σ r' : ℕ, Fin r' → K N := ⟨r, eN⟩
      have hex_wit : ∃ z' : Fin pair.1 → k, (∃ i, z' i ≠ 0) ∧ ∑ i, (z' i) ^ p * (pair.2 i : k) = 0 :=
        ⟨z, hzne, hz⟩
      let z' : Fin r → k := Classical.choose hex_wit
      obtain ⟨hz'ne, hz'sum⟩ := Classical.choose_spec hex_wit
      have hz'_mem : ∀ i : Fin r, z' i ∈ k₀ := fun i => by
        refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
        rw [hK_succ N]
        refine Subfield.subset_closure (Or.inr ?_)
        refine Set.mem_iUnion.mpr ⟨pair, ?_⟩
        dsimp only [wit]
        rw [dif_pos hex_wit]
        exact ⟨i, rfl⟩
      refine ⟨fun i => ⟨z' i, hz'_mem i⟩, ?_, ?_⟩
      · obtain ⟨i₀, hi₀⟩ := hz'ne
        exact ⟨i₀, fun h0 => hi₀ (congrArg Subtype.val h0)⟩
      · apply Subtype.ext
        simpa using hz'sum
    exact ⟨k₀, hk₀_cnt, hC_sub, fun s => exists_separating_trBasis_of_macLane p hML s.card s le_rfl⟩
  · have : CharP k 0 := h0 ▸ ringChar.charP k
    have : CharZero k := CharP.charP_to_charZero k
    let k₀ : Subfield k := Subfield.closure (C : Set k)
    exact ⟨k₀, countable_subfield_closure (C : Set k) C.countable_toSet,
      Subfield.subset_closure, fun s => exists_separating_trBasis_of_charZero s⟩

private lemma local_uniformization_of_trdeg_le_three_of_countable
    (h1 : H1) (h2 : H2)
    (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    [Countable k] [Countable F]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪)
    (hF : Algebra.trdeg k F ≤ 3) :
    𝒪.HasLocalUniformization k := by
  classical
  have : Small.{0} k := inferInstance
  have : Small.{0} F := inferInstance
  let ek : Shrink.{0} k ≃+* k := Shrink.ringEquiv.{0} k
  let eF : Shrink.{0} F ≃+* F := Shrink.ringEquiv.{0} F
  let k0 := Shrink.{0} k
  let F0 := Shrink.{0} F
  let : Algebra k0 F0 := ((eF.symm.toRingHom.comp (algebraMap k F)).comp ek.toRingHom).toAlgebra
  have hcompat : ∀ c : k0, eF (algebraMap k0 F0 c) = algebraMap k F (ek c) := fun c => by
    change eF (eF.symm (algebraMap k F (ek c))) = algebraMap k F (ek c)
    exact eF.apply_symm_apply _
  have hEss0 : Algebra.EssFiniteType k0 F0 := by
    rw [Algebra.essFiniteType_iff]
    obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k F).mp (inferInstance : Algebra.EssFiniteType k F)
    refine ⟨σ.image eF.symm, fun s => ?_⟩
    obtain ⟨t, ht, htu, hst⟩ := hσ (eF s)
    have hmap : ∀ x ∈ Algebra.adjoin k (σ : Set F),
        eF.symm x ∈ Algebra.adjoin k0 ((σ.image eF.symm : Finset F0) : Set F0) := by
      intro x hx
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · intro y hy
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem eF.symm hy))
      · intro c
        have hc : eF.symm (algebraMap k F c) = algebraMap k0 F0 (ek.symm c) := by
          apply eF.injective
          rw [eF.apply_symm_apply, hcompat, ek.apply_symm_apply]
        rw [hc]
        exact Subalgebra.algebraMap_mem _ _
      · intro u v _ _ hu hv; rw [map_add]; exact add_mem hu hv
      · intro u v _ _ hu hv; rw [map_mul]; exact mul_mem hu hv
    refine ⟨eF.symm t, hmap t ht, htu.map eF.symm.toRingHom, ?_⟩
    have hprod : s * eF.symm t = eF.symm (eF s * t) := by
      rw [map_mul, eF.symm_apply_apply]
    rw [hprod]
    exact hmap _ hst
  have hF0 : Algebra.trdeg k0 F0 ≤ 3 := trdeg_le_of_ringEquiv ek eF hcompat 3 hF
  let 𝒪0 : ValuationSubring F0 := 𝒪.comap eF.toRingHom
  have hk0 : ∀ x : k0, algebraMap k0 F0 x ∈ 𝒪0 := fun x => by
    rw [ValuationSubring.mem_comap]
    change eF (algebraMap k0 F0 x) ∈ 𝒪
    rw [hcompat]
    exact hk (ek x)
  have hLU0 : 𝒪0.HasLocalUniformization k0 :=
    local_uniformization_of_trdeg_le_three_type0 h1 h2 k0 F0 𝒪0 hk0 hF0
  exact hasLocalUniformization_of_ringEquiv ek eF hcompat 𝒪0 𝒪 (fun _ => Iff.rfl) hLU0

private lemma ascend_uniformization_of_separating
    {k₀ k F₀ F : Type*} [Field k₀] [Field k] [Field F₀] [Field F]
    [Algebra k₀ k] [Algebra k₀ F₀] [Algebra k₀ F] [Algebra k F] [Algebra F₀ F]
    [IsScalarTower k₀ k F] [IsScalarTower k₀ F₀ F]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪)
    (hμF_inj : Function.Injective
      (Algebra.TensorProduct.lift (Algebra.ofId k F)
        (IsScalarTower.toAlgHom k₀ F₀ F) (fun _ _ => Commute.all _ _)))
    (hgenF : IntermediateField.adjoin k (Set.range (algebraMap F₀ F)) = ⊤)
    (hfg : ∀ s : Finset k, ∃ t : Finset k, t ⊆ s ∧
      AlgebraicIndependent k₀ ((↑) : t → k) ∧
      ∀ x ∈ s, IsSeparable (IntermediateField.adjoin k₀ (t : Set k)) x)
    (hLU₀ : (𝒪.comap (algebraMap F₀ F)).HasLocalUniformization k₀) :
    𝒪.HasLocalUniformization k := by
  classical
  let 𝒪₀ : ValuationSubring F₀ := 𝒪.comap (algebraMap F₀ F)
  obtain ⟨B₀, hB₀_in, hB₀_fin, hB₀_frac, hB₀_reg⟩ := hLU₀
  let μF : k ⊗[k₀] F₀ →ₐ[k] F :=
    Algebra.TensorProduct.lift (Algebra.ofId k F)
      (IsScalarTower.toAlgHom k₀ F₀ F) (fun _ _ => Commute.all _ _)
  let ιB₀ : k ⊗[k₀] B₀ →ₐ[k] k ⊗[k₀] F₀ :=
    Algebra.TensorProduct.map (AlgHom.id k k) B₀.val
  have hιB₀_inj : Function.Injective ιB₀ := by
    have : Module.Flat k₀ k := inferInstance
    have hlin : ιB₀.toLinearMap = LinearMap.lTensor k B₀.val.toLinearMap := by
      ext c b; simp [ιB₀]
    intro x y hxy
    have h1 : LinearMap.lTensor k B₀.val.toLinearMap x =
        LinearMap.lTensor k B₀.val.toLinearMap y := by
      rw [← hlin]; exact hxy
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective h1
  let μB : k ⊗[k₀] B₀ →ₐ[k] F := μF.comp ιB₀
  have hμB_inj : Function.Injective μB := hμF_inj.comp hιB₀_inj
  let B : Subalgebra k F := μB.range
  let eB : k ⊗[k₀] B₀ ≃ₐ[k] B := AlgEquiv.ofInjective μB hμB_inj
  have hB_in : ∀ b : B, (b : F) ∈ 𝒪 := by
    rintro ⟨_, z, rfl⟩
    change μB z ∈ 𝒪
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem 𝒪
    | tmul c b₀ =>
      change algebraMap k F c * algebraMap F₀ F (b₀ : F₀) ∈ 𝒪
      exact mul_mem (hk c) (hB₀_in b₀)
    | add z₁ z₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  have : Algebra.FiniteType k (k ⊗[k₀] B₀) := inferInstance
  have hB_fin : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective eB.toAlgHom eB.surjective
  have hB_frac : IsFractionRing B F := by
    apply isFractionRing_of_adjoin_eq_top B
    rw [eq_top_iff, ← hgenF, IntermediateField.adjoin_le_iff]
    rintro _ ⟨f₀, rfl⟩
    obtain ⟨⟨b₁, b₂⟩, hb₁₂⟩ := IsLocalization.surj (nonZeroDivisors B₀) f₀
    have hb₁B : algebraMap F₀ F (b₁ : F₀) ∈ B := ⟨(1 : k) ⊗ₜ[k₀] b₁, by simp [μB, μF, ιB₀]⟩
    have hb₂B : algebraMap F₀ F (b₂.1 : F₀) ∈ B := ⟨(1 : k) ⊗ₜ[k₀] b₂.1, by simp [μB, μF, ιB₀]⟩
    have hb₂0 : algebraMap F₀ F (b₂.1 : F₀) ≠ 0 := by
      have h0 : (b₂ : B₀) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₂.2
      exact fun h => h0 (Subtype.ext ((algebraMap F₀ F).injective (h.trans (map_zero _).symm)))
    have hdiv : algebraMap F₀ F f₀ = algebraMap F₀ F (b₁ : F₀) / algebraMap F₀ F (b₂.1 : F₀) := by
      have hmul0 : f₀ * (b₂.1 : F₀) = (b₁ : F₀) := hb₁₂
      have hF : algebraMap F₀ F f₀ * algebraMap F₀ F (b₂.1 : F₀) = algebraMap F₀ F (b₁ : F₀) := by
        rw [← map_mul, hmul0]
      rw [← hF, mul_div_cancel_right₀ _ hb₂0]
    rw [hdiv]
    exact div_mem (IntermediateField.subset_adjoin k _ hb₁B)
      (IntermediateField.subset_adjoin k _ hb₂B)
  let Q : Ideal (k ⊗[k₀] B₀) := (𝒪.centerOn B hB_in).comap eB.toRingHom
  have : Q.IsPrime := Ideal.IsPrime.comap eB.toRingHom
  have hQ_comap : Q.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := k) (B := B₀)).toRingHom =
      𝒪₀.centerOn B₀ hB₀_in := by
    ext b₀
    rw [Ideal.mem_comap, Ideal.mem_comap, mem_centerOn_iff_zero_or_inv_notMem,
      mem_centerOn_iff_zero_or_inv_notMem]
    have hval : (eB ((1 : k) ⊗ₜ[k₀] b₀) : F) = algebraMap F₀ F (b₀ : F₀) := by
      change μB ((1 : k) ⊗ₜ[k₀] b₀) = algebraMap F₀ F (b₀ : F₀)
      simp [μB, μF, ιB₀]
    change ((eB ((1 : k) ⊗ₜ[k₀] b₀) : F) = 0 ∨ ((eB ((1 : k) ⊗ₜ[k₀] b₀) : F))⁻¹ ∉ 𝒪) ↔
      ((b₀ : F₀) = 0 ∨ (b₀ : F₀)⁻¹ ∉ 𝒪₀)
    rw [hval]
    rw [map_eq_zero_iff _ (algebraMap F₀ F).injective, ← map_inv₀ (algebraMap F₀ F)]
    rfl
  have hRegQ : IsRegularLocalRing (Localization.AtPrime Q) :=
    isRegularLocalRing_baseChange_field_of_separating hfg (𝒪₀.centerOn B₀ hB₀_in) Q hQ_comap
  have hpc : Q.primeCompl.map eB.toRingHom.toMonoidHom = (𝒪.centerOn B hB_in).primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ hmem
      exact hx hmem
    · intro hy
      refine ⟨eB.symm y, fun hx => hy ?_, eB.apply_symm_apply y⟩
      have h1 : eB (eB.symm y) ∈ 𝒪.centerOn B hB_in := hx
      rwa [eB.apply_symm_apply] at h1
  let eLoc : Localization.AtPrime Q ≃+* Localization.AtPrime (𝒪.centerOn B hB_in) :=
    IsLocalization.ringEquivOfRingEquiv _ _ eB.toRingEquiv hpc
  have hB_reg : IsRegularLocalRing (Localization.AtPrime (𝒪.centerOn B hB_in)) :=
    @IsRegularLocalRing.of_ringEquiv _ _ hRegQ _ _ eLoc
  exact ⟨B, hB_in, hB_fin, hB_frac, hB_reg⟩

private lemma tensor_lift_injective_of_mvPoly_ker
    {k₀ k A₀' A₀ : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    [CommRing A₀'] [Algebra k₀ A₀'] [CommRing A₀] [Algebra k₀ A₀] [Algebra k A₀]
    [IsScalarTower k₀ k A₀] (m : ℕ)
    (ιA : A₀' →ₐ[k₀] A₀)
    (φ₀ : MvPolynomial (Fin m) k₀ →ₐ[k₀] A₀') (hφ₀_surj : Function.Surjective φ₀)
    (φ : MvPolynomial (Fin m) k →ₐ[k] A₀) (hφ_surj : Function.Surjective φ)
    (hφ_comp : ∀ p : MvPolynomial (Fin m) k₀,
      φ (MvPolynomial.map (algebraMap k₀ k) p) = ιA (φ₀ p))
    (hI_eq : (RingHom.ker φ₀.toRingHom).map (MvPolynomial.map (algebraMap k₀ k)) =
      RingHom.ker φ.toRingHom) :
    Function.Injective
      (Algebra.TensorProduct.lift (Algebra.ofId k A₀) ιA (fun _ _ => Commute.all _ _)) := by
  let I₀ := RingHom.ker φ₀.toRingHom
  let I := RingHom.ker φ.toRingHom
  let eQ₀ : (MvPolynomial (Fin m) k₀ ⧸ I₀) ≃ₐ[k₀] A₀' :=
    Ideal.quotientKerAlgEquivOfSurjective hφ₀_surj
  let eQ : (MvPolynomial (Fin m) k ⧸ I) ≃ₐ[k] A₀ :=
    Ideal.quotientKerAlgEquivOfSurjective hφ_surj
  let eT1 : k ⊗[k₀] A₀' ≃ₐ[k] k ⊗[k₀] (MvPolynomial (Fin m) k₀ ⧸ I₀) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl) eQ₀.symm
  let eT2 : k ⊗[k₀] (MvPolynomial (Fin m) k₀ ⧸ I₀) ≃ₐ[k]
      (k ⊗[k₀] MvPolynomial (Fin m) k₀) ⧸
        I₀.map (Algebra.TensorProduct.includeRight (R := k₀) (A := k)
          (B := MvPolynomial (Fin m) k₀)).toRingHom :=
    Algebra.TensorProduct.tensorQuotientEquiv k (MvPolynomial (Fin m) k₀) k I₀
  let eMv : k ⊗[k₀] MvPolynomial (Fin m) k₀ ≃ₐ[k] MvPolynomial (Fin m) k :=
    MvPolynomial.algebraTensorAlgEquiv k₀ k
  have hmap_I₀ : (I₀.map (Algebra.TensorProduct.includeRight (R := k₀) (A := k)
      (B := MvPolynomial (Fin m) k₀)).toRingHom).map (eMv : _ →+* _) = I := by
    dsimp only [I₀, I]
    rw [Ideal.map_map, ← hI_eq]
    congr 1
    ext p
    · simp [eMv]
    · simp [eMv]
  let eT3 : ((k ⊗[k₀] MvPolynomial (Fin m) k₀) ⧸
        I₀.map (Algebra.TensorProduct.includeRight (R := k₀) (A := k)
          (B := MvPolynomial (Fin m) k₀)).toRingHom) ≃ₐ[k]
      (MvPolynomial (Fin m) k ⧸ I) :=
    Ideal.quotientEquivAlg _ _ eMv hmap_I₀.symm
  let eAll : k ⊗[k₀] A₀' ≃ₐ[k] A₀ := ((eT1.trans eT2).trans eT3).trans eQ
  have heq : Algebra.TensorProduct.lift (Algebra.ofId k A₀) ιA (fun _ _ => Commute.all _ _) =
      eAll.toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro c a
    obtain ⟨p, rfl⟩ := hφ₀_surj a
    have h1 : eT1 (c ⊗ₜ[k₀] φ₀ p) = c ⊗ₜ[k₀] Ideal.Quotient.mk I₀ p := by
      change c ⊗ₜ[k₀] eQ₀.symm (φ₀ p) = c ⊗ₜ[k₀] Ideal.Quotient.mk I₀ p
      congr 1
      apply eQ₀.injective
      rw [eQ₀.apply_symm_apply]
      rfl
    have h2 : eAll (c ⊗ₜ[k₀] φ₀ p) = eQ (Ideal.Quotient.mk I (eMv (c ⊗ₜ[k₀] p))) := by
      change eQ (eT3 (eT2 (eT1 (c ⊗ₜ[k₀] φ₀ p)))) = _
      rw [h1]
      rfl
    change algebraMap k A₀ c * ιA (φ₀ p) = eAll (c ⊗ₜ[k₀] φ₀ p)
    rw [h2]
    change algebraMap k A₀ c * ιA (φ₀ p) = φ (eMv (c ⊗ₜ[k₀] p))
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, map_smul, Algebra.smul_def, hφ_comp]
  rw [heq]
  exact eAll.injective

private lemma tensor_field_lift_injective
    {k₀ k F : Type*} [Field k₀] [Field k] [Field F]
    [Algebra k₀ k] [Algebra k₀ F] [Algebra k F] [IsScalarTower k₀ k F]
    (A₀' : Subalgebra k₀ F) (F₀ : IntermediateField k₀ F) (hA₀'_le_F₀ : A₀' ≤ F₀.toSubalgebra)
    (A₀ : Subalgebra k F) (ιA₀' : A₀' →ₐ[k₀] A₀)
    (hι_val : ∀ a : A₀', (ιA₀' a : F) = (a : F))
    (hF₀_frac : ∀ x : F₀, ∃ a b : A₀', (b : F) ≠ 0 ∧ (b : F) * (x : F) = (a : F))
    (hμA_inj : Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId k A₀) ιA₀'
      (fun _ _ => Commute.all _ _))) :
    Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId k F)
      (IsScalarTower.toAlgHom k₀ F₀ F) (fun _ _ => Commute.all _ _)) := by
  let μA : k ⊗[k₀] A₀' →ₐ[k] A₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId k A₀) ιA₀' (fun _ _ => Commute.all _ _)
  let μF : k ⊗[k₀] F₀ →ₐ[k] F :=
    Algebra.TensorProduct.lift (Algebra.ofId k F) (IsScalarTower.toAlgHom k₀ F₀ F)
      (fun _ _ => Commute.all _ _)
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hclear : ∀ w : k ⊗[k₀] F₀, ∃ (d : A₀') (u : k ⊗[k₀] A₀'),
      (d : F) ≠ 0 ∧
      ((1 : k) ⊗ₜ[k₀] (⟨(d : F), hA₀'_le_F₀ d.2⟩ : F₀)) * w =
        Algebra.TensorProduct.map (AlgHom.id k k)
          (Subalgebra.inclusion hA₀'_le_F₀) u := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | tmul c f =>
      obtain ⟨a, d, hd0, had⟩ := hF₀_frac f
      refine ⟨d, c ⊗ₜ[k₀] a, hd0, ?_⟩
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
      congr 1
      exact Subtype.ext had
    | add w₁ w₂ ih₁ ih₂ =>
      obtain ⟨d₁, u₁, hd₁, hu₁⟩ := ih₁
      obtain ⟨d₂, u₂, hd₂, hu₂⟩ := ih₂
      refine ⟨d₁ * d₂, ((1 : k) ⊗ₜ[k₀] d₂) * u₁ + ((1 : k) ⊗ₜ[k₀] d₁) * u₂,
        mul_ne_zero hd₁ hd₂, ?_⟩
      rw [map_add, map_mul, map_mul, mul_add]
      have hinc : ∀ d : A₀',
          Algebra.TensorProduct.map (AlgHom.id k k) (Subalgebra.inclusion hA₀'_le_F₀)
            ((1 : k) ⊗ₜ[k₀] d) = (1 : k) ⊗ₜ[k₀] (⟨(d : F), hA₀'_le_F₀ d.2⟩ : F₀) := fun _ => rfl
      rw [hinc d₂, hinc d₁, ← hu₁, ← hu₂]
      have hd_mul : (1 : k) ⊗ₜ[k₀] (⟨((d₁ * d₂ : A₀') : F), hA₀'_le_F₀ (d₁ * d₂).2⟩ : F₀) =
          ((1 : k) ⊗ₜ[k₀] (⟨(d₁ : F), hA₀'_le_F₀ d₁.2⟩ : F₀)) *
            ((1 : k) ⊗ₜ[k₀] (⟨(d₂ : F), hA₀'_le_F₀ d₂.2⟩ : F₀)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rfl
      rw [hd_mul]
      ring
  obtain ⟨d, u, hd0, hu⟩ := hclear z
  have hμA_u : μA u = 0 := by
    apply Subtype.ext
    change (μA u : F) = 0
    have hcomm : ∀ v : k ⊗[k₀] A₀', (μA v : F) =
        μF (Algebra.TensorProduct.map (AlgHom.id k k) (Subalgebra.inclusion hA₀'_le_F₀) v) := by
      intro v
      induction v using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero, map_zero]
        rfl
      | tmul c a =>
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        dsimp only [μA, μF]
        rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
        change algebraMap k F c * (ιA₀' a : F) = algebraMap k F c * (a : F)
        rw [hι_val]
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
    rw [hcomm u, ← hu, map_mul, hz, mul_zero]
  have hu0 : u = 0 := hμA_inj (by rw [hμA_u, map_zero])
  rw [hu0, map_zero] at hu
  let dF₀ : F₀ := ⟨(d : F), hA₀'_le_F₀ d.2⟩
  have hdF₀ : dF₀ ≠ 0 := fun h0 => hd0 (congrArg Subtype.val h0)
  have hinv := congrArg (fun w => ((1 : k) ⊗ₜ[k₀] dF₀⁻¹) * w) hu
  change ((1 : k) ⊗ₜ[k₀] dF₀⁻¹) * (((1 : k) ⊗ₜ[k₀] dF₀) * z) =
      ((1 : k) ⊗ₜ[k₀] dF₀⁻¹) * 0 at hinv
  rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    inv_mul_cancel₀ hdF₀, mul_zero] at hinv
  have hone : ((1 : k) ⊗ₜ[k₀] (1 : F₀)) = (1 : k ⊗[k₀] F₀) := rfl
  rw [hone, one_mul] at hinv
  exact hinv

end

theorem main : H1 → H2 → type_of% @LocalUniformization.local_uniformization_of_trdeg_le_three := by
  intro h1 h2 k F _ _ _ _ 𝒪 hk hF
  classical
  obtain ⟨A₀, hA₀_in, hA₀_fin, hA₀_frac⟩ := exists_affine_model_in_valuationSubring k F 𝒪 hk
  obtain ⟨sFin, hsFin⟩ := hA₀_fin.out
  let m : ℕ := sFin.card
  let eIdx : Fin m ≃ sFin := (Fintype.equivFinOfCardEq (Fintype.card_coe sFin)).symm
  let gen : Fin m → A₀ := fun i => (eIdx i).1
  let φ : MvPolynomial (Fin m) k →ₐ[k] A₀ := MvPolynomial.aeval gen
  have hφ_surj : Function.Surjective φ := by
    intro a
    have ha : a ∈ Algebra.adjoin k (sFin : Set A₀) := by rw [hsFin]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      refine ⟨MvPolynomial.X (eIdx.symm ⟨x, hx⟩), ?_⟩
      simp [φ, gen]
    · intro c; exact ⟨MvPolynomial.C c, by simp [φ]⟩
    · rintro x y _ _ ⟨px, rfl⟩ ⟨py, rfl⟩; exact ⟨px + py, map_add φ px py⟩
    · rintro x y _ _ ⟨px, rfl⟩ ⟨py, rfl⟩; exact ⟨px * py, map_mul φ px py⟩
  let I : Ideal (MvPolynomial (Fin m) k) := RingHom.ker φ.toRingHom
  have : IsNoetherianRing (MvPolynomial (Fin m) k) := inferInstance
  obtain ⟨G, hG_span⟩ := I.fg_of_isNoetherianRing
  let C : Finset k := G.biUnion fun f => f.support.image f.coeff
  obtain ⟨k₀, hcnt_k₀, hC_sub, hfg⟩ := exists_countable_separating_subfield C
  let A₀' : Subalgebra k₀ F := Algebra.adjoin k₀ (Set.range fun i : Fin m => (gen i : F))
  let F₀ : IntermediateField k₀ F := IntermediateField.adjoin k₀ (Set.range fun i : Fin m => (gen i : F))
  have hA₀'_le_F₀ : A₀' ≤ F₀.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin k₀ _
  have hA₀'_le_A₀ : (A₀' : Set F) ⊆ (A₀ : Set F) := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩; exact (gen i).2
    · intro c; exact A₀.algebraMap_mem (c : k)
    · intro x y _ _ hx hy; exact A₀.add_mem hx hy
    · intro x y _ _ hx hy; exact A₀.mul_mem hx hy
  let φ₀ : MvPolynomial (Fin m) k₀ →ₐ[k₀] A₀' :=
    MvPolynomial.aeval fun i : Fin m =>
      (⟨(gen i : F), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : A₀')
  have hφ₀_surj : Function.Surjective φ₀ := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩; exact ⟨MvPolynomial.X i, by simp [φ₀]⟩
    · intro c
      refine ⟨MvPolynomial.C c, Subtype.ext ?_⟩
      simp [φ₀]
    · rintro x y _ _ ⟨px, hpx⟩ ⟨py, hpy⟩
      refine ⟨px + py, Subtype.ext ?_⟩
      change ((φ₀ (px + py) : A₀') : F) = x + y
      rw [map_add]
      exact congrArg₂ (· + ·) (congrArg Subtype.val hpx) (congrArg Subtype.val hpy)
    · rintro x y _ _ ⟨px, hpx⟩ ⟨py, hpy⟩
      refine ⟨px * py, Subtype.ext ?_⟩
      change ((φ₀ (px * py) : A₀') : F) = x * y
      rw [map_mul]
      exact congrArg₂ (· * ·) (congrArg Subtype.val hpx) (congrArg Subtype.val hpy)
  have hcnt_A₀' : Countable A₀' := by
    have hcnt_mv : Countable (MvPolynomial (Fin m) k₀) := by
      let toF : MvPolynomial (Fin m) k₀ → ((Fin m →₀ ℕ) →₀ k₀) := fun p =>
        Finsupp.onFinset p.support (fun d => p.coeff d) (fun d hd => MvPolynomial.mem_support_iff.mpr hd)
      have htoF_inj : Function.Injective toF := by
        intro p q hpq
        ext d
        have h1 := congrArg (fun f => f d) hpq
        simpa [toF] using h1
      exact htoF_inj.countable
    exact Function.Surjective.countable hφ₀_surj
  have hF₀_frac : ∀ x : F₀, ∃ a b : A₀', (b : F) ≠ 0 ∧ (b : F) * (x : F) = (a : F) := by
    let S : IntermediateField k₀ F :=
      { carrier := { x : F | ∃ (a b : A₀'), (b : F) ≠ 0 ∧ (b : F) * x = (a : F) }
        mul_mem' := by
          rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast
          calc ((b₁ : F) * (b₂ : F)) * (x * y) = ((b₁ : F) * x) * ((b₂ : F) * y) := by ring
            _ = (a₁ : F) * (a₂ : F) := by rw [h₁, h₂]
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast
          calc ((b₁ : F) * (b₂ : F)) * (x + y)
              = ((b₁ : F) * x) * (b₂ : F) + ((b₂ : F) * y) * (b₁ : F) := by ring
            _ = (a₁ : F) * (b₂ : F) + (a₂ : F) * (b₁ : F) := by rw [h₁, h₂]
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro x ⟨a, b, hb, h⟩
          by_cases hx : x = 0
          · subst hx; exact ⟨0, 1, one_ne_zero, by simp⟩
          · have ha0 : (a : F) ≠ 0 := by rw [← h]; exact mul_ne_zero hb hx
            refine ⟨b, a, ha0, ?_⟩
            calc (a : F) * x⁻¹ = ((b : F) * x) * x⁻¹ := by rw [h]
              _ = (b : F) := by rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
        algebraMap_mem' := fun c => ⟨algebraMap k₀ A₀' c, 1, one_ne_zero, by simp⟩ }
    have hleS : F₀ ≤ S := IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ =>
      ⟨⟨(gen i : F), Algebra.subset_adjoin ⟨i, rfl⟩⟩, 1, one_ne_zero, by simp [hi]⟩
    intro x
    exact hleS x.2
  have hcnt_F₀ : Countable F₀ := by
    let surj : A₀' × A₀' → F₀ := fun p =>
      ⟨(p.1 : F) / (p.2 : F), F₀.div_mem (hA₀'_le_F₀ p.1.2) (hA₀'_le_F₀ p.2.2)⟩
    have hsurj : Function.Surjective surj := by
      intro x
      obtain ⟨a, b, hb0, hab⟩ := hF₀_frac x
      refine ⟨(a, b), Subtype.ext ?_⟩
      change (a : F) / (b : F) = (x : F)
      rw [← hab, mul_div_cancel_left₀ _ hb0]
    exact Function.Surjective.countable hsurj
  have hEss_F₀ : Algebra.EssFiniteType k₀ F₀ := by
    rw [IntermediateField.essFiniteType_iff]
    refine ⟨Finset.univ.image fun i : Fin m => (gen i : F), ?_⟩
    simp [F₀]
  let I₀ : Ideal (MvPolynomial (Fin m) k₀) := RingHom.ker φ₀.toRingHom
  let jPoly : MvPolynomial (Fin m) k₀ →+* MvPolynomial (Fin m) k :=
    MvPolynomial.map (algebraMap k₀ k)
  let ιA₀' : A₀' →ₐ[k₀] A₀ :=
    { toFun := fun a => ⟨(a : F), hA₀'_le_A₀ a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hφ_comp : ∀ p : MvPolynomial (Fin m) k₀, φ (jPoly p) = ιA₀' (φ₀ p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      apply Subtype.ext
      change (φ (MvPolynomial.map (algebraMap k₀ k) (MvPolynomial.C c)) : F) =
        (φ₀ (MvPolynomial.C c) : F)
      rw [MvPolynomial.map_C]
      simp [φ, φ₀]
      rfl
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, map_add, h₁, h₂]
    | mul_X p₁ i h₁ =>
      rw [map_mul, map_mul, map_mul, map_mul, h₁]
      congr 1
      apply Subtype.ext
      change (φ (MvPolynomial.map (algebraMap k₀ k) (MvPolynomial.X i)) : F) =
        (φ₀ (MvPolynomial.X i) : F)
      rw [MvPolynomial.map_X]
      simp [φ, φ₀]
  have hI_eq_map : I₀.map jPoly = I := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change φ (jPoly p) = 0
      rw [hφ_comp]
      have hp0 : φ₀ p = 0 := hp
      rw [hp0, map_zero]
    · rw [← hG_span, Ideal.span_le]
      intro f hfG
      have hcoeff : ∀ d : Fin m →₀ ℕ, f.coeff d ∈ k₀ := by
        intro d
        by_cases hd : d ∈ f.support
        · exact hC_sub (Finset.mem_coe.mpr
            (Finset.mem_biUnion.mpr ⟨f, hfG, Finset.mem_image_of_mem f.coeff hd⟩))
        · rw [MvPolynomial.notMem_support_iff.mp hd]
          exact k₀.zero_mem
      let f₀ : MvPolynomial (Fin m) k₀ :=
        ∑ d ∈ f.support, MvPolynomial.monomial d ⟨f.coeff d, hcoeff d⟩
      have hf₀_map : jPoly f₀ = f := by
        dsimp only [f₀, jPoly]
        rw [map_sum]
        conv_rhs => rw [f.as_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [MvPolynomial.map_monomial]
        rfl
      have hf₀_mem : f₀ ∈ I₀ := by
        rw [RingHom.mem_ker]
        apply Subtype.ext
        have h1 : ιA₀' (φ₀ f₀) = φ f := by rw [← hf₀_map, hφ_comp]
        have hfI : f ∈ I := by rw [← hG_span]; exact Ideal.subset_span hfG
        have hf0 : φ f = 0 := hfI
        rw [hf0] at h1
        exact congrArg (fun a : A₀ => (a : F)) h1
      rw [← hf₀_map]
      exact Ideal.mem_map_of_mem jPoly hf₀_mem
  have hμA_inj := tensor_lift_injective_of_mvPoly_ker m ιA₀' φ₀ hφ₀_surj φ hφ_surj hφ_comp hI_eq_map
  have hμF_inj :=
    tensor_field_lift_injective A₀' F₀ hA₀'_le_F₀ A₀ ιA₀' (fun _ => rfl) hF₀_frac hμA_inj
  have htr₀ : Algebra.trdeg k₀ F₀ ≤ 3 := (trdeg_le_of_tensor_injective hμF_inj).trans hF
  have hgenF : IntermediateField.adjoin k (Set.range (algebraMap F₀ F)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A₀) x
    have hA₀_sub : ∀ y : A₀, (y : F) ∈ IntermediateField.adjoin k (Set.range (algebraMap F₀ F)) := by
      intro y
      have hy : y ∈ Algebra.adjoin k (sFin : Set A₀) := by rw [hsFin]; trivial
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
      · intro z hz
        have hmem : (z : F) ∈ F₀ :=
          IntermediateField.subset_adjoin k₀ _ ⟨eIdx.symm ⟨z, hz⟩, by simp [gen]⟩
        exact IntermediateField.subset_adjoin k _ ⟨⟨(z : F), hmem⟩, rfl⟩
      · intro c; exact IntermediateField.algebraMap_mem _ c
      · intro u v _ _ hu hv; exact add_mem hu hv
      · intro u v _ _ hu hv; exact mul_mem hu hv
    have hb0 : ((b : A₀) : F) ≠ 0 := fun h0 =>
      (mem_nonZeroDivisors_iff_ne_zero.mp b.2) (Subtype.ext h0)
    have hx_eq : x = (a : F) / ((b : A₀) : F) := by
      have hF' : x * ((b : A₀) : F) = (a : F) := hab
      rw [← hF', mul_div_cancel_right₀ _ hb0]
    rw [hx_eq]
    exact div_mem (hA₀_sub a) (hA₀_sub b.1)
  have hLU₀ : (𝒪.comap (algebraMap F₀ F)).HasLocalUniformization k₀ :=
    local_uniformization_of_trdeg_le_three_of_countable h1 h2 k₀ F₀
      (𝒪.comap (algebraMap F₀ F)) (fun c => hk (c : k)) htr₀
  exact ascend_uniformization_of_separating (k₀ := k₀) (F₀ := F₀) 𝒪 hk hμF_inj hgenF hfg hLU₀

end OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R3
