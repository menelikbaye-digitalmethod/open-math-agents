import OMAStatements.S_mo_499901
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.Finiteness.Basic

open nonZeroDivisors
open scoped BigOperators

namespace OMA.S_mo_499901

open MonoidAlgebra

section GroupAlgebra

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
  [IsScalarTower K (MonoidAlgebra K G) V]

omit [Group G] in
private theorem sum_single_coeff (a : MonoidAlgebra K G) :
    (∑ g : G, single g (a.coeff g)) = a := by
  classical
  ext g
  simp [coeff_sum, coeff_single]

/-- Package the orbit of each functional as the coefficients of a group algebra element. -/
private noncomputable def orbitMap {n : ℕ} (φ : Fin n → V →ₗ[K] K) :
    V →ₗ[MonoidAlgebra K G] (Fin n → MonoidAlgebra K G) := by
  classical
  let f : V → Fin n → MonoidAlgebra K G := fun x i =>
    ofCoeff (Finsupp.equivFunOnFinite.symm fun g => φ i (of K G g⁻¹ • x))
  have hf (x : V) (i : Fin n) (g : G) :
      (f x i).coeff g = φ i (of K G g⁻¹ • x) := by simp [f]
  have hadd (x y : V) : f (x + y) = f x + f y := by
    ext i g
    simp [hf, smul_add]
  have hsmul (c : K) (x : V) : f (c • x) = c • f x := by
    ext i g
    simp only [hf, Pi.smul_apply, coeff_smul_apply]
    rw [smul_comm (of K G g⁻¹) c x, map_smul]
  refine ⟨⟨f, hadd⟩, fun a x => ?_⟩
  change f (a • x) = a • f x
  refine MonoidAlgebra.induction_on (motive := fun a => f (a • x) = a • f x)
    a (fun h => ?_) (fun a b ha hb => ?_)
    (fun c a ha => ?_)
  · ext i g
    change (f (of K G h • x) i).coeff g = (of K G h * f x i).coeff g
    rw [hf]
    change φ i (of K G g⁻¹ • (of K G h • x)) = (single h (1 : K) * f x i).coeff g
    rw [coeff_single_mul_apply, one_mul, hf]
    congr 1
    rw [smul_smul, ← map_mul, mul_inv_rev, inv_inv]
  · rw [add_smul, hadd, ha, hb, add_smul]
  · rw [smul_assoc, hsmul, ha, smul_assoc]

@[simp] private theorem orbitMap_coeff {n : ℕ} (φ : Fin n → V →ₗ[K] K)
    (x : V) (i : Fin n) (g : G) :
    (orbitMap φ x i).coeff g = φ i (of K G g⁻¹ • x) := by
  classical
  simp [orbitMap]

private theorem orbitMap_reconstruct {n : ℕ} (v : Fin n → V) (φ : Fin n → V →ₗ[K] K)
    (x : V) :
    Fintype.linearCombination (MonoidAlgebra K G) v (orbitMap φ x) =
      ∑ i, ∑ g : G, φ i (of K G g⁻¹ • x) • (of K G g • v i) := by
  rw [Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_single_coeff (orbitMap φ x i), Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro g _
  rw [orbitMap_coeff]
  have hs (c : K) : MonoidAlgebra.single g c = c • of K G g := by
    ext h
    simp [MonoidAlgebra.of_apply, coeff_single]
  rw [hs, smul_assoc]

end GroupAlgebra

section Forms

variable {R F G V : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] [Group G] [Fintype G] [AddCommGroup V]
  [Module R V] [Module F V] [Module (MonoidAlgebra F G) V]
  [IsScalarTower R F V] [IsScalarTower F (MonoidAlgebra F G) V]

private noncomputable abbrev coefficientMap :=
  MonoidAlgebra.mapRingHom G (algebraMap R F)

private noncomputable def mapCoefficients {n : ℕ} (y : Fin n → MonoidAlgebra R G) :
    Fin n → MonoidAlgebra F G :=
  fun i => coefficientMap (y i)

omit [Fintype G] in
private theorem mapCoefficients_injective {n : ℕ} :
    Function.Injective (mapCoefficients (R := R) (F := F) (G := G) (n := n)) := by
  intro x y h
  ext i g
  apply IsFractionRing.injective R F
  have he := congrArg (fun z : Fin n → MonoidAlgebra F G => (z i).coeff g) h
  simpa [mapCoefficients, coefficientMap] using he

omit [IsDomain R] [IsFractionRing R F] in
private theorem exists_integral_coefficients {n : ℕ} (y : Fin n → MonoidAlgebra F G)
    (hy : ∀ i g, (y i).coeff g ∈ Set.range (algebraMap R F)) :
    ∃ z : Fin n → MonoidAlgebra R G, mapCoefficients z = y := by
  classical
  choose c hc using hy
  refine ⟨fun i => ofCoeff (Finsupp.equivFunOnFinite.symm (c i)), ?_⟩
  ext i g
  simpa [mapCoefficients, coefficientMap] using hc i g

omit [IsDomain R] [IsFractionRing R F] [Fintype G] in
private theorem mapCoefficients_add {n : ℕ} (x y : Fin n → MonoidAlgebra R G) :
    mapCoefficients (F := F) (x + y) = mapCoefficients x + mapCoefficients y := by
  funext i
  simp [mapCoefficients]

omit [IsDomain R] [IsFractionRing R F] [Fintype G] in
private theorem mapCoefficients_smul {n : ℕ} (a : MonoidAlgebra R G)
    (x : Fin n → MonoidAlgebra R G) :
    mapCoefficients (F := F) (a • x) = coefficientMap (F := F) a • mapCoefficients x := by
  funext i
  simp [mapCoefficients, smul_eq_mul]

omit [IsDomain R] [IsFractionRing R F] [Fintype G] [Module R V] [Module F V]
  [IsScalarTower R F V] [IsScalarTower F (MonoidAlgebra F G) V] in
private theorem combination_mapCoefficients {n : ℕ} (v : Fin n → V)
    (y : Fin n → MonoidAlgebra R G) :
    letI := restrictedGroupModule R F G V
    Fintype.linearCombination (MonoidAlgebra F G) v (mapCoefficients y) =
      Fintype.linearCombination (MonoidAlgebra R G) v y := rfl

private theorem projectiveForm_iff_frame :
    HasProjectiveForm R F G V ↔ HasIntegralOrbitFrame R F G V := by
  classical
  let := restrictedGroupModule R F G V
  let := restrictedGroupTower R F G V
  let : IsScalarTower R (MonoidAlgebra F G) V := IsScalarTower.to₁₃₄ R F _ V
  unfold HasProjectiveForm HasIntegralOrbitFrame
  constructor
  · rintro ⟨L, hfinite, hprojective, hlocal⟩
    let inc : L →ₗ[R] V := L.subtype.restrictScalars R
    let : IsLocalizedModule R⁰ inc := hlocal
    let : IsLocalizedModule R⁰ (LinearMap.id : F →ₗ[R] F) :=
      isLocalizedModule_id R⁰ F F
    let := hfinite
    let := hprojective
    obtain ⟨n, w, hw⟩ := Module.Finite.exists_fin (R := MonoidAlgebra R G) (M := L)
    let q := Fintype.linearCombination (MonoidAlgebra R G) w
    have hq : Function.Surjective q :=
      (span_range_eq_top_iff_surjective_fintypeLinearCombination _ _).mp hw
    obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
    let coeffAtOne : MonoidAlgebra R G →ₗ[R] R :=
      (Finsupp.lapply 1).comp (coeffLinearEquiv R).toLinearMap
    let c (i : Fin n) : L →ₗ[R] F :=
      (Algebra.linearMap R F).comp (coeffAtOne.comp
        (((LinearMap.proj i).comp s).restrictScalars R))
    let φ (i : Fin n) :=
      IsLocalizedModule.mapExtendScalars R⁰ inc (LinearMap.id : F →ₗ[R] F) F (c i)
    have hφ (i : Fin n) (y : L) :
        φ i (inc y) = algebraMap R F ((s y i).coeff 1) := by
      change (IsLocalizedModule.map R⁰ inc (LinearMap.id : F →ₗ[R] F) (c i)) (inc y) = _
      rw [IsLocalizedModule.map_apply]
      rfl
    have hinc (g : G) (y : L) :
        inc (of R G g • y) = of F G g • inc y := by
      change coefficientMap (R := R) (F := F) (of R G g) • (y : V) = _
      simp [coefficientMap, MonoidAlgebra.of_apply, inc]
    have horbit (y : L) : orbitMap φ (inc y) = mapCoefficients (s y) := by
      ext i g
      rw [orbitMap_coeff, ← hinc, hφ]
      have hshift : s (of R G g⁻¹ • y) i = of R G g⁻¹ * s y i := by
        rw [map_smul]
        rfl
      rw [hshift]
      simp [mapCoefficients, coefficientMap, MonoidAlgebra.of_apply]
    let v (i : Fin n) := inc (w i)
    refine ⟨n, v, φ, ?_, ?_⟩
    · intro i j g
      rw [show v j = inc (w j) from rfl, ← hinc, hφ]
      exact Set.mem_range_self _
    · intro x
      rw [← orbitMap_reconstruct]
      let qF := Fintype.linearCombination (MonoidAlgebra F G) v
      have hrec : ((qF.comp (orbitMap φ)).restrictScalars R : V →ₗ[R] V) =
          LinearMap.id := by
        apply IsLocalizedModule.linearMap_ext R⁰ inc inc
        ext y
        change qF (orbitMap φ (inc y)) = inc y
        rw [horbit, combination_mapCoefficients]
        have h := LinearMap.congr_fun hs y
        change q (s y) = y at h
        calc
          Fintype.linearCombination (MonoidAlgebra R G) v (s y) = L.subtype (q (s y)) := by
            simp [v, q, inc, Fintype.linearCombination_apply, map_sum]
          _ = inc y := congrArg inc h
      exact LinearMap.congr_fun hrec x
  · rintro ⟨n, v, φ, hintegral, hframe⟩
    let q := Fintype.linearCombination (MonoidAlgebra R G) v
    let qF := Fintype.linearCombination (MonoidAlgebra F G) v
    let L := LinearMap.range q
    let inc : L →ₗ[R] V := L.subtype.restrictScalars R
    let τ := orbitMap (G := G) φ
    have hτ (x : V) : qF (τ x) = x := by
      rw [show qF (τ x) = _ from orbitMap_reconstruct v φ x, hframe]
    have hg (i : Fin n) : ∃ z : Fin n → MonoidAlgebra R G, mapCoefficients z = τ (v i) := by
      apply exists_integral_coefficients
      intro j g
      simpa [τ] using hintegral j i g⁻¹
    choose w hw using hg
    have hrange (x : L) : ∃ z : Fin n → MonoidAlgebra R G, mapCoefficients z = τ (x : V) := by
      obtain ⟨a, ha⟩ := x.property
      refine ⟨Fintype.linearCombination (MonoidAlgebra R G) w a, ?_⟩
      rw [← ha]
      funext j
      change coefficientMap
        ((Fintype.linearCombination (MonoidAlgebra R G) w a) j) =
        (τ (q a)) j
      simp only [q, Fintype.linearCombination_apply, map_sum, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, map_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [show coefficientMap (w i j) = τ (v i) j from congrFun (hw i) j]
      exact (congrFun (τ.map_smul (coefficientMap (a i)) (v i)) j).symm
    choose lift hlift using hrange
    let s : L →ₗ[MonoidAlgebra R G] (Fin n → MonoidAlgebra R G) :=
      ⟨⟨lift, fun x y => mapCoefficients_injective (F := F) (by
          rw [hlift, mapCoefficients_add, hlift, hlift]
          exact τ.map_add _ _)⟩,
        fun a x => mapCoefficients_injective (F := F) (by
          rw [hlift, RingHom.id_apply, mapCoefficients_smul, hlift]
          exact τ.map_smul (coefficientMap a) _)⟩
    have hsplit : q.rangeRestrict.comp s = LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change q (lift x) = (x : V)
      rw [← combination_mapCoefficients (F := F) v, hlift]
      exact hτ x
    refine ⟨L, Module.Finite.iff_fg.mpr ?_, Module.Projective.of_split s q.rangeRestrict hsplit,
      ?_⟩
    · change (Fintype.linearCombination (MonoidAlgebra R G) v).range.FG
      rw [Fintype.range_linearCombination]
      exact Submodule.fg_span (Set.finite_range v)
    · change IsLocalizedModule R⁰ inc
      refine ⟨?_, ?_, ?_⟩
      · exact (isLocalizedModule_id R⁰ V F).map_units
      · intro x
        obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (S := F) R⁰
          (fun k : Fin n × G => (τ x k.1).coeff k.2)
        have hcoeff (i : Fin n) (g : G) :
            ((algebraMap R F (a : R) • τ x) i).coeff g ∈ Set.range (algebraMap R F) := by
          simpa [IsLocalization.IsInteger, Algebra.smul_def] using ha (i, g)
        obtain ⟨z, hz⟩ := exists_integral_coefficients _ hcoeff
        refine ⟨(q.rangeRestrict z, a), ?_⟩
        change (a : R) • x = q z
        rw [← algebraMap_smul F, ← combination_mapCoefficients (F := F) v, hz]
        change algebraMap R F (a : R) • x = qF (algebraMap R F (a : R) • τ x)
        rw [qF.map_smul_of_tower, hτ]
      · intro x y h
        have e : x = y := Subtype.ext h
        exact ⟨1, congrArg (fun z => (1 : R⁰) • z) e⟩

end Forms

end OMA.S_mo_499901

theorem OMA.solution : type_of% @OMA.S_mo_499901.main := by
  intros
  exact OMA.S_mo_499901.projectiveForm_iff_frame
