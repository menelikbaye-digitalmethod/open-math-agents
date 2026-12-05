import OMAStatements.S_mo_86883
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.Algebra.Field.Equiv
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.FiniteStability
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Finiteness.Defs

namespace OMA.S_mo_86883

open PowerSeries
open scoped BigOperators

private theorem coeff_subst_range {R : Type*} [CommRing R]
    (f u : PowerSeries R) (hu : constantCoeff u = 0) (n : ℕ) :
    coeff n (f.subst u) = ∑ j ∈ Finset.range (n + 1), coeff j f * coeff n (u ^ j) := by
  rw [coeff_subst' (.of_constantCoeff_zero' hu), finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · simp [smul_eq_mul]
  intro j hj
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hj'
  have hz : coeff n (u ^ j) = 0 := coeff_of_lt_order _ <|
    lt_of_lt_of_le (by exact_mod_cast (show n < j by omega))
      (le_order_pow_of_constantCoeff_eq_zero j hu)
  simp [Function.mem_support, hz] at hj

private theorem pure_subst {R : Type*} [CommRing R] (u f : PowerSeries R)
    (hu : constantCoeff u = 0) :
    (f.map (TrivSqZeroExt.inlHom R R)).subst (u.map (TrivSqZeroExt.inlHom R R)) =
      (f.subst u).map (TrivSqZeroExt.inlHom R R) := by
  symm
  exact map_subst (.of_constantCoeff_zero' hu) f

private noncomputable def splitSeries {R : Type*} [CommRing R]
    (f g : PowerSeries R) : PowerSeries (TrivSqZeroExt R R) :=
  f.map (TrivSqZeroExt.inlHom R R) + C (TrivSqZeroExt.inr 1) * g.map (TrivSqZeroExt.inlHom R R)

private theorem coeff_splitSeries {R : Type*} [CommRing R] (f g : PowerSeries R) (n : ℕ) :
    coeff n (splitSeries f g) = TrivSqZeroExt.inl (coeff n f) + TrivSqZeroExt.inr (coeff n g) := by
  apply TrivSqZeroExt.ext <;> simp [splitSeries, coeff_C_mul, TrivSqZeroExt.snd_mul]

private theorem splitSeries_mul {R : Type*} [CommRing R] (f g u v : PowerSeries R) :
    splitSeries f g * splitSeries u v = splitSeries (f * u) (f * v + g * u) := by
  let e : PowerSeries (TrivSqZeroExt R R) := C (TrivSqZeroExt.inr 1)
  have he : e * e = 0 := by simp [e, ← map_mul, TrivSqZeroExt.inr_mul_inr]
  simp only [splitSeries, map_mul, map_add]
  let a := f.map (TrivSqZeroExt.inlHom R R)
  let b := g.map (TrivSqZeroExt.inlHom R R)
  let x := u.map (TrivSqZeroExt.inlHom R R)
  let y := v.map (TrivSqZeroExt.inlHom R R)
  change (a + e * b) * (x + e * y) = a * x + e * (a * y + b * x)
  calc
    _ = a * x + e * (a * y + b * x) + (e * e) * (b * y) := by ring
    _ = _ := by rw [he, zero_mul, add_zero]

private theorem splitSeries_pow_succ {R : Type*} [CommRing R] (u v : PowerSeries R) (j : ℕ) :
    splitSeries u v ^ (j + 1) = splitSeries (u ^ (j + 1)) ((j + 1 : R) • (u ^ j * v)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (splitSeries u v), ih, splitSeries_mul]
    congr 1
    simp only [Nat.cast_succ, Algebra.smul_def, map_add, map_one, pow_succ u j]
    ring

private theorem splitSeries_X_subst {R : Type*} [CommRing R] (u v : PowerSeries R)
    (hu : constantCoeff u = 0) :
    (splitSeries X v).subst (splitSeries u 0) = splitSeries u (v.subst u) := by
  have h : HasSubst (splitSeries u 0) := .of_constantCoeff_zero' (by
    rw [← coeff_zero_eq_constantCoeff, coeff_splitSeries]
    simp [coeff_zero_eq_constantCoeff, hu])
  have h' : splitSeries u 0 = u.map (TrivSqZeroExt.inlHom R R) := by simp [splitSeries]
  change (X.map (TrivSqZeroExt.inlHom R R) + C (TrivSqZeroExt.inr 1) *
    v.map (TrivSqZeroExt.inlHom R R)).subst (splitSeries u 0) = _
  rw [subst_add h, subst_mul h, map_X, subst_X h, subst_C, h', pure_subst _ _ hu]
  rfl

private theorem subst_splitSeries_X {R : Type*} [CommRing R] (u v : PowerSeries R)
    (hv : constantCoeff v = 0) :
    (splitSeries u 0).subst (splitSeries X v) = splitSeries u (derivative R u * v) := by
  have h : constantCoeff (splitSeries X v) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_splitSeries]
    simp [coeff_zero_eq_constantCoeff, hv]
  apply PowerSeries.ext
  intro n
  have q (j : ℕ) : coeff j (splitSeries u 0) = TrivSqZeroExt.inl (coeff j u) := by
    simp [coeff_splitSeries]
  have pf (j : ℕ) : (coeff n (splitSeries X v ^ j)).fst = coeff n ((X : PowerSeries R) ^ j) := by
    cases j with
    | zero => simp only [pow_zero, coeff_one]; split_ifs <;> rfl
    | succ j => simp [splitSeries_pow_succ, coeff_splitSeries, TrivSqZeroExt.fst_add]
  have pz : (coeff n (splitSeries X v ^ 0)).snd = 0 := by
    simp only [pow_zero, coeff_one]
    split_ifs <;> rfl
  have ps (j : ℕ) : (coeff n (splitSeries X v ^ (j + 1))).snd =
      coeff n ((j + 1 : R) • ((X : PowerSeries R) ^ j * v)) := by
    simp [splitSeries_pow_succ, coeff_splitSeries, TrivSqZeroExt.snd_add]
  apply TrivSqZeroExt.ext
  · rw [coeff_subst_range _ _ h, coeff_splitSeries, TrivSqZeroExt.fst_sum]
    simp_rw [q, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, pf]
    rw [← coeff_subst_range _ _ constantCoeff_X, X_subst]
    simp [TrivSqZeroExt.fst_add]
  · rw [coeff_subst_range _ _ h, coeff_splitSeries, TrivSqZeroExt.snd_sum, Finset.sum_range_succ']
    simp only [q, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      add_zero, pz, smul_zero, ps, zero_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inr]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    simp only [Nat.sub_self, coeff_zero_eq_constantCoeff, hv, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [coeff_smul, coeff_X_pow_mul', if_pos (Nat.le_of_lt (Finset.mem_range.mp hj)), coeff_derivative]
    simp [smul_eq_mul, mul_assoc]

open scoped TensorProduct

private noncomputable def pointAt {K B : Type} [Field K] [IsAlgClosed K] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (m : Ideal B) [m.IsMaximal] : B →ₐ[K] K := by
  letI := Ideal.Quotient.field m
  letI := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  exact (IsAlgClosed.lift : (B ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)

private theorem pointAt_eq_zero_iff {K B : Type} [Field K] [IsAlgClosed K] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (m : Ideal B) [m.IsMaximal] (x : B) :
    pointAt (K := K) m x = 0 ↔ x ∈ m := by
  letI := Ideal.Quotient.field m
  letI := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  let e : (B ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  change e (Ideal.Quotient.mk m x) = 0 ↔ x ∈ m
  constructor
  · intro hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact e.injective (show e (Ideal.Quotient.mk m x) = e 0 from hx.trans (map_zero e).symm)
  · intro hx
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

private theorem zero_of_points {K B : Type} [Field K] [IsAlgClosed K] [CommRing B] [IsDomain B]
    [Algebra K B] [Algebra.FiniteType K B] (a : B) (h : ∀ φ : B →ₐ[K] K, φ a = 0) : a = 0 := by
  letI := isJacobsonRing_of_finiteType (A := K) (B := B)
  suffices a ∈ (⊥ : Ideal B).jacobson by
    rw [← Ideal.radical_eq_jacobson] at this
    change a ∈ nilradical B at this
    simpa [nilradical_eq_zero] using this
  rw [Ideal.jacobson, Ideal.mem_sInf]
  rintro m ⟨_, hm⟩
  exact (pointAt_eq_zero_iff (K := K) m a).mp (h _)

private theorem constant_of_finite_values {K B : Type} [Field K] [IsAlgClosed K]
    [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    (a : B) (s : Finset K) (h : ∀ φ : B →ₐ[K] K, φ a ∈ s) :
    ∃ c : K, a = algebraMap K B c := by
  classical
  have hz : ∏ c ∈ s, (a - algebraMap K B c) = 0 := by
    apply zero_of_points (K := K)
    intro φ
    rw [map_prod]
    exact Finset.prod_eq_zero (h φ) (by simp)
  obtain ⟨c, _, hc⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨c, sub_eq_zero.mp hc⟩

private theorem infinite_points_of_not_field {K B : Type} [Field K] [IsAlgClosed K]
    [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    (hB : ¬ IsField B) : Infinite (B →ₐ[K] K) := by
  classical
  by_contra! h
  letI : Fintype (B →ₐ[K] K) := Fintype.ofFinite _
  have hsurj : Function.Surjective (algebraMap K B) := by
    intro a
    obtain ⟨c, hc⟩ := constant_of_finite_values a (Finset.univ.image fun φ : B →ₐ[K] K => φ a)
      (fun φ => Finset.mem_image.mpr ⟨φ, Finset.mem_univ _, rfl⟩)
    exact ⟨c, hc.symm⟩
  exact hB ((RingEquiv.ofBijective (algebraMap K B) ⟨(algebraMap K B).injective, hsurj⟩).symm.toMulEquiv.isField (Field.toIsField K))

open PowerSeries
open scoped PowerSeries.WithPiTopology

private theorem finite_substitutions_fixing {K : Type} [Field K] (r : PowerSeries K)
    (hr : r ≠ 0) (hr₀ : constantCoeff r = 0) :
    Set.Finite {u : PowerSeries K | constantCoeff u = 0 ∧ r.subst u = r} := by
  classical
  let D := PowerSeries K
  let F : PowerSeries D := r.map C - C r
  letI : IsAdicComplete (IsLocalRing.maximalIdeal D) D := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  have hF : F.map (IsLocalRing.residue D) ≠ 0 := by
    intro h
    have hz := congrArg (coeff r.order.toNat) h
    have hpos : r.order.toNat ≠ 0 := by
      intro hh
      exact coeff_order hr (by rw [hh, coeff_zero_eq_constantCoeff, hr₀])
    have hconst : IsLocalRing.residue D (C (coeff r.order.toNat r)) ≠ 0 := by
      intro hh
      have hm : C (coeff r.order.toNat r) ∈ IsLocalRing.maximalIdeal D := by
        rw [← IsLocalRing.ker_residue]
        exact hh
      rw [← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker, constantCoeff_C] at hm
      exact coeff_order hr hm
    have := (show IsLocalRing.residue D (C (coeff r.order.toNat r)) = 0 from by
      simpa [F, coeff_map, coeff_C, hpos] using hz)
    exact hconst this
  obtain ⟨P, q, hP⟩ := F.exists_isWeierstrassFactorization hF
  have hPne : P ≠ 0 := by
    rintro rfl
    exact hF (by simp [hP.eq_mul])
  refine (Polynomial.finite_setOfPred_isRoot hPne).subset ?_
  intro u hu
  letI : UniformSpace K := ⊥
  letI : DiscreteUniformity K := ⟨rfl⟩
  letI : DiscreteTopology K := inferInstance
  letI : ContinuousSMul K D := DiscreteTopology.instContinuousSMul K D
  have hs : HasSubst u := .of_constantCoeff_zero' hu.1
  have he : HasEval u := hs.hasEval
  have hh := PowerSeries.hasSum_aeval (R := D) he (r.map C)
  have hh' := PowerSeries.hasSum_aeval (R := K) he r
  have hm : PowerSeries.aeval (R := D) he (r.map C) = r.subst u := by
    rw [← PowerSeries.coe_substAlgHom hs, PowerSeries.substAlgHom_eq_aeval]
    apply HasSum.unique hh
    convert hh' using 1
    ext n
    simp [D, coeff_map, Algebra.smul_def]
  have hzero : PowerSeries.aeval (R := D) he F = 0 := by
    rw [show F = r.map C - C r by rfl, map_sub, hm, hu.2, PowerSeries.coe_aeval, eval₂_C]
    simp
  rw [hP.eq_mul, map_mul, PowerSeries.aeval_coe] at hzero
  have hq := hP.isUnit.map (PowerSeries.aeval (R := D) he)
  have hPzero := (mul_eq_zero.mp hzero).resolve_right hq.ne_zero
  simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hPzero

open PowerSeries

variable {k A R S : Type} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

private abbrev Points (k : Type) (A R : Type) [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing R] [Algebra k R] := WithConv (A →ₐ[k] R)

private noncomputable def power (N : NottinghamEmbedding k A) (g : Points k A R) : PowerSeries R :=
  N.series.map g.ofConv.toRingHom

private theorem coeff_power (N : NottinghamEmbedding k A) (g : Points k A R) (n : ℕ) :
    coeff n (power N g) = g.ofConv (coeff n N.series) := by simp [power]

private theorem constant_power (N : NottinghamEmbedding k A) (g : Points k A R) :
    constantCoeff (power N g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_power, coeff_zero_eq_constantCoeff, N.constant_zero, map_zero]

private theorem linear_power (N : NottinghamEmbedding k A) (g : Points k A R) :
    coeff 1 (power N g) = 1 := by simp [coeff_power, N.linear_one]

private theorem power_hasSubst (N : NottinghamEmbedding k A) (g : Points k A R) :
    HasSubst (power N g) := .of_constantCoeff_zero' (constant_power N g)

private theorem power_mul (N : NottinghamEmbedding k A) (f g : Points k A R) :
    power N (f * g) = (power N f).subst (power N g) := N.map_mul R f g

private theorem power_one (N : NottinghamEmbedding k A) : power N (1 : Points k A R) = X :=
  N.map_one R

private theorem power_jet_injective (N : NottinghamEmbedding k A) (f g : Points k A R)
    (hfg : ∀ n : Fin N.cutoff, coeff n (power N f) = coeff n (power N g)) : f = g := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext_of_adjoin_eq_top N.generates
  rintro _ ⟨n, rfl⟩
  simpa only [coeff_power] using hfg n

private theorem power_injective (N : NottinghamEmbedding k A) :
    Function.Injective (power N : Points k A R → PowerSeries R) := by
  intro f g h
  exact power_jet_injective N f g fun n => congrArg (coeff n) h

private noncomputable def changeRing (h : R →ₐ[k] S) (f : Points k A R) : Points k A S :=
  WithConv.toConv (h.comp f.ofConv)

private theorem power_changeRing (N : NottinghamEmbedding k A) (h : R →ₐ[k] S) (f : Points k A R) :
    power N (changeRing h f) = (power N f).map h.toRingHom := by
  ext n
  simp [coeff_power, changeRing]

private noncomputable def changeRingHom (h : R →ₐ[k] S) : Points k A R →* Points k A S where
  toFun := changeRing h
  map_one' := by
    apply WithConv.ofConv_injective
    ext a
    simp [changeRing, AlgHom.convOne_def]
  map_mul' f g := WithConv.ofConv_injective (AlgHom.comp_convMul_distrib h f g)

noncomputable local instance pointsGroup : Group (Points k A R) where
  inv f := WithConv.toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom k A))
  inv_mul_cancel f := by
    have h := congrArg (changeRing f.ofConv) (AlgHom.antipode_id_cancel (R := k) (A := A))
    change changeRingHom f.ofConv (_ * _) = changeRingHom f.ofConv 1 at h
    rw [map_mul, map_one] at h
    exact h

private theorem pow_sub_pow_dvd_next {R : Type*} [CommRing R] (u v : PowerSeries R)
    (hu : X ∣ u) (hv : X ∣ v) (n : ℕ) (h : X ^ n ∣ u - v) (j : ℕ) :
    X ^ (n + j) ∣ u ^ (j + 1) - v ^ (j + 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h₁ := mul_dvd_mul ih hu
    have h₂ := mul_dvd_mul (pow_dvd_pow_of_dvd hv (j + 1)) h
    rw [← pow_succ] at h₁
    rw [← pow_add, Nat.add_comm (j + 1) n] at h₂
    have he : (u ^ (j + 1) - v ^ (j + 1)) * u + v ^ (j + 1) * (u - v) =
        u ^ (j + 1 + 1) - v ^ (j + 1 + 1) := by simp only [pow_succ _ (j + 1)]; ring
    rw [← he]
    exact dvd_add h₁ h₂

private theorem subst_agree_right {R : Type*} [CommRing R] (u v w : PowerSeries R)
    (hw : constantCoeff w = 0) (n : ℕ) (h : X ^ n ∣ u - v) :
    X ^ n ∣ u.subst w - v.subst w := by
  have hs : HasSubst w := .of_constantCoeff_zero' hw
  have hw' : X ∣ w := X_dvd_iff.mpr hw
  rw [← subst_sub hs]
  calc
    X ^ n ∣ w ^ n := pow_dvd_pow_of_dvd hw' _
    _ ∣ subst w (u - v) := by
      have hsD := map_dvd (substAlgHom hs) h
      rw [map_pow, coe_substAlgHom, subst_X hs] at hsD
      exact hsD

private theorem subst_raises {R : Type*} [CommRing R] (u f : PowerSeries R)
    (hu : constantCoeff u = 0) (n m : ℕ) (hm : 0 < m)
    (h : X ^ n ∣ u - X) (hf : X ^ m ∣ f) : X ^ (n + (m - 1)) ∣ f.subst u - f := by
  rw [X_pow_dvd_iff] at hf ⊢
  intro i hi
  nth_rw 2 [← X_subst f]
  rw [map_sub, coeff_subst_range _ _ hu, coeff_subst_range _ _ constantCoeff_X,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_sub, ← map_sub]
  by_cases hj : j < m
  · rw [hf j hj, zero_mul]
  · obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
    have ho := pow_sub_pow_dvd_next u X (X_dvd_iff.mpr hu) dvd_rfl n h d
    rw [X_pow_dvd_iff] at ho
    rw [ho i (by omega), mul_zero]

private theorem power_depth_two (N : NottinghamEmbedding k A) (g : Points k A R) :
    X ^ 2 ∣ power N g - X := by
  rw [X_pow_dvd_iff]
  intro j hj
  interval_cases j
  · simp [coeff_zero_eq_constantCoeff, constant_power]
  · simp [linear_power]

private theorem power_comm_depth (N : NottinghamEmbedding k A) (f g : Points k A R)
    (n : ℕ) (hn : 2 ≤ n) (hg : X ^ n ∣ power N g - X) :
    X ^ (n + 1) ∣ power N (f * g * f⁻¹ * g⁻¹) - X := by
  have hf := power_depth_two N f
  let a := power N f - X
  let b := power N g - X
  have ha := subst_raises (power N g) a (constant_power N g) n 2 (by decide) hg hf
  have hb := subst_raises (power N f) b (constant_power N f) 2 n (by omega) hf hg
  rw [show 2 + (n - 1) = n + 1 by omega] at hb
  have hdiff : X ^ (n + 1) ∣ power N (f * g) - power N (g * f) := by
    have hd := dvd_sub ha hb
    convert hd using 1
    simp only [power_mul, a, b, subst_sub (power_hasSubst N _), subst_X (power_hasSubst N _)]
    ring
  have ht := subst_agree_right _ _ _ (constant_power N ((g * f)⁻¹)) _ hdiff
  rw [← power_mul, ← power_mul, mul_inv_cancel, power_one, mul_inv_rev] at ht
  simpa only [mul_assoc] using ht

private def DepthSet (N : NottinghamEmbedding k A) (R : Type) [CommRing R] [Algebra k R]
    (n : ℕ) : Set (Points k A R) := {g | X ^ n ∣ power N g - X}

private theorem depthSet_at_cutoff (N : NottinghamEmbedding k A) :
    (DepthSet N R N.cutoff).Subsingleton := by
  intro f hf g hg
  apply power_jet_injective N f g
  intro n
  change X ^ N.cutoff ∣ power N f - X at hf
  change X ^ N.cutoff ∣ power N g - X at hg
  have h := dvd_sub hf hg
  rw [show power N f - X - (power N g - X) = power N f - power N g by ring,
    X_pow_dvd_iff] at h
  exact sub_eq_zero.mp (by simpa only [map_sub] using h n n.isLt)

private theorem exists_deep_infinite (N : NottinghamEmbedding k A) [Infinite (Points k A R)] :
    ∃ n : ℕ, 2 ≤ n ∧ (DepthSet N R n).Infinite ∧ (DepthSet N R (n + 1)).Finite := by
  classical
  let P := fun m => (DepthSet N R (m + 2)).Finite
  have hex : ∃ m, P m := ⟨N.cutoff, (depthSet_at_cutoff (R := R) N).finite.subset (by
    intro h hh
    exact (pow_dvd_pow X (by omega)).trans hh)⟩
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    have hzero : Nat.find hex = 0 := by omega
    have hh := Nat.find_spec hex
    rw [hzero] at hh
    exact Set.infinite_univ (show (Set.univ : Set (Points k A R)).Finite from hh.subset (by
      intro g _
      exact power_depth_two N g))
  refine ⟨Nat.find hex + 1, by omega, ?_, ?_⟩
  · change ¬ (DepthSet N R (Nat.find hex + 1)).Finite
    simpa only [P, show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega] using
      (Nat.find_min hex (m := Nat.find hex - 1) (by omega))
  · simpa only [P, Nat.add_assoc] using Nat.find_spec hex

set_option maxHeartbeats 650000 in
private theorem central_displacement {k K A B D : Type} [Field k] [Field K] [IsAlgClosed K]
    [Algebra k K] [CommRing A] [HopfAlgebra k A] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B] [Algebra.FiniteType K B]
    [CommRing D] [Algebra k D] [Algebra K D] [IsScalarTower k K D]
    (N : NottinghamEmbedding k A) (b : Points k A B) (n : ℕ) (hn : 2 ≤ n)
    (hf : (DepthSet N K (n + 1)).Finite) (ζ η : B →ₐ[K] D)
    (a : Points k A K) (ha : a ∈ DepthSet N K n) :
    Commute ((changeRing (ζ.restrictScalars k) b)⁻¹ * changeRing (η.restrictScalars k) b)
      (changeRing (IsScalarTower.toAlgHom k K D) a) := by
  classical
  let aB := changeRing (IsScalarTower.toAlgHom k K B) a
  let cB := b * aB * b⁻¹ * aB⁻¹
  have hc (x : A) : ∃ e : K, cB.ofConv x = algebraMap K B e := by
    refine constant_of_finite_values (cB.ofConv x)
      (hf.toFinset.image fun g : Points k A K => g.ofConv x) ?_
    intro φ
    let f := changeRingHom (φ.restrictScalars k) b
    have e := power_comm_depth N f a n hn ha
    apply Finset.mem_image.mpr
    refine ⟨f * a * f⁻¹ * a⁻¹, hf.mem_toFinset.mpr e, ?_⟩
    have eh : changeRingHom (φ.restrictScalars k) aB = a := by
      apply WithConv.ofConv_injective
      ext x
      change φ (algebraMap K B (a.ofConv x)) = a.ofConv x
      exact φ.commutes _
    change _ = (changeRingHom (φ.restrictScalars k) cB).ofConv x
    rw [show cB = b * aB * b⁻¹ * aB⁻¹ from rfl, map_mul, map_mul, map_mul, map_inv, map_inv, eh]
  have hsame : changeRingHom (η.restrictScalars k) cB = changeRingHom (ζ.restrictScalars k) cB := by
    apply WithConv.ofConv_injective
    ext x
    obtain ⟨e, he⟩ := hc x
    change η (cB.ofConv x) = ζ (cB.ofConv x)
    rw [he, η.commutes, ζ.commutes]
  let a' := changeRing (IsScalarTower.toAlgHom k K D) a
  let g := changeRingHom (η.restrictScalars k) b
  let z := changeRingHom (ζ.restrictScalars k) b
  have eh (ψ : B →ₐ[K] D) : changeRingHom (ψ.restrictScalars k) aB = a' := by
    apply WithConv.ofConv_injective
    ext x
    change ψ (algebraMap K B (a.ofConv x)) = algebraMap K D (a.ofConv x)
    exact ψ.commutes _
  have eqc : g * a' * g⁻¹ * a'⁻¹ = z * a' * z⁻¹ * a'⁻¹ := by
    simpa only [cB, map_mul, map_inv, eh, g, z] using hsame
  have e := congrArg (fun w : Points k A D => z⁻¹ * w * a' * g) eqc
  change Commute (z⁻¹ * g) a'
  change (z⁻¹ * g) * a' = a' * (z⁻¹ * g)
  simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, inv_mul_cancel, mul_one, one_mul] using e

private theorem invariant_ratio_contradiction {K : Type} [Field K]
    (H : Set (PowerSeries K)) (hH : H.Infinite) (hz : ∀ u ∈ H, constantCoeff u = 0)
    (hlin : ∀ u ∈ H, coeff 1 u = 1)
    (f g : PowerSeries K) (hg : g ≠ 0) (hind : ∀ c : K, f ≠ c • g)
    (hfH : ∀ u ∈ H, f.subst u = derivative K u * f)
    (hgH : ∀ u ∈ H, g.subst u = derivative K u * g) : False := by
  classical
  have hf : f ≠ 0 := by simpa using hind 0
  have hget : ∃ a b : PowerSeries K, a ≠ 0 ∧ b ≠ 0 ∧ b.order < a.order ∧
      (∀ u ∈ H, a.subst u = derivative K u * a) ∧
      (∀ u ∈ H, b.subst u = derivative K u * b) := by
    rcases lt_trichotomy f.order g.order with hlt | he | hgt
    · exact ⟨g, f, hg, hf, hlt, hgH, hfH⟩
    · let j := g.order.toNat
      let c := coeff j f / coeff j g
      let a := f - c • g
      have ha : a ≠ 0 := sub_ne_zero.mpr (hind c)
      have hc : c * coeff j g = coeff j f := div_mul_cancel₀ _ (coeff_order hg)
      have hj : (j : ℕ∞) = g.order := coe_toNat_order hg
      refine ⟨a, g, ha, hg, ?_, ?_, hgH⟩
      · rw [← hj]
        apply lt_of_lt_of_le (show (j : ℕ∞) < ((j + 1 : ℕ) : ℕ∞) by exact_mod_cast Nat.lt_succ_self j)
        apply nat_le_order
        intro i hi
        have hle : i ≤ j := by omega
        rcases hle.eq_or_lt with rfl | hlt
        · simp [a, smul_eq_mul, hc]
        · rw [show a = f - c • g by rfl, map_sub, map_smul,
            coeff_of_lt_order _ (he.symm ▸ (hj ▸ (by exact_mod_cast hlt))),
            coeff_of_lt_order _ (hj ▸ (by exact_mod_cast hlt)), smul_zero, sub_zero]
      · intro u hu
        rw [show a = f - c • g by rfl,
          subst_sub (.of_constantCoeff_zero' (hz u hu)), subst_smul (.of_constantCoeff_zero' (hz u hu)),
          hfH u hu, hgH u hu, mul_sub, Algebra.smul_def, Algebra.smul_def]
        ring
    · exact ⟨f, g, hf, hg, hgt, hfH, hgH⟩
  obtain ⟨a, b, ha, hb, hab, haH, hbH⟩ := hget
  have hun : IsUnit b.divXPowOrder := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    exact mt constantCoeff_divXPowOrder_eq_zero_iff.mp hb
  have hd : X ^ b.order.toNat ∣ a := by
    rw [X_pow_dvd_iff]
    intro i hi
    exact coeff_of_lt_order i <| lt_trans (by rw [← coe_toNat_order hb]; exact_mod_cast hi) hab
  obtain ⟨q, hq⟩ := hd
  obtain ⟨ub, hub⟩ := hun
  let r := q * (↑(ub⁻¹) : PowerSeries K)
  have hrb : r * b = a := by
    rw [← X_pow_order_mul_divXPowOrder (f := b), ← hub, hq]
    change q * (↑(ub⁻¹) : PowerSeries K) * ((X : PowerSeries K) ^ b.order.toNat * (↑ub : PowerSeries K)) = X ^ b.order.toNat * q
    rw [show q * (↑(ub⁻¹) : PowerSeries K) * ((X : PowerSeries K) ^ b.order.toNat * (↑ub : PowerSeries K)) =
      (X ^ b.order.toNat * q) * ((↑(ub⁻¹) : PowerSeries K) * ↑ub) by ring]
    simp
  have hr : r ≠ 0 := fun h => ha (by simpa [h] using hrb.symm)
  have hr₀ : constantCoeff r = 0 := by
    by_contra h
    have hrord : r.order = (0 : ℕ) := order_eq_nat.mpr ⟨by simpa [coeff_zero_eq_constantCoeff] using h, by simp⟩
    have h := congrArg order hrb
    rw [order_mul, hrord, Nat.cast_zero, zero_add] at h
    exact hab.ne h
  apply hH (finite_substitutions_fixing r hr hr₀ |>.subset ?_)
  intro u hu
  refine ⟨hz u hu, ?_⟩
  have hsub : HasSubst u := .of_constantCoeff_zero' (hz u hu)
  have h := congrArg (subst u) hrb
  rw [subst_mul hsub, haH u hu] at h
  have hne : b.subst u ≠ 0 := by
    rw [hbH u hu]
    apply mul_ne_zero _ hb
    intro hzero
    have hz' := congrArg (coeff 0) hzero
    simpa [coeff_derivative, hlin u hu] using hz'
  apply mul_right_cancel₀ hne
  rw [h, hbH u hu, ← hrb]
  ring

open scoped TensorProduct

private abbrev Dual (K : Type) := TrivSqZeroExt K K

private noncomputable def squareScale {K : Type} [Field K] (c : K) : Dual K →ₐ[K] Dual K :=
  TrivSqZeroExt.map (c • (LinearMap.id : K →ₗ[K] K))

private noncomputable def localDelta {K L : Type} [Field K] [CommRing L] [IsLocalRing L]
    [Algebra K L] (χ : L →ₐ[K] K) (x : L) : IsLocalRing.maximalIdeal L := by
  have hs : Function.Surjective χ := fun c => ⟨algebraMap K L c, χ.commutes c⟩
  have hm : RingHom.ker χ.toRingHom = IsLocalRing.maximalIdeal L :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ.toRingHom hs)
  exact ⟨x - algebraMap K L (χ x), by rw [← hm, RingHom.mem_ker]; simp⟩

private noncomputable def localLift {K L : Type} [Field K] [CommRing L] [IsLocalRing L]
    [Algebra K L] (χ : L →ₐ[K] K)
    (ℓ : IsLocalRing.CotangentSpace L →ₗ[IsLocalRing.ResidueField L] IsLocalRing.ResidueField L) :
    L →ₐ[K] Dual (IsLocalRing.ResidueField L) := by
  let m := IsLocalRing.maximalIdeal L
  let F := IsLocalRing.ResidueField L
  let d : L → F := fun x => ℓ (m.toCotangent (localDelta χ x))
  have hd₀ : d 0 = 0 := by
    have e : localDelta χ (0 : L) = 0 := by ext; simp [localDelta]
    simp [d, e]
  have hdK : ∀ c : K, d (algebraMap K L c) = 0 := by
    intro c
    have e : localDelta χ (algebraMap K L c) = 0 := by ext; simp [localDelta]
    simp [d, e]
  refine { toFun := fun x => TrivSqZeroExt.inl (IsLocalRing.residue L x) + TrivSqZeroExt.inr (d x)
           map_one' := ?one, map_zero' := ?zero, map_mul' := ?mul, map_add' := ?add, commutes' := ?commutes }
  case one =>
    have h : d 1 = 0 := by simpa only [map_one] using hdK 1
    simp [h]
  case zero => simp [hd₀]
  case mul =>
    intro x y
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul]
    have he : localDelta χ (x * y) =
        localDelta χ x * localDelta χ y +
        algebraMap K L (χ x) • localDelta χ y + algebraMap K L (χ y) • localDelta χ x := by
      apply Subtype.ext
      change x * y - algebraMap K L (χ (x * y)) =
        (x - algebraMap K L (χ x)) * (y - algebraMap K L (χ y)) +
        algebraMap K L (χ x) * (y - algebraMap K L (χ y)) +
        algebraMap K L (χ y) * (x - algebraMap K L (χ x))
      simp only [map_mul]
      ring
    have hzero : m.toCotangent (localDelta χ x * localDelta χ y) = 0 :=
      (m.toCotangent_eq_zero _).mpr (by
        rw [pow_two]
        exact Ideal.mul_mem_mul (localDelta χ x).2 (localDelta χ y).2)
    have hres (z : L) : IsLocalRing.residue L (algebraMap K L (χ z)) = IsLocalRing.residue L z := by
      apply eq_of_sub_eq_zero
      rw [← map_sub, ← RingHom.mem_ker, IsLocalRing.ker_residue]
      change algebraMap K L (χ z) - z ∈ m
      simpa only [localDelta, neg_sub] using m.neg_mem (localDelta χ z).2
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, add_zero, zero_add]
    dsimp only [d]
    rw [he]
    simp only [map_add, hzero, zero_add, map_smul]
    have hs (a : L) (v : IsLocalRing.CotangentSpace L) :
        a • v = IsLocalRing.residue L a • v :=
      (IsScalarTower.algebraMap_smul F a v).symm
    simp only [hs, map_smul, hres, op_smul_eq_smul]
  case add =>
    intro x y
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_add]
    have he : localDelta χ (x + y) = localDelta χ x + localDelta χ y := by
      ext
      simp only [localDelta, map_add, Submodule.coe_add]
      abel
    simp [TrivSqZeroExt.snd_add, d, he]
  case commutes =>
    intro c
    simp only [hdK c, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.algebraMap_eq_inl']
    rfl

private theorem localLift_fst {K L : Type} [Field K] [CommRing L] [IsLocalRing L]
    [Algebra K L] (χ : L →ₐ[K] K)
    (ℓ : IsLocalRing.CotangentSpace L →ₗ[IsLocalRing.ResidueField L] IsLocalRing.ResidueField L)
    (x : L) : (localLift χ ℓ x).fst = IsLocalRing.residue L x := by
  simp [localLift, TrivSqZeroExt.fst_add]

private theorem localLift_snd_at_max {K L : Type} [Field K] [CommRing L] [IsLocalRing L]
    [Algebra K L] (χ : L →ₐ[K] K)
    (ℓ : IsLocalRing.CotangentSpace L →ₗ[IsLocalRing.ResidueField L] IsLocalRing.ResidueField L)
    (x : IsLocalRing.maximalIdeal L) :
    (localLift χ ℓ x).snd = ℓ ((IsLocalRing.maximalIdeal L).toCotangent x) := by
  have hs : Function.Surjective χ := fun c => ⟨algebraMap K L c, χ.commutes c⟩
  have hm : RingHom.ker χ.toRingHom = IsLocalRing.maximalIdeal L :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ.toRingHom hs)
  have hx : χ x = 0 := by
    change (x : L) ∈ RingHom.ker χ.toRingHom
    rw [hm]
    exact x.2
  change (TrivSqZeroExt.inl (IsLocalRing.residue L x) + TrivSqZeroExt.inr (ℓ ((IsLocalRing.maximalIdeal L).toCotangent (localDelta χ x)))).snd = _
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  congr 2
  ext
  simp [localDelta, hx]

open scoped TensorProduct

set_option maxHeartbeats 900000 in
private theorem domain_aux {k K A B : Type} [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
    [CommRing A] [HopfAlgebra k A] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B] [Algebra.FiniteType K B]
    (N : NottinghamEmbedding k A) (j : A →ₐ[k] B) (m : Ideal B) [m.IsMaximal]
    (hB : ¬ IsField B) (hheight : ¬ m.height ≤ 1)
    (horigin : ∀ {D : Type} [CommRing D] [Algebra K D] [Algebra k D] [IsScalarTower k K D]
      (u v : B →ₐ[K] D), (u.restrictScalars k).comp j = (v.restrictScalars k).comp j → u = v) : False := by
  classical
  let b : Points k A B := WithConv.toConv j
  letI : Infinite (B →ₐ[K] K) := infinite_points_of_not_field hB
  letI : Infinite (Points k A K) := Infinite.of_injective
    (fun u : B →ₐ[K] K => changeRing (u.restrictScalars k) b)
    (fun u v e => horigin u v (congrArg WithConv.ofConv e))
  obtain ⟨n, hn, hi, hf⟩ := exists_deep_infinite (R := K) N
  let L := Localization.AtPrime m
  let F := IsLocalRing.ResidueField L
  let D := Dual F
  let loc := IsScalarTower.toAlgHom K B L
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let φ := pointAt (K := K) m
  let χ : L →ₐ[K] K := IsLocalization.liftAlgHom (M := m.primeCompl) (f := φ) (fun y =>
    (by exact (isUnit_iff_ne_zero).mpr (mt (pointAt_eq_zero_iff (K := K) m y).mp y.2)))
  let ml := IsLocalRing.maximalIdeal L
  have hnorm : ¬ Module.finrank F (IsLocalRing.CotangentSpace L) ≤ 1 := by
    intro h
    letI : ml.IsPrincipal := IsLocalRing.finrank_cotangentSpace_le_one_iff.mp h
    have hh := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing ml
      (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; exact Set.mem_singleton _)
    apply hheight
    have he := IsLocalization.AtPrime.ringKrullDim_eq_height m L
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at he
    have he' : ml.height = m.height := WithBot.coe_inj.mp he
    exact he' ▸ hh
  let V := IsLocalRing.CotangentSpace L
  change ¬ Module.finrank F V ≤ 1 at hnorm
  let basis := Module.finBasis F V
  let i₀ : Fin (Module.finrank F V) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank F V) := ⟨1, by omega⟩
  have ine : i₀ ≠ i₁ := by intro e; have := congrArg Fin.val e; simp [i₀, i₁] at this
  let η₀ := localLift χ (basis.coord i₀)
  let η₁ := localLift χ (basis.coord i₁)
  let φ₀ : B →ₐ[K] F :=
    (IsScalarTower.toAlgHom K L F).comp loc
  let p := changeRing (φ₀.restrictScalars k) b
  let z := changeRing ((TrivSqZeroExt.inlAlgHom F F F).restrictScalars k) p
  let g₀ := changeRing ((η₀.comp loc).restrictScalars k) b
  let g₁ := changeRing ((η₁.comp loc).restrictScalars k) b
  let v₀ := z⁻¹ * g₀
  let v₁ := z⁻¹ * g₁
  let tangent (g : Points k A D) : PowerSeries F := mk fun i => (coeff i (power N g)).snd
  have tangent_coeff (g : Points k A D) (i : ℕ) : coeff i (tangent g) = (coeff i (power N g)).snd := coeff_mk _ _
  have splitv (v : Points k A D)
      (h : changeRing ((TrivSqZeroExt.fstHom F F F).restrictScalars k) v = 1) :
      power N v = splitSeries X (tangent v) := by
    apply PowerSeries.ext
    intro i
    rw [coeff_splitSeries]
    apply TrivSqZeroExt.ext
    all_goals simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, add_zero]
    · have e := congrArg (fun w : Points k A F => coeff i (power N w)) h
      simpa [power_changeRing, coeff_map, power_one] using e
    · exact (tangent_coeff v i).symm
  let projection := (TrivSqZeroExt.fstHom F F F).restrictScalars k
  have hzproj : changeRingHom projection z = p := by
    apply WithConv.ofConv_injective
    ext a
    rfl
  have hliftproj (ℓ : V →ₗ[F] F) :
      changeRingHom projection (changeRing (((localLift χ ℓ).comp loc).restrictScalars k) b) = p := by
    apply WithConv.ofConv_injective
    ext a
    exact localLift_fst χ ℓ (loc (j a))
  have hv₀ : changeRing projection v₀ = 1 := by
    change changeRingHom projection (z⁻¹ * g₀) = 1
    rw [map_mul, map_inv, hzproj, hliftproj, inv_mul_cancel]
  have hv₁ : changeRing projection v₁ = 1 := by
    change changeRingHom projection (z⁻¹ * g₁) = 1
    rw [map_mul, map_inv, hzproj, hliftproj, inv_mul_cancel]
  have hind : ∀ c : F, tangent v₀ ≠ c • tangent v₁ := by
    intro c h
    have e : v₀ = changeRing ((squareScale c).restrictScalars k) v₁ := by
      apply power_injective N
      rw [power_changeRing, splitv _ hv₀, splitv _ hv₁]
      apply PowerSeries.ext
      intro i
      rw [coeff_map, coeff_splitSeries, coeff_splitSeries, h, map_smul]
      exact TrivSqZeroExt.ext (by simp [squareScale, TrivSqZeroExt.fst_add]) (by simp [squareScale, smul_eq_mul, TrivSqZeroExt.snd_add])
    have e' : g₀ = changeRing ((squareScale c).restrictScalars k) g₁ := by
      have hmap : changeRing ((squareScale c).restrictScalars k) z = z := by
        apply WithConv.ofConv_injective
        apply AlgHom.ext
        intro a
        change squareScale c (TrivSqZeroExt.inl (p.ofConv a)) = TrivSqZeroExt.inl (p.ofConv a)
        exact TrivSqZeroExt.map_inl _ _
      change z⁻¹ * g₀ = changeRingHom _ (z⁻¹ * g₁) at e
      rw [map_mul, map_inv, show changeRingHom ((squareScale c).restrictScalars k) z = z from hmap] at e
      exact mul_left_cancel e
    have ee : η₀ = ((squareScale c).restrictScalars K).comp η₁ := by
      apply IsLocalization.algHom_ext m.primeCompl
      apply horigin
      exact congrArg WithConv.ofConv e'
    obtain ⟨x, hx⟩ := ml.toCotangent_surjective (basis i₀)
    have he := congrArg (fun q : L →ₐ[K] D => (q x).snd) ee
    change (localLift χ (basis.coord i₀) x).snd =
      (squareScale c (localLift χ (basis.coord i₁) x)).snd at he
    have he' : (localLift χ (basis.coord i₀) x).snd =
        c • (localLift χ (basis.coord i₁) x).snd := by
      simpa only [squareScale, TrivSqZeroExt.snd_map, LinearMap.smul_apply, LinearMap.id_coe, id_eq] using he
    rw [localLift_snd_at_max χ _ x, localLift_snd_at_max χ _ x, hx] at he'
    have he'' : (1 : F) = 0 := by simpa [Module.Basis.coord_apply, ine, ine.symm] using he'
    exact one_ne_zero he''
  have hnonzero : tangent v₁ ≠ 0 := by
    intro h
    have e : v₁ = 1 := power_injective N (by
      rw [splitv _ hv₁, h, power_one]
      simp [splitSeries])
    have e' : g₁ = z := by
      change z⁻¹ * g₁ = 1 at e
      exact (inv_mul_eq_one.mp e).symm
    have ee : η₁ = ((TrivSqZeroExt.inlAlgHom F F F).restrictScalars K).comp (IsScalarTower.toAlgHom K L F) := by
      apply IsLocalization.algHom_ext m.primeCompl
      apply horigin
      exact congrArg WithConv.ofConv e'
    obtain ⟨x, hx⟩ := ml.toCotangent_surjective (basis i₁)
    have he := congrArg (fun q : L →ₐ[K] D => (q x).snd) ee
    change (localLift χ (basis.coord i₁) x).snd = 0 at he
    rw [localLift_snd_at_max, hx] at he
    simpa using he
  let pull (g : Points k A K) : Points k A F := changeRing (IsScalarTower.toAlgHom k K F) g
  let H := (power N ∘ pull) '' DepthSet N K n
  have hinj : Function.Injective (power N ∘ pull) := by
    apply (power_injective N).comp
    intro a b h
    apply WithConv.ofConv_injective
    ext x
    exact (algebraMap K F).injective (DFunLike.congr_fun (congrArg WithConv.ofConv h) x)
  have Hinf : H.Infinite := hi.image hinj.injOn
  have fixed (v : Points k A D)
      (hv : changeRing ((TrivSqZeroExt.fstHom F F F).restrictScalars k) v = 1)
      (hcomm : ∀ a ∈ DepthSet N K n, Commute v
        (changeRing ((TrivSqZeroExt.inlAlgHom F F F).restrictScalars k) (pull a))) :
      ∀ u ∈ H, (tangent v).subst u = derivative F u * tangent v := by
    rintro _ ⟨a, ha, rfl⟩
    let u := power N (pull a)
    have hu := constant_power N (pull a)
    have hv' : constantCoeff (tangent v) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, tangent_coeff, coeff_zero_eq_constantCoeff, constant_power]
      rfl
    let a' := changeRing ((TrivSqZeroExt.inlAlgHom F F F).restrictScalars k) (pull a)
    have ha' : power N a' = splitSeries u 0 := by
      rw [power_changeRing]
      simp [u, splitSeries, TrivSqZeroExt.inlAlgHom]
      congr 1
    have hh := congrArg (power N) (hcomm a ha).eq
    rw [power_mul, power_mul, splitv _ hv, ha', splitSeries_X_subst u _ hu,
      subst_splitSeries_X u _ hv'] at hh
    change (tangent v).subst u = derivative F u * tangent v
    apply PowerSeries.ext
    intro i
    simpa only [coeff_splitSeries, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inl, zero_add] using congrArg (fun w : PowerSeries (Dual F) => (coeff i w).snd) hh
  let ζ : B →ₐ[K] D := ((TrivSqZeroExt.inlAlgHom F F F).restrictScalars K).comp φ₀
  have comms (η : B →ₐ[K] D) (a : Points k A K) (ha : a ∈ DepthSet N K n) :
      Commute (z⁻¹ * changeRing (η.restrictScalars k) b)
        (changeRing ((TrivSqZeroExt.inlAlgHom F F F).restrictScalars k) (pull a)) := by
    have h := central_displacement N b n hn hf ζ η a ha
    exact h
  exact invariant_ratio_contradiction H Hinf
    (by rintro _ ⟨a, _, rfl⟩; exact constant_power N _) (by rintro _ ⟨a, _, rfl⟩; exact linear_power N _)
    _ _ hnonzero hind (fixed v₀ hv₀ (comms (η₀.comp loc))) (fixed v₁ hv₁ (comms (η₁.comp loc)))


set_option maxHeartbeats 850000 in
private theorem main_aux {k K A : Type} [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (N : NottinghamEmbedding k A) : ringKrullDim (K ⊗[k] A) ≤ 1 := by
  classical
  by_contra! hdim
  let T := K ⊗[k] A
  have ht : (2 : WithBot ℕ∞) ≤ ringKrullDim T := by
    change 1 < ringKrullDim T at hdim
    cases eq : ringKrullDim T with
    | bot => simp [eq] at hdim
    | coe d =>
      rw [eq, ← WithBot.coe_one, WithBot.coe_lt_coe] at hdim
      exact WithBot.coe_le_coe.mpr (Order.add_one_le_of_lt hdim)
  obtain ⟨chain, hlen⟩ := (Order.le_krullDim_iff (α := PrimeSpectrum T) (n := 2)).mp ht
  let a₀ : Fin (chain.length + 1) := ⟨0, by omega⟩
  let a₁ : Fin (chain.length + 1) := ⟨1, by omega⟩
  let a₂ : Fin (chain.length + 1) := ⟨2, by omega⟩
  let q₀ := (chain a₀).asIdeal
  let q₁ := (chain a₁).asIdeal
  let q₂ := (chain a₂).asIdeal
  letI : q₀.IsPrime := (chain a₀).isPrime
  letI : q₁.IsPrime := (chain a₁).isPrime
  letI : q₂.IsPrime := (chain a₂).isPrime
  have h01 : q₀ < q₁ := chain.strictMono (show a₀ < a₁ by exact Nat.zero_lt_one)
  have h12 : q₁ < q₂ := chain.strictMono (show a₁ < a₂ by exact Nat.lt_succ_self 1)
  let B := T ⧸ q₀
  let π := Ideal.Quotient.mkₐ K q₀
  let j : A →ₐ[k] B := (π.restrictScalars k).comp Algebra.TensorProduct.includeRight
  let b : Points k A B := WithConv.toConv j
  let s := q₁.map π.toRingHom
  let t := q₂.map π.toRingHom
  letI : s.IsPrime := Ideal.map_isPrime_of_surjective (Ideal.Quotient.mk_surjective) (by simpa [π] using h01.le)
  letI : t.IsPrime := Ideal.map_isPrime_of_surjective (Ideal.Quotient.mk_surjective) (by simpa [π] using h01.le.trans h12.le)
  have hker : (⊥ : Ideal B).comap π.toRingHom = q₀ := Ideal.mk_ker
  have hmap (I : Ideal T) (hI : q₀ ≤ I) : (I.map π.toRingHom).comap π.toRingHom = I := by
    rw [Ideal.comap_map_of_surjective π.toRingHom Ideal.Quotient.mk_surjective]
    change I ⊔ ((⊥ : Ideal B).comap π.toRingHom) = I
    rw [hker]
    exact sup_eq_left.mpr hI
  have hs : (⊥ : Ideal B) < s := lt_of_le_of_ne bot_le (fun e => by
    have ee := congrArg (Ideal.comap π.toRingHom) e
    change (⊥ : Ideal B).comap π.toRingHom = (q₁.map π.toRingHom).comap π.toRingHom at ee
    rw [hker, hmap q₁ h01.le] at ee
    exact h01.ne ee)
  have hst : s < t := lt_of_le_of_ne (Ideal.map_mono h12.le) (fun e => by
    have ee := congrArg (Ideal.comap π.toRingHom) e
    change (q₁.map π.toRingHom).comap π.toRingHom = (q₂.map π.toRingHom).comap π.toRingHom at ee
    rw [hmap q₁ h01.le, hmap q₂ (h01.le.trans h12.le)] at ee
    exact h12.ne ee)
  obtain ⟨m, hm, htm⟩ := t.exists_le_maximal Ideal.IsPrime.ne_top'
  letI : m.IsMaximal := hm
  have hheight : ¬ m.height ≤ 1 := by
    intro h
    have hsheight := (Ideal.height_le_iff.mp h) s inferInstance (hst.trans_le htm)
    exact hs.ne' (Ideal.height_eq_zero_iff_eq_bot.mp (by simpa using hsheight))
  have hB : ¬ IsField B := by
    exact Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.mpr ⟨s, hs, Ideal.IsPrime.ne_top'.lt_top⟩
  have horigin {D : Type} [CommRing D] [Algebra K D] [Algebra k D] [IsScalarTower k K D] (u v : B →ₐ[K] D)
      (h : (u.restrictScalars k).comp j = (v.restrictScalars k).comp j) : u = v := by
    have h' : u.comp π = v.comp π := by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext
        intro r
        change u (algebraMap K B r) = v (algebraMap K B r)
        exact (u.commutes r).trans (v.commutes r).symm
      · apply AlgHom.ext
        intro a
        exact DFunLike.congr_fun h a
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K q₀ x
    exact DFunLike.congr_fun h' a
  exact domain_aux N j m hB hheight horigin

end OMA.S_mo_86883

open OMA.S_mo_86883 in
theorem OMA.solution : type_of% @OMA.S_mo_86883.main := by
  intro p hp A ac ah af N
  exact main_aux (K := AlgebraicClosure (ZMod p)) N
