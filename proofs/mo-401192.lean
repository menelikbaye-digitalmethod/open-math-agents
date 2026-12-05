import OMAStatements.S_mo_401192
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact

open OMA.S_mo_401192
open Polynomial

namespace OMA.S_mo_401192

noncomputable section

universe u

/-- Polynomials whose coefficients have weighted order at least `d` at `(p, X)`. -/
private def orderIdeal (p d : ℕ) : Ideal ℤ[X] where
  carrier := {f | ∀ i, (p : ℤ) ^ (d - i) ∣ f.coeff i}
  zero_mem' := by simp
  add_mem' hf hg := fun i => by
    rw [coeff_add]
    exact dvd_add (hf i) (hg i)
  smul_mem' f g hg := fun i => by
    rw [smul_eq_mul, coeff_mul]
    apply Finset.dvd_sum
    intro a ha
    rw [Finset.mem_antidiagonal] at ha
    exact dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by omega : d - i ≤ d - a.2)).trans (hg a.2)) _

private theorem mem_orderIdeal {p d : ℕ} {f : ℤ[X]} :
    f ∈ orderIdeal p d ↔ ∀ i, (p : ℤ) ^ (d - i) ∣ f.coeff i := Iff.rfl

private theorem orderIdeal_antitone (p : ℕ) : Antitone (orderIdeal p) := by
  intro d e h f hf
  exact fun i => (pow_dvd_pow _ (by omega : d - i ≤ e - i)).trans (hf i)

private theorem orderIdeal_mul {p d e : ℕ} {f g : ℤ[X]} (hf : f ∈ orderIdeal p d)
    (hg : g ∈ orderIdeal p e) : f * g ∈ orderIdeal p (d + e) := by
  intro i
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro a ha
  rw [Finset.mem_antidiagonal] at ha
  refine (pow_dvd_pow _ (by omega : d + e - i ≤ (d - a.1) + (e - a.2))).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (hf a.1) (hg a.2)

private abbrev TruncRing (p d : ℕ) := ℤ[X] ⧸ orderIdeal p (d + 1)

private abbrev truncMk (p d : ℕ) : ℤ[X] →+* TruncRing p d :=
  Ideal.Quotient.mk _

private def digitPolynomial (d : ℕ) (a : Fin (d + 1) → ℤ) : ℤ[X] :=
  ∑ i, monomial i.val (a i)

private theorem coeff_digitPolynomial {d : ℕ} (a : Fin (d + 1) → ℤ) (i : Fin (d + 1)) :
    (digitPolynomial d a).coeff i = a i := by
  classical
  rw [digitPolynomial, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [coeff_monomial, show (j : ℕ) ≠ i from fun h => hji (Fin.ext h)]
  · simp

private theorem truncRing_finite (p d : ℕ) (hp : 0 < p) : Finite (TruncRing p d) := by
  classical
  let f : (∀ i : Fin (d + 1), Fin (p ^ (d + 1 - i.val))) → TruncRing p d :=
    fun a => truncMk p d (digitPolynomial d fun i => (a i).val)
  apply Finite.of_surjective f
  intro x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  let a : ∀ i : Fin (d + 1), Fin (p ^ (d + 1 - i.val)) := fun i =>
    ⟨(g.coeff i % (p : ℤ) ^ (d + 1 - i.val)).toNat, by
      have hpos : 0 < (p : ℤ) ^ (d + 1 - i.val) := pow_pos (by exact_mod_cast hp) _
      have hn := Int.emod_nonneg (g.coeff i) hpos.ne'
      have hlt := Int.emod_lt_of_pos (g.coeff i) hpos
      exact_mod_cast (show ((g.coeff i % (p : ℤ) ^ (d + 1 - i.val)).toNat : ℤ) <
        ((p ^ (d + 1 - i.val) : ℕ) : ℤ) by simpa [Int.toNat_of_nonneg hn] using hlt)⟩
  refine ⟨a, Ideal.Quotient.eq.2 ?_⟩
  intro i
  rw [coeff_sub]
  by_cases hi : i < d + 1
  · let j : Fin (d + 1) := ⟨i, hi⟩
    change (p : ℤ) ^ (d + 1 - j.val) ∣
      (digitPolynomial d (fun j => ((a j).val : ℤ))).coeff j - g.coeff j
    rw [coeff_digitPolynomial]
    change (p : ℤ) ^ (d + 1 - j.val) ∣
      ((g.coeff j % (p : ℤ) ^ (d + 1 - j.val)).toNat : ℤ) - g.coeff j
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_pos (by exact_mod_cast hp) _).ne')]
    exact dvd_sub_comm.mp (Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (Int.emod_emod _ _).symm))
  · simp [show d + 1 - i = 0 by omega]

private def lastLayer (p d : ℕ) : Ideal (TruncRing p d) :=
  (orderIdeal p d).map (truncMk p d)

private theorem layer_mul_eq_remainder {p d : ℕ} {a : TruncRing p d}
    (hp : 0 < p) (ha : a ∈ lastLayer p d) (r : TruncRing p d) :
    ∃ c : Fin p, r * a = (c.val : TruncRing p d) * a := by
  obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      Ideal.Quotient.mk_surjective).1 ha
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  let c : Fin p := ⟨(f.coeff 0 % (p : ℤ)).toNat, by
    have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
    have h := Int.emod_lt_of_pos (f.coeff 0) hp'
    exact_mod_cast (show ((f.coeff 0 % (p : ℤ)).toNat : ℤ) < (p : ℤ) by
      simpa [Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')] using h)⟩
  use c
  rw [← map_mul, ← map_natCast (truncMk p d), ← map_mul]
  apply Ideal.Quotient.eq.2
  rw [← sub_mul]
  have hmem : f - (c.val : ℤ[X]) ∈ orderIdeal p 1 := by
    intro i
    cases i with
    | zero =>
      simp only [Nat.sub_zero, pow_one, coeff_sub, natCast_coeff_zero]
      change (p : ℤ) ∣ f.coeff 0 - ((f.coeff 0 % (p : ℤ)).toNat : ℤ)
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))]
      exact Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (Int.emod_emod _ _).symm)
    | succ i => simp
  simpa only [Nat.add_comm 1 d] using orderIdeal_mul hmem hg

private theorem layer_needs_generators {p d : ℕ} (hp : 1 < p) {ι : Type*}
    [Fintype ι] (v : ι → TruncRing p d)
    (hv : Ideal.span (Set.range v) = lastLayer p d) : d + 1 ≤ Fintype.card ι := by
  classical
  let := truncRing_finite p d (by omega)
  let := Fintype.ofFinite (lastLayer p d)
  let liftDigits : (Fin (d + 1) → Fin p) → lastLayer p d := fun a =>
    ⟨truncMk p d (digitPolynomial d fun i => (p : ℤ) ^ (d - i.val) * (a i).val), by
      apply Ideal.mem_map_of_mem
      intro i
      by_cases hi : i < d + 1
      · let j : Fin (d + 1) := ⟨i, hi⟩
        change (p : ℤ) ^ (d - j.val) ∣
          (digitPolynomial d fun k => (p : ℤ) ^ (d - k.val) * (a k).val).coeff j
        rw [coeff_digitPolynomial]
        exact dvd_mul_right _ _
      · simp [show d - i = 0 by omega]⟩
  have hInjective : Function.Injective liftDigits := by
    intro a b hab
    have h := Ideal.Quotient.eq.1 (congrArg Subtype.val hab)
    funext i
    apply Fin.ext
    have hi := mem_orderIdeal.mp h i.val
    rw [coeff_sub, coeff_digitPolynomial, coeff_digitPolynomial, ← mul_sub] at hi
    have hexp : d + 1 - i.val = d - i.val + 1 := by
      have := i.isLt
      omega
    rw [hexp, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast (show p ≠ 0 by omega)))] at hi
    have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.dvd_iff_emod_eq_zero.1 hi)
    have ha : (↑(a i).val : ℤ) < p := by exact_mod_cast (a i).isLt
    have hb : (↑(b i).val : ℤ) < p := by exact_mod_cast (b i).isLt
    rw [Int.emod_eq_of_lt (by positivity) ha, Int.emod_eq_of_lt (by positivity) hb] at he
    exact_mod_cast he
  have hvMem (i : ι) : v i ∈ lastLayer p d := by
    rw [← hv]
    exact Ideal.subset_span ⟨i, rfl⟩
  let digitsSum : (ι → Fin p) → lastLayer p d := fun a =>
    ⟨∑ i, (a i).val • v i, Submodule.sum_mem _ fun i _ =>
      (lastLayer p d).toAddSubmonoid.nsmul_mem (hvMem i) _⟩
  have hSurjective : Function.Surjective digitsSum := by
    intro x
    have hx : x.val ∈ Submodule.span (TruncRing p d) (Set.range v) := by
      change x.val ∈ Ideal.span (Set.range v)
      rw [hv]
      exact x.property
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
    choose a ha using fun i => layer_mul_eq_remainder (by omega : 0 < p) (hvMem i) (c i)
    use a
    apply Subtype.ext
    change (∑ i, (a i).val • v i) = x.val
    simpa only [← Nat.cast_smul_eq_nsmul (TruncRing p d), smul_eq_mul, ← ha] using hc
  have hCard := (Fintype.card_le_of_injective _ hInjective).trans
    (Fintype.card_le_of_surjective _ hSurjective)
  simp only [Fintype.card_fun, Fintype.card_fin] at hCard
  exact le_of_not_gt (fun h => (Nat.pow_lt_pow_right hp h).not_ge hCard)

private def truncUnit (p d : ℕ) : (TruncRing p d)ˣ := by
  have hX : IsNilpotent (truncMk p d X) := by
    use d + 1
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.2
    intro i
    rw [coeff_X_pow]
    split
    · subst i
      simp
    · exact dvd_zero _
  exact hX.isUnit_one_add.unit

private def laurentQuotient (p d : ℕ) : LaurentPolynomial ℤ →+* TruncRing p d :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) (truncUnit p d)

private theorem laurentQuotient_surjective (p d : ℕ) :
    Function.Surjective (laurentQuotient p d) := by
  let g : ℤ[X] →+* LaurentPolynomial ℤ :=
    eval₂RingHom (Int.castRingHom _) (LaurentPolynomial.T 1 - 1)
  have h : (laurentQuotient p d).comp g = truncMk p d := by
    apply Polynomial.ringHom_ext
    · intro z
      change ((laurentQuotient p d).comp g) (Int.castRingHom ℤ[X] z) = _
      simp
    · simp only [RingHom.comp_apply, g, coe_eval₂RingHom, eval₂_X, map_sub, map_one]
      rw [laurentQuotient, LaurentPolynomial.eval₂_T, zpow_one]
      change (truncUnit p d : TruncRing p d) - 1 = truncMk p d X
      simp [truncUnit]
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨g f, DFunLike.congr_fun h f⟩

private theorem laurentQuotient_kills (p d : ℕ) :
    laurentQuotient p d ((p : LaurentPolynomial ℤ) ^ (d + 1)) = 0 := by
  rw [map_pow, map_natCast, ← map_natCast (truncMk p d), ← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.2
  intro i
  change (p : ℤ) ^ (d + 1 - i) ∣ (((p : ℤ[X]) ^ (d + 1)).coeff i)
  rw [← (Nat.cast_pow (α := ℤ[X]) p (d + 1)), coeff_natCast_ite]
  split
  · subst i
    simp
  · exact dvd_zero _


private def completionInclusion (R : Type*) [Ring R] : R →+* ProfiniteCompletion R where
  toFun r := ⟨fun I => Ideal.Quotient.mk I.ideal r, fun _ _ h =>
    Ideal.Quotient.factor_mk h r⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' r s := Subtype.ext (funext fun I => (Ideal.Quotient.mk I.ideal).map_add r s)
  map_mul' r s := Subtype.ext (funext fun I => (Ideal.Quotient.mk I.ideal).map_mul r s)

private instance {R : Type*} [Ring R] (I : FiniteIndexIdeal R) :
    CompactSpace (R ⧸ I.ideal) := Finite.compactSpace

private theorem completion_closed (R : Type*) [Ring R] :
    IsClosed (completionSubring R : Set (∀ I : FiniteIndexIdeal R, R ⧸ I.ideal)) := by
  change IsClosed {x : (I : FiniteIndexIdeal R) → R ⧸ I.ideal | ∀ (I J : FiniteIndexIdeal R) (h : I.ideal ≤ J.ideal),
    Ideal.Quotient.factor h (x I) = x J}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun I => isClosed_iInter fun J => isClosed_iInter fun h =>
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply I)) (continuous_apply J)

private instance {R : Type*} [Ring R] : CompactSpace (ProfiniteCompletion R) :=
  isCompact_iff_compactSpace.1 (completion_closed R).isCompact

private def finiteKernel {R B : Type*} [Ring R] [Ring B] [Finite B]
    (f : R →+* B) : FiniteIndexIdeal R where
  ideal := RingHom.ker f
  twoSided := inferInstance
  finiteQuotient := Finite.of_injective (RingHom.kerLift f) (RingHom.kerLift_injective f)

private def extendFinite {R B : Type*} [Ring R] [Ring B] [Finite B]
    (f : R →+* B) : ProfiniteCompletion R →+* B :=
  (RingHom.kerLift f).comp
    ((Pi.evalRingHom (fun I : FiniteIndexIdeal R => R ⧸ I.ideal) (finiteKernel f)).comp
      (completionSubring R).subtype)

private theorem extendFinite_continuous {R B : Type*} [Ring R] [Ring B] [Finite B]
    [TopologicalSpace B] (f : R →+* B) : Continuous (extendFinite f) := by
  let I := finiteKernel f
  let g : R ⧸ I.ideal → B := RingHom.kerLift f
  exact (continuous_of_discreteTopology (f := g)).comp
    ((continuous_apply I).comp continuous_subtype_val)

private theorem extendFinite_inclusion {R B : Type*} [Ring R] [Ring B] [Finite B]
    (f : R →+* B) (r : R) : extendFinite f (completionInclusion R r) = f r :=
  RingHom.kerLift_mk f r

/-- Simultaneous surjectivity follows from finite Chinese remaindering and compactness. -/
private theorem extendFinite_pi_surjective {R : Type*} [CommRing R] {ι : Type*}
    {B : ι → Type*} [∀ i, Ring (B i)] [∀ i, Finite (B i)]
    (f : ∀ i, R →+* B i) (hf : ∀ i, Function.Surjective (f i))
    (hc : Pairwise fun i j => IsCoprime (RingHom.ker (f i)) (RingHom.ker (f j))) :
    Function.Surjective (RingHom.pi fun i => extendFinite (f i)) := by
  classical
  let _ : ∀ i, TopologicalSpace (B i) := fun _ => ⊥
  let _ : ∀ i, DiscreteTopology (B i) := fun _ => ⟨rfl⟩
  let F := RingHom.pi fun i => extendFinite (f i)
  have hF : Continuous F := continuous_pi fun i => extendFinite_continuous (f i)
  have hClosed : IsClosed (Set.range F) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image hF).isClosed
  have hDense : Dense (Set.range F) := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨I, V, hV, hVU⟩ := isOpen_pi_iff.1 hU x hx
    let K (i : I) := RingHom.ker (f i)
    have hK : Pairwise (fun a b : I => IsCoprime (K a) (K b)) :=
      fun a b hab => hc (fun h => hab (Subtype.ext h))
    obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := K) hK
      (fun i => ((f i).quotientKerEquivOfSurjective (hf i)).symm (x i))
    refine ⟨F (completionInclusion R r), hVU ?_, ⟨_, rfl⟩⟩
    intro i hi
    have h := congrArg ((f i).quotientKerEquivOfSurjective (hf i)) (hr ⟨i, hi⟩)
    have hx' : f i r = x i := by simpa [K] using h
    change extendFinite (f i) (completionInclusion R r) ∈ V i
    rw [extendFinite_inclusion, hx']
    exact (hV i hi).2
  intro x
  have hx := hDense x
  rwa [hClosed.closure_eq] at hx

private def projection {R : Type*} [Ring R] (I : FiniteIndexIdeal R) :
    ProfiniteCompletion R →+* R ⧸ I.ideal :=
  (Pi.evalRingHom (fun I : FiniteIndexIdeal R => R ⧸ I.ideal) I).comp
    (completionSubring R).subtype

private theorem projection_continuous {R : Type*} [Ring R] (I : FiniteIndexIdeal R) :
    Continuous (projection I) :=
  (continuous_apply I).comp continuous_subtype_val

private theorem projection_surjective {R : Type*} [Ring R] (I : FiniteIndexIdeal R) :
    Function.Surjective (projection I) := fun x => by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨completionInclusion R r, hr⟩

private theorem projection_factor {R : Type*} [Ring R] {I J : FiniteIndexIdeal R}
    (h : I.ideal ≤ J.ideal) (x : ProfiniteCompletion R) :
    Ideal.Quotient.factor h (projection I x) = projection J x :=
  x.property I J h

private theorem projection_map_factor {R : Type*} [Ring R] {I J : FiniteIndexIdeal R}
    (h : I.ideal ≤ J.ideal) (A : Ideal (ProfiniteCompletion R)) :
    (A.map (projection I)).map (Ideal.Quotient.factor h) = A.map (projection J) := by
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext (projection_factor h)

private def commonRefinement {R : Type*} [Ring R] (s : Finset (FiniteIndexIdeal R)) :
    FiniteIndexIdeal R where
  ideal := ⨅ I : s, I.val.ideal
  twoSided := inferInstance
  finiteQuotient := Finite.of_injective _ (Ideal.quotientInfToPiQuotient_inj fun I : s => I.val.ideal)

private theorem commonRefinement_le {R : Type*} [Ring R] {s : Finset (FiniteIndexIdeal R)}
    {I : FiniteIndexIdeal R} (h : I ∈ s) : (commonRefinement s).ideal ≤ I.ideal :=
  iInf_le (fun J : s => J.val.ideal) ⟨I, h⟩

private theorem factor_surjective {R : Type*} [Ring R] {I J : FiniteIndexIdeal R}
    (h : I.ideal ≤ J.ideal) : Function.Surjective (Ideal.Quotient.factor h) := by
  intro x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ r, (Ideal.Quotient.factor_mk h r).trans hr⟩

private theorem closed_ideal_mem_of_images {R : Type*} [Ring R]
    {A : Ideal (ProfiniteCompletion R)} (hA : IsClosed (A : Set (ProfiniteCompletion R)))
    {x : ProfiniteCompletion R} (hx : ∀ I, projection I x ∈ A.map (projection I)) : x ∈ A := by
  let D : Set ((I : FiniteIndexIdeal R) → R ⧸ I.ideal)  :=
    (fun y : ProfiniteCompletion R => y.val) '' (A : Set (ProfiniteCompletion R))
  have hClosed : IsClosed D := (hA.isCompact.image continuous_subtype_val).isClosed
  have hClosure : x.val ∈ closure D := by
    apply mem_closure_iff_nhds.2
    intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨s, V, hV, hVU⟩ := hU
    let J := commonRefinement s
    obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective _ (projection_surjective J)).1 (hx J)
    refine ⟨y.val, hVU ?_, ⟨y, hy, rfl⟩⟩
    intro I hI
    have h := commonRefinement_le hI
    have hEq : y.val I = x.val I :=
      (projection_factor h y).symm.trans
        ((congrArg (Ideal.Quotient.factor h) hxy).trans (projection_factor h x))
    rw [hEq]
    exact mem_of_mem_nhds (hV I)
  rw [hClosed.closure_eq] at hClosure
  obtain ⟨y, hy, hxy⟩ := hClosure
  exact (Subtype.ext hxy : y = x) ▸ hy

private def compatibleFamilyIdeal {R : Type*} [Ring R]
    (J : (I : FiniteIndexIdeal R) → Ideal (R ⧸ I.ideal)) :
    Ideal (ProfiniteCompletion R) :=
  ⨅ I, (J I).comap (projection I)

private theorem compatibleFamilyIdeal_closed {R : Type*} [Ring R]
    (J : (I : FiniteIndexIdeal R) → Ideal (R ⧸ I.ideal)) :
    IsClosed (compatibleFamilyIdeal J : Set (ProfiniteCompletion R)) := by
  unfold compatibleFamilyIdeal
  rw [Submodule.coe_iInf]
  apply isClosed_iInter
  intro I
  change IsClosed ((projection I) ⁻¹' (J I : Set (R ⧸ I.ideal)))
  exact (isClosed_discrete _).preimage (projection_continuous I)

private theorem compatibleFamilyIdeal_image {R : Type*} [Ring R]
    {J : (I : FiniteIndexIdeal R) → Ideal (R ⧸ I.ideal)}
    (hJ : ∀ (I K : FiniteIndexIdeal R) (h : I.ideal ≤ K.ideal),
      (J I).map (Ideal.Quotient.factor h) = J K) (I : FiniteIndexIdeal R) :
    (compatibleFamilyIdeal J).map (projection I) = J I := by
  classical
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.2 (iInf_le (fun K => (J K).comap (projection K)) I)
  intro z hz
  let T (K : FiniteIndexIdeal R) : Set (ProfiniteCompletion R) :=
    {x | projection K x ∈ J K ∧ projection I x = z}
  have hClosed (K : FiniteIndexIdeal R) : IsClosed (T K) := by
    change IsClosed (((projection K) ⁻¹' (J K : Set (R ⧸ K.ideal))) ∩
      {x | projection I x = z})
    exact ((isClosed_discrete _).preimage (projection_continuous K)).inter
      (isClosed_eq (projection_continuous I) continuous_const)
  have hFinite (s : Finset (FiniteIndexIdeal R)) : (⋂ K ∈ s, T K).Nonempty := by
    let L := commonRefinement (insert I s)
    have hLI : L.ideal ≤ I.ideal := commonRefinement_le (Finset.mem_insert_self I s)
    have hz' : z ∈ (J L).map (Ideal.Quotient.factor hLI) := hJ L I hLI ▸ hz
    obtain ⟨y, hy, hyz⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (factor_surjective hLI)).1 hz'
    obtain ⟨x, hx⟩ := projection_surjective L y
    refine ⟨x, Set.mem_iInter₂.2 fun K hK => ⟨?_, ?_⟩⟩
    · have hLK : L.ideal ≤ K.ideal := commonRefinement_le (Finset.mem_insert_of_mem hK)
      rw [← projection_factor hLK x, hx, ← hJ L K hLK]
      exact Ideal.mem_map_of_mem _ hy
    · rw [← projection_factor hLI x, hx, hyz]
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hClosed hFinite
  have hx' (K : FiniteIndexIdeal R) : projection K x ∈ J K ∧ projection I x = z :=
    Set.mem_iInter.1 hx K
  exact (hx' I).2 ▸ Ideal.mem_map_of_mem (projection I)
    ((Submodule.mem_iInf _).2 fun K => (hx' K).1 : x ∈ compatibleFamilyIdeal J)

private theorem closed_span {C M ι : Type*} [Ring C] [TopologicalSpace C] [CompactSpace C]
    [AddCommGroup M] [Module C M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] [ContinuousSMul C M] [Fintype ι] (v : ι → M) :
    IsClosed (Submodule.span C (Set.range v) : Set M) := by
  let f := Fintype.linearCombination C v
  have hf : Continuous f := by
    change Continuous (fun a => Fintype.linearCombination C v a)
    simp only [Fintype.linearCombination_apply]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  rw [← Fintype.range_linearCombination]
  change IsClosed (Set.range f)
  rw [← Set.image_univ]
  exact (isCompact_univ.image hf).isClosed

private theorem fg_iff_topologicallyFG {C M : Type u} [Ring C] [TopologicalSpace C] [CompactSpace C]
    [AddCommGroup M] [Module C M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] [ContinuousSMul C M] {N : Submodule C M} :
    N.FG ↔ TopologicallyFG N := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, s.finite_toSet, ?_⟩
    classical
    let v : s → M := Subtype.val
    have heq : Set.range v = (s : Set M) := Subtype.range_val
    change closure (Submodule.span C (s : Set M) : Set M) = (N : Set M)
    rw [← heq, (closed_span v).closure_eq, heq, hs]
  · rintro ⟨S, hS, h⟩
    let _ := hS.fintype
    let v : S → M := Subtype.val
    have heq : Set.range v = S := Subtype.range_val
    rw [← heq, (closed_span v).closure_eq] at h
    exact Submodule.fg_def.2 ⟨S, hS, SetLike.coe_injective (heq ▸ h)⟩

private theorem image_span {R S ι : Type*} [Ring R] [Ring S] (f : R →+* S) (v : ι → R) :
    (Ideal.span (Set.range v)).map f = Ideal.span (Set.range fun i => f (v i)) := by
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

/-- Compactness allows generating tuples at the finite levels to be lifted simultaneously. -/
private theorem fg_of_bounded_images {R : Type*} [Ring R] (A : Ideal (ProfiniteCompletion R))
    (hA : IsClosed (A : Set (ProfiniteCompletion R))) (n : ℕ)
    (hGen : ∀ I, ∃ v : Fin n → R ⧸ I.ideal,
      Ideal.span (Set.range v) = A.map (projection I)) : A.FG := by
  classical
  let _ : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  let T (I : FiniteIndexIdeal R) : Set (Fin n → A) :=
    {v | Ideal.span (Set.range fun i => projection I (v i).val) = A.map (projection I)}
  have hClosed (I : FiniteIndexIdeal R) : IsClosed (T I) := by
    let D : Set (Fin n → R ⧸ I.ideal) :=
      {v | Ideal.span (Set.range v) = A.map (projection I)}
    exact (isClosed_discrete D).preimage
      (continuous_pi fun i => (projection_continuous I).comp
        (continuous_subtype_val.comp (continuous_apply i)))
  have hFinite (s : Finset (FiniteIndexIdeal R)) : (⋂ I ∈ s, T I).Nonempty := by
    let K := commonRefinement s
    obtain ⟨v, hv⟩ := hGen K
    have hMem (i : Fin n) : v i ∈ A.map (projection K) := by
      rw [← hv]
      exact Ideal.subset_span ⟨i, rfl⟩
    choose x hx hEq using fun i =>
      (Ideal.mem_map_iff_of_surjective _ (projection_surjective K)).1 (hMem i)
    refine ⟨fun i => (⟨x i, hx i⟩ : A), Set.mem_iInter₂.2 fun I hI => ?_⟩
    have hKI : K.ideal ≤ I.ideal := commonRefinement_le hI
    have hEq' (i : Fin n) :
        Ideal.Quotient.factor hKI (v i) = projection I (x i) := by
      rw [← hEq i, projection_factor hKI]
    change Ideal.span (Set.range fun i => projection I (x i)) = A.map (projection I)
    rw [← funext hEq', ← image_span, hv, projection_map_factor hKI]
  obtain ⟨v, hv⟩ := CompactSpace.iInter_nonempty hClosed hFinite
  let x (i : Fin n) := (v i).val
  refine Submodule.fg_iff_exists_fin_generating_family.2 ⟨n, x, ?_⟩
  change Ideal.span (Set.range x) = A
  apply le_antisymm
  · apply Ideal.span_le.2
    rintro _ ⟨i, rfl⟩
    exact (v i).property
  · intro y hy
    apply closed_ideal_mem_of_images (closed_span x)
    intro I
    rw [image_span, show Ideal.span (Set.range fun i => projection I (x i)) = A.map (projection I)
      from Set.mem_iInter.1 hv I]
    exact Ideal.mem_map_of_mem _ hy

private theorem fg_closed_fin_power {C : Type*} [Ring C] [TopologicalSpace C]
    [IsTopologicalRing C] [CompactSpace C] [T2Space C]
    (h : ∀ A : Ideal C, IsClosed (A : Set C) → A.FG)
    (n : ℕ) (N : Submodule C (Fin n → C)) (hN : IsClosed (N : Set (Fin n → C))) : N.FG := by
  induction n with
  | zero =>
    rw [Subsingleton.elim N ⊥]
    exact Submodule.fg_bot
  | succ n ih =>
    let head : (Fin (n + 1) → C) →ₗ[C] C := LinearMap.proj 0
    let incl : (Fin n → C) →ₗ[C] (Fin (n + 1) → C) :=
      { toFun := fun f => Fin.cons (α := fun _ => C) 0 f
        map_add' := by intro f g; funext i; cases i using Fin.cases <;> simp
        map_smul' := by intro r f; funext i; cases i using Fin.cases <;> simp }
    have hHead : Continuous head := continuous_apply 0
    have hIncl : Continuous incl := by
      apply continuous_pi
      intro i
      cases i using Fin.cases
      · exact continuous_const
      · exact continuous_apply _
    have hMapClosed : IsClosed (N.map head : Set C) := (hN.isCompact.image hHead).isClosed
    have hComapClosed : IsClosed (N.comap incl : Set (Fin n → C)) := hN.preimage hIncl
    refine Submodule.fg_of_fg_map_of_fg_inf_ker head (h (N.map head) hMapClosed) ?_
    have hRange : LinearMap.range incl = LinearMap.ker head := by
      ext f
      constructor
      · rintro ⟨g, rfl⟩
        exact Fin.cons_zero (α := fun _ => C) 0 g
      · intro hf
        have hf0 : f 0 = 0 := hf
        refine ⟨fun i => f i.succ, ?_⟩
        funext i
        cases i using Fin.cases
        · exact hf0.symm
        · rfl
    rw [← hRange, inf_comm, ← Submodule.map_comap_eq]
    exact (ih (N.comap incl) hComapClosed).map incl

private theorem fg_closed_submodule_of_fg_closed_ideals {C M : Type u} [Ring C]
    [TopologicalSpace C] [IsTopologicalRing C] [CompactSpace C] [T2Space C]
    [AddCommGroup M] [Module C M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] [ContinuousSMul C M]
    (h : ∀ A : Ideal C, IsClosed (A : Set C) → A.FG) (hM : TopologicallyFG (⊤ : Submodule C M))
    (N : Submodule C M) (hN : IsClosed (N : Set M)) : N.FG := by
  obtain ⟨n, v, hv⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.1 (fg_iff_topologicallyFG.2 hM)
  let f := Fintype.linearCombination C v
  have hf : Continuous f := by
    change Continuous (fun a => Fintype.linearCombination C v a)
    simp only [Fintype.linearCombination_apply]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hs : Function.Surjective f :=
    LinearMap.range_eq_top.1 ((Fintype.range_linearCombination C v).trans hv)
  have hComap : IsClosed (N.comap f : Set (Fin n → C)) := hN.preimage hf
  simpa only [Submodule.map_comap_eq_of_surjective hs] using
    (fg_closed_fin_power h n (N.comap f) hComap).map f

private theorem topologicallyNoetherian_iff_closed_ideals {C : Type*} [Ring C] [TopologicalSpace C]
    [IsTopologicalRing C] [CompactSpace C] [T2Space C] :
    TopologicallyNoetherian C ↔ ∀ A : Ideal C, IsClosed (A : Set C) → A.FG := by
  constructor
  · intro h A hA
    have htop : TopologicallyFG (⊤ : Submodule C C) := by
      refine ⟨{1}, Set.finite_singleton _, ?_⟩
      change closure ((Ideal.span {1} : Ideal C) : Set C) = Set.univ
      rw [Ideal.span_singleton_one, Submodule.top_coe, closure_univ]
    exact fg_iff_topologicallyFG.2 (h C htop A hA)
  · intro h M _ _ _ _ _ hM N hN
    let q := (SeparationQuotient.mkCLM C M).toLinearMap
    have hq : Function.Surjective q := SeparationQuotient.surjective_mk
    have hInd : Topology.IsInducing q := SeparationQuotient.isInducing_mk
    have hImageClosure (S : Set M) : q '' closure S = closure (q '' S) := by
      rw [hInd.closure_eq_preimage_closure_image, Set.image_preimage_eq _ hq]
    have hImageSpan (S : Set M) :
        q '' (Submodule.span C S : Set M) =
          (Submodule.span C (q '' S) : Set (SeparationQuotient M)) := by
      rw [← Submodule.map_coe, Submodule.map_span]
    obtain ⟨S, hSFinite, hS⟩ := hM
    have hTop : TopologicallyFG (⊤ : Submodule C (SeparationQuotient M)) := by
      refine ⟨q '' S, hSFinite.image _, ?_⟩
      rw [← hImageSpan, ← hImageClosure, hS, Submodule.top_coe, Set.image_univ,
        hq.range_eq, Submodule.top_coe]
    have hImageClosed : IsClosed (N.map q : Set (SeparationQuotient M)) :=
      SeparationQuotient.isClosedMap_mk _ hN
    obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      (fg_closed_submodule_of_fg_closed_ideals h hTop _ hImageClosed)
    choose w hw using fun i : Fin n => hq (v i)
    have hRange : q '' Set.range w = Set.range v := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext hw)
    have hSat : q ⁻¹' (N.map q : Set (SeparationQuotient M)) = (N : Set M) :=
      SeparationQuotient.preimage_image_mk_closed hN
    refine ⟨Set.range w, Set.finite_range _, ?_⟩
    rw [hInd.closure_eq_preimage_closure_image, hImageSpan, hRange, hv,
      hImageClosed.closure_eq, hSat]

private theorem completion_criterion (R : Type*) [Ring R] :
    TopologicallyNoetherian (ProfiniteCompletion R) ↔ FiniteQuotientCriterion R := by
  rw [topologicallyNoetherian_iff_closed_ideals]
  constructor
  · intro h J hJ
    let A := compatibleFamilyIdeal J
    obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      (h A (compatibleFamilyIdeal_closed J))
    refine ⟨n, fun I => ⟨fun i => projection I (v i), ?_⟩⟩
    rw [← image_span, show Ideal.span (Set.range v) = A from hv, compatibleFamilyIdeal_image hJ]
  · intro h A hA
    obtain ⟨n, hn⟩ := h (fun I => A.map (projection I))
      (fun _ _ hIK => projection_map_factor hIK A)
    exact fg_of_bounded_images A hA n hn

private abbrev PrimeIndex := {p : ℕ // p.Prime}

private abbrev L := LaurentPolynomial ℤ

private abbrev B (p : PrimeIndex) := TruncRing p.val p.val

private instance (p : PrimeIndex) : Finite (B p) :=
  truncRing_finite _ _ p.property.pos

private def laurentFiniteQuotient {R : Type*} [Ring R] (f : R →+* L) (p : PrimeIndex) :
    R →+* B p :=
  (laurentQuotient p.val p.val).comp f

private def finiteImage {R : Type*} [Ring R] (f : R →+* L) (p : PrimeIndex) :
    ProfiniteCompletion R →+* B p :=
  extendFinite (laurentFiniteQuotient f p)

private theorem finiteImage_continuous {R : Type*} [Ring R] (f : R →+* L) (p : PrimeIndex)
    [TopologicalSpace (B p)] : Continuous (finiteImage f p) :=
  extendFinite_continuous (laurentFiniteQuotient f p)

private theorem finiteImages_surjective {R : Type*} [CommRing R] (f : R →+* L)
    (hf : Function.Surjective f) : Function.Surjective (RingHom.pi (finiteImage f)) := by
  refine extendFinite_pi_surjective (B := B) (laurentFiniteQuotient f) ?_ ?_
  · intro p
    exact (laurentQuotient_surjective p.val p.val).comp hf
  · intro p q hpq
    let a : R := (p.val : R) ^ (p.val + 1)
    let b : R := (q.val : R) ^ (q.val + 1)
    have h₁ : a ∈ RingHom.ker (laurentFiniteQuotient f p) := by
      apply RingHom.mem_ker.2
      change laurentQuotient p.val p.val (f ((p.val : R) ^ (p.val + 1))) = 0
      rw [map_pow, map_natCast]
      exact laurentQuotient_kills p.val p.val
    have h₂ : b ∈ RingHom.ker (laurentFiniteQuotient f q) := by
      apply RingHom.mem_ker.2
      change laurentQuotient q.val q.val (f ((q.val : R) ^ (q.val + 1))) = 0
      rw [map_pow, map_natCast]
      exact laurentQuotient_kills q.val q.val
    have hnat := (Nat.coprime_primes p.property q.property).2
      (fun h => hpq (Subtype.ext h))
    have hint : IsCoprime (p.val : ℤ) (q.val : ℤ) :=
      Nat.isCoprime_iff_coprime.2 hnat
    have hcoprime : IsCoprime a b := by
      simpa only [a, b, map_natCast] using (hint.map (Int.castRingHom R)).pow (m := p.val + 1) (n := q.val + 1)
    obtain ⟨r, s, hrs⟩ := hcoprime
    exact Ideal.isCoprime_iff_exists.2 ⟨r * a, Ideal.mul_mem_left _ _ h₁,
      s * b, Ideal.mul_mem_left _ _ h₂, hrs⟩

private theorem completion_not_noetherian {R : Type*} [CommRing R] (f : R →+* L)
    (hf : Function.Surjective f) :
    ¬ TopologicallyNoetherian (ProfiniteCompletion R) := by
  classical
  intro h
  let _ : ∀ p : PrimeIndex, TopologicalSpace (B p) := fun _ => ⊥
  let _ : ∀ p : PrimeIndex, DiscreteTopology (B p) := fun _ => ⟨rfl⟩
  let C := ProfiniteCompletion R
  let A : Ideal C := ⨅ p, (lastLayer p.val p.val).comap (finiteImage f p)
  have hA : IsClosed (A : Set C) := by
    change IsClosed (↑(⨅ p, (lastLayer p.val p.val).comap (finiteImage f p)) : Set C)
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun p => (isClosed_discrete (lastLayer p.val p.val : Set (B p))).preimage
      (finiteImage_continuous f p)
  rw [topologicallyNoetherian_iff_closed_ideals] at h
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (h A hA)
  obtain ⟨p, hpCard, hpPrime⟩ := Nat.exists_infinite_primes n
  let P : PrimeIndex := ⟨p, hpPrime⟩
  let ϕ := finiteImage f P
  have himage : A.map ϕ = lastLayer p p := by
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.2 (iInf_le _ P)
    · intro x hx
      let y (q : PrimeIndex) : B q := if h : q = P then h.symm ▸ x else 0
      obtain ⟨z, hz⟩ := finiteImages_surjective f hf y
      have hzq (q : PrimeIndex) : finiteImage f q z = y q := congrFun hz q
      have hzA : z ∈ A := by
        apply (Submodule.mem_iInf _).2
        intro q
        change finiteImage f q z ∈ lastLayer q.val q.val
        rw [hzq]
        by_cases hq : q = P
        · subst q
          simpa [y] using hx
        · simp [y, hq]
      exact (by simpa [ϕ, y] using hzq P : ϕ z = x) ▸ Ideal.mem_map_of_mem ϕ hzA
  have hspan : Ideal.span (Set.range fun i => ϕ (v i)) = lastLayer p p := by
    rw [← image_span, show Ideal.span (Set.range v) = A from hv, himage]
  have hbound := layer_needs_generators hpPrime.one_lt (fun i => ϕ (v i)) hspan
  rw [Fintype.card_fin] at hbound
  have : p + 1 ≤ n := hbound
  omega

private def laurentEquiv : L ≃+* MonoidAlgebra ℤ (Multiplicative ℤ) :=
  AddMonoidAlgebra.toMultiplicative ℤ ℤ

private theorem cyclic_group_ring_noetherian :
    IsNoetherianRing (MonoidAlgebra ℤ (Multiplicative ℤ)) := by
  have : IsNoetherianRing L :=
    IsLocalization.isNoetherianRing (Submonoid.powers (X : ℤ[X])) _ inferInstance
  exact isNoetherianRing_of_ringEquiv L laurentEquiv

private theorem finite_group_criterion (G : Type*) [Group G] [Finite G] :
    FiniteQuotientCriterion (MonoidAlgebra ℤ G) := by
  classical
  let _ := Fintype.ofFinite G
  let R := MonoidAlgebra ℤ G
  let b : Module.Basis G ℤ R := MonoidAlgebra.basis G ℤ
  intro J _
  refine ⟨Fintype.card G, fun I => ?_⟩
  let q := Ideal.Quotient.mk I.ideal
  let qZ := q.toAddMonoidHom.toIntLinearMap
  let Q := (J I).restrictScalars ℤ
  let pre := Q.comap qZ
  obtain ⟨n, ⟨bPre⟩⟩ := pre.nonempty_basis_of_pid b
  have hRank : n ≤ Fintype.card G := by
    have hbPre : Module.finrank ℤ pre = n := by
      rw [Module.finrank_eq_card_basis bPre, Fintype.card_fin]
    have hb : Module.finrank ℤ R = Fintype.card G := Module.finrank_eq_card_basis b
    calc
      n = Module.finrank ℤ pre := hbPre.symm
      _ ≤ Module.finrank ℤ R := Submodule.finrank_le pre
      _ = Fintype.card G := hb
  let f := qZ.comp pre.subtype
  let v₀ (i : Fin n) := f (bPre i)
  have hSpanZ : Submodule.span ℤ (Set.range v₀) = Q := by
    change Submodule.span ℤ (Set.range (f ∘ bPre)) = Q
    rw [Set.range_comp, ← Submodule.map_span, bPre.span_eq, Submodule.map_top]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hy
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y
      have hxpre : x ∈ pre := by
        change q x ∈ Q
        rwa [hx]
      exact ⟨⟨x, hxpre⟩, hx⟩
  have hSpan : Ideal.span (Set.range v₀) = J I := by
    apply le_antisymm
    · exact Ideal.span_le.2 (fun _ ⟨i, hi⟩ => hi ▸ (bPre i).property)
    · have hle : Submodule.span ℤ (Set.range v₀) ≤
          (Ideal.span (Set.range v₀)).restrictScalars ℤ :=
        Submodule.span_le.2 (fun _ hx => Ideal.subset_span hx)
      intro y hy
      have hy' : y ∈ Q := hy
      rw [← hSpanZ] at hy'
      exact hle hy'
  let v (i : Fin (Fintype.card G)) := if h : i.val < n then v₀ ⟨i.val, h⟩ else 0
  refine ⟨v, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.2
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val < n
    · rw [← hSpan]
      exact Ideal.subset_span ⟨⟨i.val, hi⟩, by simp [v, hi]⟩
    · simp [v, hi]
  · rw [← hSpan]
    apply Ideal.span_le.2
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨Fin.castLE hRank i, by simp [v, i.isLt]⟩

private theorem infinite_fg_abelian_quotient (G : Type*) [CommGroup G] [Group.FG G]
    (h : ¬ Finite G) : ∃ q : G →* Multiplicative ℤ, Function.Surjective q := by
  classical
  obtain ⟨ι, j, hι, hj, p, hp, e, ⟨eG⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have hj' : Nonempty j := by
    by_contra hEmpty
    let _ : IsEmpty j := not_nonempty_iff.mp hEmpty
    let _ (i : ι) : Finite (Multiplicative (ZMod (p i ^ e i))) := by
      let _ := NeZero.of_pos (pow_pos (hp i).pos (e i))
      infer_instance
    exact h (Finite.of_injective eG eG.injective)
  let i := Classical.choice hj'
  let q : ((j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) →*
      Multiplicative ℤ :=
    (Pi.evalMonoidHom _ i).comp (MonoidHom.fst _ _)
  have hq : Function.Surjective q := fun z => ⟨(fun _ => z, 1), rfl⟩
  exact ⟨q.comp eG.toMonoidHom, hq.comp eG.surjective⟩

private theorem abelian_completion_iff_finite (G : Type*) [CommGroup G] [Group.FG G] :
    TopologicallyNoetherian (ProfiniteCompletion (MonoidAlgebra ℤ G)) ↔ Finite G := by
  constructor
  · intro h
    by_contra hInfinite
    obtain ⟨q, hq⟩ := infinite_fg_abelian_quotient G hInfinite
    let g := MonoidAlgebra.mapDomainRingHom ℤ q
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨a, ha⟩ := Finsupp.mapDomain_surjective hq y.coeff
      exact ⟨MonoidAlgebra.ofCoeff a, MonoidAlgebra.coeff_injective ha⟩
    exact completion_not_noetherian (laurentEquiv.symm.toRingHom.comp g)
      (laurentEquiv.symm.surjective.comp hg) h
  · intro h
    exact (completion_criterion _).2 (finite_group_criterion G)

end

end OMA.S_mo_401192

theorem OMA.solution : type_of% @OMA.S_mo_401192.main := by
  refine ⟨fun G _ _ => completion_criterion (MonoidAlgebra ℤ G), ?_, ?_⟩
  · intro G _ _
    exact abelian_completion_iff_finite G
  · exact ⟨cyclic_group_ring_noetherian,
      completion_not_noetherian laurentEquiv.symm.toRingHom laurentEquiv.symm.surjective⟩
