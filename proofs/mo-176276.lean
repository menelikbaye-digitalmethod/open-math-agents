import OMAStatements.S_mo_176276

/- References:
The Stacks Project Authors, Example 15.92.9 (2026), https://stacks.math.columbia.edu/tag/0BNU
Louis, When is the natural map from the tensor product of an ideal with the completion an isomorphism? (2014), https://mathoverflow.net/questions/176276
-/

namespace Mo176276

open Polynomial
open scoped TensorProduct

abbrev Coord (n : ℕ) := ZMod (2 ^ (n + 1))
abbrev P := ∀ n : ℕ, Coord n

def baseRing : Subring (ℤ × P) where
  carrier := {x | ∃ N : ℕ, ∀ n > N, x.2 n = (x.1 : Coord n)}
  zero_mem' := ⟨0, fun _ _ => by simp⟩
  one_mem' := ⟨0, fun _ _ => by simp⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun n hn => ?_⟩
    change a.2 n + b.2 n = ((a.1 + b.1 : ℤ) : Coord n)
    rw [Int.cast_add, hN n (lt_of_le_of_lt (le_max_left _ _) hn),
      hM n (lt_of_le_of_lt (le_max_right _ _) hn)]
  mul_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun n hn => ?_⟩
    change a.2 n * b.2 n = ((a.1 * b.1 : ℤ) : Coord n)
    rw [Int.cast_mul, hN n (lt_of_le_of_lt (le_max_left _ _) hn),
      hM n (lt_of_le_of_lt (le_max_right _ _) hn)]
  neg_mem' := by
    rintro a ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    change -(a.2 n) = ((-a.1 : ℤ) : Coord n)
    rw [Int.cast_neg, hN n hn]

abbrev B := ↥baseRing
abbrev A := Polynomial B

noncomputable def coordinate (n : ℕ) : A →+* Coord n :=
  (Pi.evalRingHom Coord n).comp ((RingHom.snd ℤ P).comp
    (baseRing.subtype.comp (evalRingHom 0)))

noncomputable def scalar : A →+* ℤ :=
  (RingHom.fst ℤ P).comp (baseRing.subtype.comp (evalRingHom 0))

def basisElem (k : ℕ) : B :=
  ⟨(0, fun j => if j = k then 1 else 0), k, fun j hj => by
    change (if j = k then 1 else 0) = ((0 : ℤ) : Coord j)
    simp [ne_of_gt hj]⟩

lemma coordinate_basis (j k : ℕ) :
    coordinate j (C (basisElem k)) = if j = k then 1 else 0 := by
  change ((eval 0 (C (basisElem k))).val.2 j) = _
  rw [eval_C]
  rfl

noncomputable def I : Ideal A := Ideal.span {X, X + 2}

lemma X_mem : (X : A) ∈ I := Ideal.subset_span (by simp)
lemma X_add_two_mem : (X + 2 : A) ∈ I := Ideal.subset_span (by simp)
lemma two_mem : (2 : A) ∈ I := by
  simpa using I.sub_mem X_add_two_mem X_mem

lemma regular_generators :
    ∃ S : Finset A, (∀ s ∈ S, s ∈ nonZeroDivisors A) ∧ Ideal.span (S : Set A) = I := by
  classical
  refine ⟨{X, X + 2}, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact monic_X.mem_nonZeroDivisors
    · simpa only [map_ofNat] using (monic_X_add_C (2 : B)).mem_nonZeroDivisors
  · simp [I]

noncomputable def summand (k : ℕ) : A := 2 ^ k * C (basisElem k)

noncomputable def series : AdicCompletion.AdicCauchySequence I A :=
  ⟨fun n => ∑ k ∈ Finset.range n, summand k, by
    intro m n hmn
    change _ ≡ _ [SMOD (I ^ m • (⊤ : Submodule A A))]
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [← neg_sub, neg_mem_iff, Finset.sum_range_sub_sum_range hmn]
    apply Ideal.sum_mem
    intro k hk
    have hmk := (Finset.mem_filter.mp hk).2
    apply Ideal.pow_le_pow_right hmk
    unfold summand
    rw [mul_comm]
    exact (I ^ k).mul_mem_left _ (Ideal.pow_mem_pow two_mem k)⟩

noncomputable def completionElem : AdicCompletion I A := AdicCompletion.mk I A series

lemma twice_summand (k : ℕ) : 2 * summand k = 0 := by
  have h : (2 : B) ^ (k + 1) * basisElem k = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · change (2 : ℤ) ^ (k + 1) * 0 = 0
      simp
    · funext j
      change (2 : Coord j) ^ (k + 1) * (if j = k then 1 else 0) = 0
      by_cases hj : j = k
      · subst j
        simp only [if_true, mul_one]
        exact_mod_cast ZMod.natCast_self (2 ^ (k + 1))
      · simp [hj]
  have hh := congrArg (C (R := B)) h
  rw [map_mul, map_pow, map_ofNat, map_zero, pow_succ', mul_assoc] at hh
  exact hh

lemma twice_completionElem : (2 : AdicCompletion I A) * completionElem = 0 := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_mul, map_zero, completionElem, AdicCompletion.evalₐ_mk, map_ofNat]
  rw [← map_ofNat (Ideal.Quotient.mk (I ^ n)) 2, ← map_mul]
  change Ideal.Quotient.mk (I ^ n) (2 * ∑ k ∈ Finset.range n, summand k) = 0
  simp [Finset.mul_sum, twice_summand]

lemma coord_X (n : ℕ) : coordinate n X = 0 := by
  change (eval 0 (X : A)).val.2 n = _
  rw [eval_X]
  rfl

lemma scalar_X : scalar X = 0 := by
  change (eval 0 (X : A)).val.1 = _
  rw [eval_X]
  rfl

lemma two_pow_coord (n : ℕ) : (2 : Coord n) ^ (n + 1) = 0 := by
  exact_mod_cast ZMod.natCast_self (2 ^ (n + 1))

lemma coordinate_vanishes (n : ℕ) (a : A) (ha : a ∈ I ^ (n + 1)) :
    coordinate n a = 0 := by
  have h : I.map (coordinate n) ≤ Ideal.span {(2 : Coord n)} := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    intro b hb
    change coordinate n b ∈ Ideal.span {(2 : Coord n)}
    rcases hb with hb | hb
    · simpa only [hb, coord_X] using (Ideal.zero_mem (Ideal.span {(2 : Coord n)}))
    · have he : b = (X + 2 : A) := hb
      rw [he, map_add, coord_X, map_ofNat, zero_add]
      exact Ideal.subset_span (Set.mem_singleton _)
  have hpow := Ideal.pow_right_mono h (n + 1)
  rw [← Ideal.map_pow, Ideal.span_singleton_pow, two_pow_coord] at hpow
  exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.zero_mem (⊥ : Ideal (Coord n)))))
    (hpow (Ideal.mem_map_of_mem (coordinate n) ha))

noncomputable def evalCoord (n : ℕ) : AdicCompletion I A →+* Coord n :=
  (Ideal.Quotient.lift _ (coordinate n) (coordinate_vanishes n)).comp
    (AdicCompletion.evalₐ I (n + 1)).toRingHom

lemma evalCoord_algebraMap (n : ℕ) (a : A) :
    evalCoord n (algebraMap A (AdicCompletion I A) a) = coordinate n a := by
  change Ideal.Quotient.lift _ (coordinate n) (coordinate_vanishes n)
    (AdicCompletion.evalₐ I (n + 1) (algebraMap A (AdicCompletion I A) a)) = _
  rw [AdicCompletion.algebraMap_apply]
  simp only [Algebra.algebraMap_self_apply, AdicCompletion.evalₐ_of, Ideal.Quotient.lift_mk]

lemma evalCoord_completionElem (n : ℕ) :
    evalCoord n completionElem = (2 : Coord n) ^ n := by
  change Ideal.Quotient.lift _ (coordinate n) (coordinate_vanishes n)
    (AdicCompletion.evalₐ I (n + 1) (AdicCompletion.mk I A series)) = _
  rw [AdicCompletion.evalₐ_mk, Ideal.Quotient.lift_mk]
  change coordinate n (∑ k ∈ Finset.range (n + 1), summand k) = _
  rw [map_sum, Finset.sum_eq_single n]
  · simp only [summand, map_mul, map_pow, map_ofNat, coordinate_basis,
      if_true, mul_one]
  · intro k _ hk
    simp only [summand, map_mul, map_pow, map_ofNat, coordinate_basis,
      if_neg (Ne.symm hk), mul_zero]
  · simp

def finiteSupport : Ideal P where
  carrier := {x | ∃ N : ℕ, ∀ n > N, x n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun n hn => ?_⟩
    change a n + b n = 0
    rw [hN n (lt_of_le_of_lt (le_max_left _ _) hn),
      hM n (lt_of_le_of_lt (le_max_right _ _) hn), add_zero]
  smul_mem' := by
    rintro a b ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    change a n * b n = 0
    rw [hN n hn, mul_zero]

abbrev Q := P ⧸ finiteSupport

noncomputable def detector : AdicCompletion I A →+* Q :=
  (Ideal.Quotient.mk finiteSupport).comp (RingHom.pi evalCoord)

lemma detector_scalar (a : A) :
    detector (algebraMap A (AdicCompletion I A) a) = (scalar a : Q) := by
  rw [detector, RingHom.comp_apply, ← map_intCast (Ideal.Quotient.mk finiteSupport)]
  apply Ideal.Quotient.eq.mpr
  obtain ⟨N, hN⟩ := (eval 0 a).property
  refine ⟨N, fun n hn => ?_⟩
  change evalCoord n (algebraMap A (AdicCompletion I A) a) - (scalar a : Coord n) = 0
  rw [evalCoord_algebraMap, sub_eq_zero]
  exact hN n hn

lemma detector_nonzero : detector completionElem ≠ 0 := by
  intro h
  have hh := Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨N, hN⟩ := hh
  have he : evalCoord (N + 1) completionElem = 0 := hN _ (Nat.lt_succ_self _)
  rw [evalCoord_completionElem] at he
  have hcast : ((2 ^ (N + 1) : ℕ) : Coord (N + 1)) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using he
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hlt : 2 ^ (N + 1) < 2 ^ (N + 1 + 1) := by
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ (N + 1) := by positivity
    omega
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (by positivity) hd)

lemma scalar_even (a : I) : (2 : ℤ) ∣ scalar (a : A) := by
  apply Ideal.mem_span_singleton.mp
  have h : I ≤ (Ideal.span {(2 : ℤ)}).comap scalar := by
    apply Ideal.span_le.mpr
    intro b hb
    change scalar b ∈ Ideal.span {(2 : ℤ)}
    rcases hb with hb | hb
    · simpa only [hb, scalar_X] using (Ideal.zero_mem (Ideal.span {(2 : ℤ)}))
    · have he : b = (X + 2 : A) := hb
      rw [he, map_add, scalar_X, map_ofNat, zero_add]
      exact Ideal.subset_span (Set.mem_singleton _)
  exact h a.property

lemma multiply_tmul {R : Type} [CommRing R] (J : Ideal R) (a : J)
    (b : AdicCompletion J R) :
    (LinearMap.mul' R (AdicCompletion J R) ∘ₗ
      LinearMap.rTensor (AdicCompletion J R)
        (Algebra.linearMap R (AdicCompletion J R) ∘ₗ J.subtype)) (a ⊗ₜ[R] b) =
      (algebraMap R (AdicCompletion J R)) (a : R) * b := by
  rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
  rfl

end Mo176276

open Mo176276
open scoped TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176276.main) := by
  intro h
  have hinj := @h A _ I regular_generators
  let twoI : I := ⟨2, two_mem⟩
  have ht : twoI ⊗ₜ[A] completionElem = 0 := by
    apply hinj
    rw [LinearMap.map_zero, multiply_tmul]
    change (algebraMap A (AdicCompletion I A)) 2 * completionElem = 0
    rw [map_ofNat]
    exact twice_completionElem
  let : Algebra A Q := ((Int.castRingHom Q).comp scalar).toAlgebra
  let f : I →ₗ[A] Q :=
    { toFun := fun a => ((scalar (a : A) / 2 : ℤ) : Q)
      map_add' := by
        intro a b
        change ((scalar ((a : A) + (b : A)) / 2 : ℤ) : Q) =
          ((scalar (a : A) / 2 : ℤ) : Q) + ((scalar (b : A) / 2 : ℤ) : Q)
        rw [← Int.cast_add, map_add]
        congr 1
        have ha := Int.ediv_mul_cancel (scalar_even a)
        have hb := Int.ediv_mul_cancel (scalar_even b)
        omega
      map_smul' := by
        intro a b
        change ((scalar (a * (b : A)) / 2 : ℤ) : Q) =
          ((scalar a : ℤ) : Q) * ((scalar (b : A) / 2 : ℤ) : Q)
        rw [map_mul, Int.mul_ediv_assoc _ (scalar_even b), Int.cast_mul] }
  let g : AdicCompletion I A →ₗ[A] Q :=
    { toFun := detector
      map_add' := detector.map_add
      map_smul' := by
        intro a b
        change detector ((algebraMap A (AdicCompletion I A)) a * b) =
          (scalar a : Q) * detector b
        rw [map_mul, detector_scalar] }
  let F := LinearMap.mul' A Q ∘ₗ TensorProduct.map f g
  have hz := congrArg F ht
  change F (twoI ⊗ₜ[A] completionElem) = F 0 at hz
  rw [LinearMap.map_zero, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.mul'_apply] at hz
  change ((scalar (2 : A) / 2 : ℤ) : Q) * detector completionElem = 0 at hz
  rw [map_ofNat] at hz
  norm_num at hz
  exact detector_nonzero hz

