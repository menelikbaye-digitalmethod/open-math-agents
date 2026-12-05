import OMAStatements.S_mo_300968

namespace OMA.S_mo_300968

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MvPolynomial

noncomputable section

private abbrev degreeOfIndex {ι : Type*} (u : ι →₀ ℕ) : ℕ := u.toMultiset.card

private def coordMonomial {R ι : Type*} [CommRing R] [Algebra ℂ R]
    (t : ι → R) (u : ι →₀ ℕ) : R :=
  aeval t (monomial u (1 : ℂ))

private lemma coord_add {R ι : Type*} [CommRing R] [Algebra ℂ R]
    (t : ι → R) (u v : ι →₀ ℕ) :
    coordMonomial t (u + v) = coordMonomial t u * coordMonomial t v := by
  simp [coordMonomial, ← map_mul, monomial_mul]

private lemma coord_single {R ι : Type*} [CommRing R] [Algebra ℂ R]
    (t : ι → R) (i : ι) :
    coordMonomial t (Finsupp.single i 1) = t i := by
  exact aeval_X t i

private lemma degree_add {ι : Type*} (u v : ι →₀ ℕ) :
    degreeOfIndex (u + v) = degreeOfIndex u + degreeOfIndex v := by
  simp [degreeOfIndex]

private lemma degree_single {ι : Type*} (i : ι) :
    degreeOfIndex (Finsupp.single i 1) = 1 := by
  simp [degreeOfIndex, Finsupp.toMultiset_single]

private lemma index_induction {ι : Type*} {P : (ι →₀ ℕ) → Prop}
    (h0 : P 0) (hs : ∀ u i, P u → P (u + Finsupp.single i 1)) (u : ι →₀ ℕ) : P u := by
  classical
  rw [← Finsupp.toMultiset_toFinsupp u]
  induction u.toMultiset using Multiset.induction_on with
  | empty => simpa using h0
  | cons i w ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, add_comm]
    exact hs _ _ ih

private lemma coord_mem {R ι : Type*} [CommRing R] [Algebra ℂ R]
    (m : Ideal R) (t : ι → R) (ht : ∀ i, t i ∈ m) (u : ι →₀ ℕ) :
    coordMonomial t u ∈ m ^ degreeOfIndex u := by
  induction u using index_induction with
  | h0 => simp [degreeOfIndex]
  | hs u i ih =>
    rw [coord_add, coord_single, degree_add, degree_single, pow_succ]
    exact Ideal.mul_mem_mul ih (ht i)

private lemma der_mem_pow {R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (m : Ideal R) (d : ℕ) {x : R}
    (hx : x ∈ m ^ (d + 1)) : D x ∈ m ^ d := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ ha
      · rw [mul_comm, pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb
    · intro a b ha hb
      exact map_add D a b ▸ Ideal.add_mem _ ha hb

private lemma word_mem_pow {R ι : Type*} [CommRing R] [Algebra ℂ R]
    (D : ι → Derivation ℂ R R) (m : Ideal R) (w : List ι) (k : ℕ) {x : R}
    (hx : x ∈ m ^ (k + w.length)) : wordOp D w x ∈ m ^ k := by
  induction w generalizing x with
  | nil => simpa [wordOp] using hx
  | cons i w ih =>
    change wordOp D w (D i x) ∈ m ^ k
    apply ih
    apply der_mem_pow
    simpa [Nat.add_assoc] using hx

private lemma ordered_monomial {R : Type*} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (e : R →ₐ[ℂ] ℂ) (D : Fin n → Derivation ℂ R R)
    (u : Fin n →₀ ℕ) (c : ℂ) :
    orderedMap e D (monomial u c) =
      c • (e.toLinearMap.comp (wordOp D ((u.toMultiset.sort).reverse))) := by
  change (Finsupp.lsum ℂ _) (Finsupp.single u c) = _
  rw [Finsupp.lsum_single]
  rfl

private lemma compose_aeval_zero {R ι : Type*} [CommRing R] [Algebra ℂ R]
    (e : R →ₐ[ℂ] ℂ) (t : ι → R) (ht : ∀ i, e (t i) = 0) (p : MvPolynomial ι ℂ) :
    e (aeval t p) = coeff 0 p := by
  have h : e.comp (aeval t) = aeval (fun _ : ι => (0 : ℂ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ht]
  change (e.comp (aeval t)) p = _
  rw [h, aeval_zero', constantCoeff_eq]
  rfl

private lemma der_coord_error {R ι : Type*} [CommRing R] [Algebra ℂ R] [DecidableEq ι]
    (e : R →ₐ[ℂ] ℂ) (t : ι → R) (ht : ∀ i, e (t i) = 0)
    (D : Derivation ℂ R R) (j : ι) (hD : ∀ i, e (D (t i)) = if j = i then 1 else 0)
    (u : ι →₀ ℕ) (c : ℂ) :
    D (aeval t (monomial u c)) - aeval t (pderiv j (monomial u c)) ∈
      RingHom.ker e.toRingHom ^ degreeOfIndex u := by
  let m := RingHom.ker e.toRingHom
  have ht' (i) : t i ∈ m := ht i
  have hX (i) : D (t i) - aeval t (pderiv j (X i : MvPolynomial ι ℂ)) ∈ m := by
    change e (D (t i) - aeval t (pderiv j (X i : MvPolynomial ι ℂ))) = 0
    rw [map_sub, hD, pderiv_X]
    split <;> simp_all
  change _ ∈ m ^ degreeOfIndex u
  induction u using index_induction with
  | h0 => simp [degreeOfIndex]
  | hs u i ih =>
    rw [monomial_add_single, pow_one, degree_add, degree_single, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_mul, map_add, map_mul, map_mul,
      aeval_X]
    have hA : aeval t (monomial u c) ∈ m ^ degreeOfIndex u := by
      rw [show monomial u c = C c * monomial u 1 by rw [C_mul_monomial, mul_one], map_mul]
      exact Ideal.mul_mem_left _ _ (coord_mem m t ht' u)
    convert Ideal.add_mem (m ^ (degreeOfIndex u + 1))
      (Ideal.mul_mem_mul hA (hX i)) (Ideal.mul_mem_mul ih (ht' i)) using 1
    ring

private def partialWord {ι : Type*} (w : List ι) : Module.End ℂ (MvPolynomial ι ℂ) :=
  wordOp (fun i => pderiv i) w

private lemma compare_word {R ι : Type*} [CommRing R] [Algebra ℂ R] [DecidableEq ι]
    (e : R →ₐ[ℂ] ℂ) (t : ι → R) (ht : ∀ i, e (t i) = 0)
    (D : ι → Derivation ℂ R R) (hD : ∀ j i, e (D j (t i)) = if j = i then 1 else 0)
    (w : List ι) (u : ι →₀ ℕ) (c : ℂ) (h : w.length ≤ degreeOfIndex u) :
    wordOp D w (aeval t (monomial u c)) -
      aeval t (partialWord w (monomial u c)) ∈
        RingHom.ker e.toRingHom ^ (degreeOfIndex u - w.length + 1) := by
  let m := RingHom.ker e.toRingHom
  change _ ∈ m ^ _
  induction w generalizing u c with
  | nil => simp [wordOp, partialWord]
  | cons i w ih =>
    change wordOp D w (D i (aeval t (monomial u c))) -
      aeval t (partialWord w (pderiv i (monomial u c))) ∈ m ^ _
    have he := der_coord_error e t ht (D i) i (hD i) u c
    have hlen : degreeOfIndex u - (i :: w).length + 1 + w.length = degreeOfIndex u := by
      simp only [List.length_cons] at h ⊢
      omega
    have hfirst := word_mem_pow D m w (degreeOfIndex u - (i :: w).length + 1)
      (hlen.symm ▸ he)
    rw [map_sub] at hfirst
    have hsecond : wordOp D w (aeval t (pderiv i (monomial u c))) -
        aeval t (partialWord w (pderiv i (monomial u c))) ∈
        m ^ (degreeOfIndex u - (i :: w).length + 1) := by
      rw [pderiv_monomial]
      by_cases hi : u i = 0
      · simp [hi]
      · have hsu : Finsupp.single i 1 ≤ u := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
        have hdec : degreeOfIndex (u - Finsupp.single i 1) + 1 = degreeOfIndex u := by
          conv_lhs => arg 2; rw [← degree_single i]
          rw [← degree_add, tsub_add_cancel_of_le hsu]
        have hh : w.length ≤ degreeOfIndex (u - Finsupp.single i 1) := by
          simp only [List.length_cons] at h
          omega
        convert ih _ _ hh using 2
        simp only [List.length_cons]
        omega
    convert Ideal.add_mem _ hfirst hsecond using 1
    abel

private def wordIndex {ι : Type*} [DecidableEq ι] (w : List ι) : ι →₀ ℕ :=
  (w : Multiset ι).toFinsupp

private def weight {ι : Type*} [DecidableEq ι] :
    List ι → (ι →₀ ℕ) → ℂ
  | [], _ => 1
  | i :: w, v => ((v i + wordIndex w i + 1 : ℕ) : ℂ) * weight w v

private lemma weight_ne_zero {ι : Type*} [DecidableEq ι] (w : List ι) (v : ι →₀ ℕ) :
    weight w v ≠ 0 := by
  induction w with
  | nil => simp [weight]
  | cons i w ih =>
    rw [weight]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) ih

private lemma coeff_partialWord {ι : Type*} [DecidableEq ι] (w : List ι)
    (v : ι →₀ ℕ) (p : MvPolynomial ι ℂ) :
    coeff v (partialWord w p) = coeff (v + wordIndex w) p * weight w v := by
  induction w generalizing p with
  | nil => simp [partialWord, wordOp, wordIndex, weight]
  | cons i w ih =>
    change coeff v (partialWord w (pderiv i p)) = _
    rw [ih, coeff_pderiv]
    have hidx : wordIndex (i :: w) = wordIndex w + Finsupp.single i 1 := by
      change Multiset.toFinsupp (i ::ₘ (w : Multiset ι)) = _
      rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, add_comm]
      rfl
    rw [hidx, weight, ← add_assoc, Finsupp.add_apply, Nat.cast_add, Nat.cast_add,
      Nat.cast_one, mul_assoc]
    simp only [Nat.cast_add]

private lemma sorted_index {ι : Type*} [LinearOrder ι] (u : ι →₀ ℕ) :
    wordIndex ((u.toMultiset.sort).reverse) = u := by
  have h : ((u.toMultiset.sort).reverse : Multiset ι) = u.toMultiset := by
    rw [Multiset.coe_reverse, Multiset.sort_eq]
  exact congrArg Multiset.toFinsupp h |>.trans (Finsupp.toMultiset_toFinsupp u)

private lemma top_pair {R : Type*} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (e : R →ₐ[ℂ] ℂ) (t : Fin n → R) (ht : ∀ i, e (t i) = 0)
    (D : Fin n → Derivation ℂ R R) (hD : ∀ j i, e (D j (t i)) = if j = i then 1 else 0)
    (u v : Fin n →₀ ℕ) (h : degreeOfIndex u = degreeOfIndex v) (c : ℂ) :
    orderedMap e D (monomial u c) (coordMonomial t v) =
      if v = u then c * weight ((u.toMultiset.sort).reverse) 0 else 0 := by
  let w := (u.toMultiset.sort).reverse
  have hw : w.length = degreeOfIndex v := by simpa [w, degreeOfIndex] using h
  have hh := compare_word e t ht D hD w v 1 (le_of_eq hw)
  rw [hw, Nat.sub_self, zero_add, pow_one] at hh
  change e (_ - _) = 0 at hh
  rw [map_sub, sub_eq_zero, compose_aeval_zero e t ht, coeff_partialWord, zero_add,
    sorted_index, coeff_monomial] at hh
  rw [ordered_monomial]
  change c * e (wordOp D w (coordMonomial t v)) = _
  change e (wordOp D w (coordMonomial t v)) = _ at hh
  rw [hh]
  by_cases hvu : v = u
  · subst v
    simp [w]
  · simp [hvu]

private lemma closedPointEval {X : Scheme} (f : X ⟶ complexSpec)
    [LocallyOfFiniteType f] (a : X) (ha : IsClosed ({a} : Set X)) :
    letI := stAlg f a
    Nonempty ((X.presheaf.stalk a) →ₐ[ℂ] ℂ) := by
  letI := stAlg f a
  let κ := X.residueField a
  letI : IsClosedImmersion (X.fromSpecResidueField a) :=
    (isClosed_singleton_iff_isClosedImmersion).mp ha
  obtain ⟨φ, hφ⟩ := Spec.homEquiv.symm.surjective (X.fromSpecResidueField a ≫ f)
  change Spec.map φ = X.fromSpecResidueField a ≫ f at hφ
  have hp : LocallyOfFiniteType (Spec.map φ) := by
    rw [hφ]
    infer_instance
  letI : Algebra ℂ κ := φ.hom.toAlgebra
  letI : Algebra.FiniteType ℂ κ := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hp
  letI : Module.Finite ℂ κ := finite_of_finite_type_of_isJacobsonRing ℂ κ
  let E : ℂ ≃ₐ[ℂ] κ := AlgEquiv.ofBijective (Algebra.ofId ℂ κ)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have hres : (X.fromSpecResidueField a).appTop ≫ (Scheme.ΓSpecIso κ).hom =
      X.presheaf.Γgerm a ≫ X.residue a := by
    rw [Scheme.fromSpecResidueField, Scheme.Hom.comp_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality, Scheme.fromSpecStalk_appTop]
    have hmap : (Spec (X.presheaf.stalk a)).presheaf.map
        (homOfLE le_top : (⊤ : (Spec (X.presheaf.stalk a)).Opens) ⟶ ⊤).op = 𝟙 _ := by
      rw [show (homOfLE le_top : (⊤ : (Spec (X.presheaf.stalk a)).Opens) ⟶ ⊤) =
        𝟙 _ from Subsingleton.elim _ _]
      simp
    rw [hmap]
    simp [Category.assoc, TopCat.Presheaf.Γgerm]
  have hcoeff : φ = constants f ≫ X.presheaf.Γgerm a ≫ X.residue a := calc
    φ = (Scheme.ΓSpecIso _).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso κ).hom := by
      rw [Scheme.ΓSpecIso_naturality]
      simp
    _ = _ := by rw [hφ, Scheme.Hom.comp_appTop]; simp only [constants, Category.assoc, hres]
  refine ⟨{ toRingHom := E.symm.toRingHom.comp (X.residue a).hom
            commutes' := ?_ }⟩
  intro c
  change E.symm (((constants f ≫ X.presheaf.Γgerm a) ≫ X.residue a) c) = c
  rw [Category.assoc, ← hcoeff]
  exact E.symm_apply_apply c

private lemma eval_surj {R : Type*} [CommRing R] [Algebra ℂ R] (e : R →ₐ[ℂ] ℂ) :
    Function.Surjective e := fun c => ⟨algebraMap ℂ R c, e.commutes c⟩

private lemma coordinates {R : Type*} [CommRing R] [Algebra ℂ R]
    [IsLocalRing R] [IsNoetherianRing R] {n : ℕ}
    (e : R →ₐ[ℂ] ℂ) (D : Fin n → Derivation ℂ R R)
    (B : Module.Basis (Fin n) ℂ (Tangent e)) (hB : ∀ i, B i = tangentValue e (D i)) :
    ∃ t : Fin n → R, (∀ i, e (t i) = 0) ∧
      (∀ j i, e (D j (t i)) = if j = i then 1 else 0) ∧
      Ideal.span (Set.range t) = RingHom.ker e.toRingHom := by
  classical
  let m := RingHom.ker e.toRingHom
  have hm : m = IsLocalRing.maximalIdeal R := IsLocalRing.ker_eq_maximalIdeal _ (eval_surj e)
  letI : Module.Finite ℂ (Module.Dual ℂ m.Cotangent) := Module.Finite.of_basis B
  letI : Module.Finite ℂ m.Cotangent := (Module.finite_dual_iff ℂ).mp inferInstance
  let b : Module.Basis (Fin n) ℂ m.Cotangent :=
    B.dualBasis.map (Module.evalEquiv ℂ m.Cotangent).symm
  have hb (i j : Fin n) : B j (b i) = if j = i then 1 else 0 := by
    change B j ((Module.evalEquiv ℂ m.Cotangent).symm (B.dualBasis i)) = _
    rw [Module.apply_evalEquiv_symm_apply, B.dualBasis_apply_self]
  choose lifts hlifts using fun i => m.toCotangent_surjective (b i)
  let t (i : Fin n) : R := lifts i
  have ht (i : Fin n) : t i ∈ m := (lifts i).2
  refine ⟨t, ht, ?_, le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr ht)) ?_⟩
  · intro j i
    have hv : (tangentValue e (D j)) (m.toCotangent (lifts i)) = e (D j (t i)) := rfl
    rw [← hv, ← hB, hlifts, hb]
  · apply Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian m) (hm ▸ IsLocalRing.maximalIdeal_le_jacobson ⊥)
    intro x hx
    let z : m := ⟨x, hx⟩
    let y : m := ∑ i, b.repr (m.toCotangent z) i • lifts i
    have hy : m.toCotangent z = m.toCotangent y := by
      let L := m.toCotangent.restrictScalars ℂ
      change m.toCotangent z = L y
      simp only [y, map_sum, map_smul, L, LinearMap.restrictScalars_apply, hlifts]
      exact (b.sum_repr _).symm
    have hsub : x - (y : R) ∈ m • m := by
      change x - (y : R) ∈ m * m
      rw [← pow_two]
      exact m.toCotangent_eq.mp hy
    have hymem : (y : R) ∈ Ideal.span (Set.range t) := by
      let incl := m.subtype.restrictScalars ℂ
      change incl y ∈ _
      rw [show incl y = ∑ i, b.repr (m.toCotangent z) i • t i by
        simp [y, incl, t]]
      apply Ideal.sum_mem
      intro i _
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
    exact Submodule.mem_sup.mpr ⟨y, hymem, x - (y : R), hsub, by abel⟩

private lemma word_order {R : Type*} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (e : R →ₐ[ℂ] ℂ) (D : Fin n → Derivation ℂ R R)
    (u : Fin n →₀ ℕ) (c : ℂ) :
    orderedMap e D (monomial u c) ∈ DistLE (RingHom.ker e.toRingHom) (degreeOfIndex u) := by
  let m := RingHom.ker e.toRingHom
  intro x hx
  change x ∈ m ^ (degreeOfIndex u + 1) at hx
  rw [ordered_monomial]
  change c * e (wordOp D ((u.toMultiset.sort).reverse) x) = 0
  have hw := word_mem_pow D m ((u.toMultiset.sort).reverse) 1 (x := x)
    (by simpa [degreeOfIndex, Nat.add_comm] using hx)
  rw [pow_one] at hw
  exact mul_eq_zero_of_right c hw

private lemma map_mem_dist {R : Type*} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (e : R →ₐ[ℂ] ℂ) (D : Fin n → Derivation ℂ R R) (p : MvPolynomial (Fin n) ℂ) :
    orderedMap e D p ∈ Dist (RingHom.ker e.toRingHom) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c => exact Submodule.mem_iSup_of_mem (degreeOfIndex u) (word_order e D u c)
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq

private lemma ordered_injective {R : Type*} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (e : R →ₐ[ℂ] ℂ) (D : Fin n → Derivation ℂ R R)
    (t : Fin n → R) (ht : ∀ i, e (t i) = 0)
    (hD : ∀ j i, e (D j (t i)) = if j = i then 1 else 0) :
    Function.Injective (orderedMap e D) := by
  classical
  apply (LinearMap.ker_eq_bot).mp
  refine LinearMap.ker_eq_bot'.mpr fun p hzero => ?_
  by_contra hp
  have hsupport : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hp (MvPolynomial.support_eq_empty.mp h))
  obtain ⟨v, hv, hmax⟩ := p.support.exists_mem_eq_sup hsupport degreeOfIndex
  have hle (u : Fin n →₀ ℕ) (hu : u ∈ p.support) : degreeOfIndex u ≤ degreeOfIndex v :=
    hmax ▸ Finset.le_sup (f := degreeOfIndex) hu
  have hsum := LinearMap.congr_fun hzero (coordMonomial t v)
  conv_lhs at hsum => arg 1; rw [p.as_sum]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.zero_apply] at hsum
  rw [Finset.sum_eq_single_of_mem v hv] at hsum
  · rw [top_pair e t ht D hD v v rfl, if_pos rfl] at hsum
    exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hv) (weight_ne_zero _ _)) hsum
  · intro u hu huv
    rcases lt_or_eq_of_le (hle u hu) with hlt | heq
    · exact word_order e D u (coeff u p) _ <|
        Ideal.pow_le_pow_right hlt (coord_mem _ t ht v)
    · rw [top_pair e t ht D hD u v heq, if_neg (Ne.symm huv)]

private def degreeMonomials {R : Type*} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (t : Fin n → R) (d : ℕ) : Set R :=
  {x | ∃ u : Fin n →₀ ℕ, degreeOfIndex u = d ∧ x = coordMonomial t u}

private lemma pow_eq_span {R : Type*} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (m : Ideal R) (t : Fin n → R) (ht : ∀ i, t i ∈ m)
    (hgen : Ideal.span (Set.range t) = m) (d : ℕ) :
    m ^ d = Ideal.span (degreeMonomials t d) := by
  apply le_antisymm
  · induction d with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      apply top_le_iff.mpr
      apply Ideal.eq_top_of_isUnit_mem _ (x := 1) _ isUnit_one
      apply Ideal.subset_span
      exact ⟨0, by simp [degreeOfIndex], by simp [coordMonomial]⟩
    | succ d ih =>
      rw [pow_succ]
      apply le_trans (Ideal.mul_mono ih hgen.ge)
      rw [Ideal.span_mul_span]
      apply Ideal.span_le.mpr
      intro x hx
      obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.mp hx
      apply Ideal.subset_span
      exact ⟨u + Finsupp.single i 1, by rw [degree_add, degree_single, hu],
        by rw [coord_add, coord_single]⟩
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hu ▸ coord_mem m t ht u

private lemma kill_top {R : Type*} [CommRing R] [Algebra ℂ R] {n d : ℕ}
    (e : R →ₐ[ℂ] ℂ) (t : Fin n → R) (ht : ∀ i, e (t i) = 0)
    (hgen : Ideal.span (Set.range t) = RingHom.ker e.toRingHom)
    (φ : Module.Dual ℂ R) (hφ : φ ∈ DistLE (RingHom.ker e.toRingHom) d)
    (hmono : ∀ u, degreeOfIndex u = d → φ (coordMonomial t u) = 0)
    (x : R) (hx : x ∈ RingHom.ker e.toRingHom ^ d) : φ x = 0 := by
  let m := RingHom.ker e.toRingHom
  have hmul (r : R) (u : Fin n →₀ ℕ) (hu : degreeOfIndex u = d) :
      φ (r * coordMonomial t u) = 0 := by
    have hr : r - algebraMap ℂ R (e r) ∈ m := by
      change e (r - algebraMap ℂ R (e r)) = 0
      rw [map_sub, e.commutes]
      exact sub_self _
    have hmem : (r - algebraMap ℂ R (e r)) * coordMonomial t u ∈ m ^ (d + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hr (hu ▸ coord_mem m t ht u)
    have hzero := hφ _ hmem
    rw [sub_mul, map_sub, sub_eq_zero, ← Algebra.smul_def, map_smul, hmono u hu, smul_zero] at hzero
    exact hzero
  have hx' : x ∈ Ideal.span (degreeMonomials t d) := pow_eq_span m t ht hgen d ▸ hx
  suffices ∀ r : R, φ (r * x) = 0 by simpa using this 1
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
  · rintro _ ⟨u, hu, rfl⟩ r
    exact hmul r u hu
  · simp
  · intro x y _ _ hx hy r
    rw [mul_add, map_add, hx, hy, add_zero]
  · intro r x _ hx s
    rw [smul_eq_mul, ← mul_assoc]
    exact hx _

private abbrev DegreeIndex (n d : ℕ) := {u : Fin n →₀ ℕ // degreeOfIndex u = d}

private lemma degreeIndex_finite (n d : ℕ) : Finite (DegreeIndex n d) := by
  classical
  let f (u : DegreeIndex n d) (i : Fin n) : Fin (d + 1) :=
    ⟨u.1 i, Nat.lt_succ_of_le (by
      calc
        u.1 i = u.1.toMultiset.count i := (Finsupp.count_toMultiset u.1 i).symm
        _ ≤ degreeOfIndex u.1 := Multiset.count_le_card _ _
        _ = d := u.2)⟩
  apply Finite.of_injective f
  intro u v h
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun h i)

private lemma top_approximation {R : Type*} [CommRing R] [Algebra ℂ R] {n d : ℕ}
    (e : R →ₐ[ℂ] ℂ) (D : Fin n → Derivation ℂ R R)
    (t : Fin n → R) (ht : ∀ i, e (t i) = 0)
    (hD : ∀ j i, e (D j (t i)) = if j = i then 1 else 0) (φ : Module.Dual ℂ R) :
    ∃ p : MvPolynomial (Fin n) ℂ,
      orderedMap e D p ∈ DistLE (RingHom.ker e.toRingHom) d ∧
      ∀ u, degreeOfIndex u = d → orderedMap e D p (coordMonomial t u) = φ (coordMonomial t u) := by
  classical
  letI := degreeIndex_finite n d
  letI : Fintype (DegreeIndex n d) := Fintype.ofFinite _
  let c (u : DegreeIndex n d) : ℂ :=
    φ (coordMonomial t u.1) / weight ((u.1.toMultiset.sort).reverse) 0
  refine ⟨∑ u : DegreeIndex n d, monomial u.1 (c u), ?_, ?_⟩
  · rw [map_sum]
    apply Submodule.sum_mem
    intro u _
    simpa only [u.2] using word_order e D u.1 (c u)
  · intro u hu
    let v : DegreeIndex n d := ⟨u, hu⟩
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · rw [top_pair e t ht D hD v.1 u rfl, if_pos rfl]
      exact div_mul_cancel₀ _ (weight_ne_zero _ _)
    · intro w _ hw
      rw [top_pair e t ht D hD w.1 u (w.2.trans hu.symm),
        if_neg (fun h => hw (Subtype.ext h.symm))]

private lemma ordered_surjective_on_dist {R : Type*} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (e : R →ₐ[ℂ] ℂ) (D : Fin n → Derivation ℂ R R)
    (t : Fin n → R) (ht : ∀ i, e (t i) = 0)
    (hD : ∀ j i, e (D j (t i)) = if j = i then 1 else 0)
    (hgen : Ideal.span (Set.range t) = RingHom.ker e.toRingHom)
    (φ : Module.Dual ℂ R) (hφ : φ ∈ Dist (RingHom.ker e.toRingHom)) :
    ∃ p, orderedMap e D p = φ := by
  let m := RingHom.ker e.toRingHom
  have hmono : Monotone (DistLE m) := fun _ _ h _ hψ x hx =>
    hψ x (Ideal.pow_le_pow_right (Nat.succ_le_succ h) hx)
  obtain ⟨d, hd⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp hφ
  induction d using Nat.strong_induction_on generalizing φ with
  | h d ih =>
    obtain ⟨p, hp, htop⟩ := top_approximation (d := d) e D t ht hD φ
    have hkill : ∀ x ∈ m ^ d, (φ - orderedMap e D p) x = 0 := by
      apply kill_top e t ht hgen _ (Submodule.sub_mem _ hd hp)
      intro u hu
      rw [LinearMap.sub_apply, htop u hu, sub_self]
    cases d with
    | zero =>
      refine ⟨p, ?_⟩
      ext x
      exact sub_eq_zero.mp (hkill x (by simp)) |>.symm
    | succ d =>
      have hψ : φ - orderedMap e D p ∈ DistLE m d := hkill
      obtain ⟨q, hq⟩ := ih d (Nat.lt_succ_self d) _ (Submodule.mem_iSup_of_mem d hψ) hψ
      exact ⟨q + p, by rw [map_add, hq, sub_add_cancel]⟩

private lemma local_isomorphism {R : Type*} [CommRing R] [Algebra ℂ R]
    [IsLocalRing R] [IsNoetherianRing R] {n : ℕ}
    (e : R →ₐ[ℂ] ℂ) (D : Fin n → Derivation ℂ R R)
    (B : Module.Basis (Fin n) ℂ (Tangent e)) (hB : ∀ i, B i = tangentValue e (D i)) :
    ∃ F : MvPolynomial (Fin n) ℂ ≃ₗ[ℂ] Dist (IsLocalRing.maximalIdeal R),
      ∀ p, (F p).1 = orderedMap e D p := by
  rw [← IsLocalRing.ker_eq_maximalIdeal e.toRingHom (eval_surj e)]
  obtain ⟨t, ht, htD, hgen⟩ := coordinates e D B hB
  let f := (orderedMap e D).codRestrict _ (map_mem_dist e D)
  have hbij : Function.Bijective f := by
    constructor
    · intro p q h
      exact ordered_injective e D t ht htD (congrArg Subtype.val h)
    · intro φ
      obtain ⟨p, hp⟩ := ordered_surjective_on_dist e D t ht htD hgen φ.1 φ.2
      exact ⟨p, Subtype.ext hp⟩
  exact ⟨LinearEquiv.ofBijective f hbij, fun _ => rfl⟩

end

end OMA.S_mo_300968

open OMA.S_mo_300968 AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_300968.main := by
  intro X f hs hf hqc hsep hi a ha
  letI := stAlg f a
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨e⟩ := closedPointEval f a ha
  refine ⟨e, ?_⟩
  intro V hV n b
  let E := LinearEquiv.ofBijective ((tangentValue e ∘ₗ stalkDer f a).domRestrict V) hV
  exact local_isomorphism e (fun i => stalkDer f a (b i).1) (b.map E) (fun _ => rfl)
