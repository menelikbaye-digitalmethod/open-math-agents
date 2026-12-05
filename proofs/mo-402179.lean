import OMAStatements.S_mo_402179

namespace OMA.S_mo_402179

open Polynomial

open scoped IntermediateField.algebraAdjoinAdjoin
open Algebra

private abbrev A := Polynomial ℂ

private noncomputable abbrev baseRing (p : A) := Algebra.adjoin ℂ ({p} : Set A)

private noncomputable def baseGen (p : A) : baseRing p :=
  ⟨p, Algebra.self_mem_adjoin_singleton ℂ p⟩

private theorem monic_translate : IsMonicOfDegree (X - 1 : A) 1 := by
  simpa using isMonicOfDegree_X_sub_one (1 : ℂ)

private theorem degree_f : IsMonicOfDegree f 3 := by
  simpa [f] using (isMonicOfDegree_X ℂ).mul (monic_translate.pow 2)

private theorem degree_g : IsMonicOfDegree g 3 := by
  simpa [g] using ((isMonicOfDegree_X ℂ).pow 2).mul monic_translate

private theorem field_degree (p : A) (hp : IsMonicOfDegree p 3) :
    Module.finrank (K p) L = 3 := by
  change Module.finrank (IntermediateField.adjoin ℂ {algebraMap A L p}) L = 3
  rw [RatFunc.finrank_eq_max_natDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    hp.natDegree_eq]
  norm_num

private theorem field_finite (p : A) (hp : IsMonicOfDegree p 3) :
    Module.Finite (K p) L := by
  by_contra ht
  have h := field_degree p hp
  rw [Module.finrank_of_not_finite ht] at h
  omega

private theorem compositum : K f ⊔ K g = ⊤ := by
  let t : L := RatFunc.X
  have ht0 : t ≠ 0 := RatFunc.X_ne_zero
  have ht1 : t - 1 ≠ 0 := by
    change (algebraMap A L) X - 1 ≠ 0
    rw [← map_one (algebraMap A L), ← map_sub]
    exact (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr monic_translate.monic.ne_zero
  let a := algebraMap A L f
  let b := algebraMap A L g
  have ha : a ∈ K f ⊔ K g :=
    (show K f ≤ K f ⊔ K g from le_sup_left) (IntermediateField.mem_adjoin_simple_self ℂ a)
  have hb : b ∈ K f ⊔ K g :=
    (show K g ≤ K f ⊔ K g from le_sup_right) (IntermediateField.mem_adjoin_simple_self ℂ b)
  have he : b - a = t * (t - 1) := by
    dsimp [a, b, f, g]
    simp only [map_mul, map_pow, map_sub, map_one]
    change t ^ 2 * (t - 1) - t * (t - 1) ^ 2 = _
    ring
  have ht : t = b / (b - a) := by
    rw [eq_div_iff (he ▸ mul_ne_zero ht0 ht1), he]
    dsimp [b, g]
    simp only [map_mul, map_pow, map_sub, map_one]
    change t * (t * (t - 1)) = t ^ 2 * (t - 1)
    ring
  refine top_unique ?_
  rw [← RatFunc.adjoin_X]
  apply IntermediateField.adjoin_le_iff.mpr
  rw [Set.singleton_subset_iff]
  change t ∈ _
  rw [ht]
  exact (K f ⊔ K g).div_mem hb ((K f ⊔ K g).sub_mem hb ha)

private theorem baseRing_isDedekind (p : A) (hp : IsMonicOfDegree p 3) :
    IsDedekindDomain (baseRing p) := by
  have hdeg : p.natDegree ≠ 0 := by rw [hp.natDegree_eq]; decide
  have htr := Polynomial.transcendental p hdeg (by rw [hp.leadingCoeff_eq]; exact one_mem _)
  let e := Polynomial.algEquivOfTranscendental ℂ p htr
  letI : IsPrincipalIdealRing (baseRing p) :=
    IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  infer_instance

private theorem baseRing_fraction (p : A) : IsFractionRing (baseRing p) (K p) := by
  let e := Algebra.RingHom.adjoinAlgebraMapEquiv (A := ℂ) (C := L) p
  let S : Set L := {algebraMap A L p}
  let R' := Algebra.adjoin ℂ S
  haveI : FaithfulSMul R' (K p) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr
      (fun x y h => Subtype.ext (congrArg (fun z : K p => (z : L)) h))
  haveI : IsFractionRing R' (K p) := by
    refine IsFractionRing.of_field R' (K p) ?_
    intro z
    obtain ⟨x, hx, y, hy, h⟩ := IntermediateField.mem_adjoin_iff_div.mp z.property
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext h⟩
  exact IsFractionRing.of_ringEquiv_left e (fun _ => rfl)

private theorem polynomial_integral_over (p : A) (hp : IsMonicOfDegree p 3) :
    Algebra.IsIntegral (baseRing p) A := by
  let P : Polynomial (baseRing p) :=
    p.map (algebraMap ℂ (baseRing p)) - C (baseGen p)
  have hmonic : P.Monic := by
    have hmap : IsMonicOfDegree (p.map (algebraMap ℂ (baseRing p))) 3 :=
      ⟨(hp.monic.natDegree_map _).trans hp.natDegree_eq, hp.monic.map _⟩
    apply (hmap.sub ?_).monic
    simp
  have hx : IsIntegral (baseRing p) (X : A) := by
    refine ⟨P, hmonic, ?_⟩
    change aeval (X : A) P = 0
    unfold P
    rw [aeval_sub, aeval_C, aeval_map_algebraMap, aeval_X_left_apply]
    exact sub_self _
  constructor
  intro q
  induction q using Polynomial.induction_on' with
  | add q r hq hr => exact hq.add hr
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      have hC : IsIntegral (baseRing p) (C a : A) := by
        change IsIntegral (baseRing p) (algebraMap ℂ A a)
        rw [IsScalarTower.algebraMap_apply ℂ (baseRing p) A]
        exact isIntegral_algebraMap
      exact hC.mul (hx.pow _)
open Ideal UniqueFactorizationMonoid

private noncomputable def localOrder {B : Type*} [CommRing B] [IsDedekindDomain B]
    (P : Ideal B) (x : B) : ℕ := by
  classical
  exact (normalizedFactors (Ideal.span {x})).count P

private noncomputable def pointIdeal (a : ℂ) : Ideal A :=
  RingHom.ker (evalRingHom a)

private instance pointIdeal_prime (a : ℂ) : (pointIdeal a).IsPrime := by
  exact RingHom.ker_isPrime (evalRingHom a)

private theorem base_evaluations_agree (p : A) (hp : p.eval 0 = p.eval 1) (r : baseRing p) :
    (r : A).eval 0 = (r : A).eval 1 := by
  obtain ⟨q, hq⟩ := Algebra.adjoin_eq_exists_aeval ℂ p r
  let e (a : ℂ) : A →ₐ[ℂ] ℂ := aeval a
  have he (a : ℂ) : (r : A).eval a = aeval (p.eval a) q := by
    change e a (r : A) = aeval (e a p) q
    rw [← hq, aeval_algHom]
    rfl
  rw [he 0, he 1, hp]

private theorem order_eq_of_galois {E B : Type*} [Field E] [CommRing B]
    [Algebra L E] [FiniteDimensional L E] [Algebra A E] [IsScalarTower A L E]
    [Algebra A B] [Algebra B E] [IsScalarTower A B E] [IsIntegralClosure B A E]
    [IsDedekindDomain B]
    (p : A) (hp : IsMonicOfDegree p 3) (heval : p.eval 0 = p.eval 1)
    (P Q : Ideal B) [P.IsPrime] [Q.IsPrime] (hP0 : P ≠ ⊥) (hQ0 : Q ≠ ⊥)
    (hP : P.comap (algebraMap A B) = pointIdeal 0)
    (hQ : Q.comap (algebraMap A B) = pointIdeal 1)
    (hGal : IsGalois (K p) E) :
    localOrder P (algebraMap A B p) = localOrder Q (algebraMap A B p) := by
  classical
  let R := baseRing p
  haveI : IsDedekindDomain R := baseRing_isDedekind p hp
  haveI : IsFractionRing R (K p) := baseRing_fraction p
  haveI : Module.Finite (K p) L := field_finite p hp
  haveI : Module.Finite (K p) E := Module.Finite.trans L E
  haveI : IsGalois (K p) E := hGal
  haveI : IsScalarTower R (K p) E := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    change (algebraMap A E) (r : A) = (algebraMap L E) ((algebraMap A L) (r : A))
    exact IsScalarTower.algebraMap_apply A L E (r : A)
  haveI : Algebra.IsIntegral R A := polynomial_integral_over p hp
  haveI : IsIntegralClosure B R E := by
    refine ⟨IsIntegralClosure.algebraMap_injective B A E, ?_⟩
    intro x
    exact ⟨fun hx => IsIntegralClosure.isIntegral_iff.mp (hx.tower_top (A := A)),
      fun hx => isIntegral_trans (R := R) (A := A) x (IsIntegralClosure.isIntegral_iff.mpr hx)⟩
  have hcomp (T : Ideal B) (a : ℂ) (hT : T.comap (algebraMap A B) = pointIdeal a) :
      T.comap (algebraMap R B) = (pointIdeal a).comap (algebraMap R A) := by
    rw [IsScalarTower.algebraMap_eq R A B, ← Ideal.comap_comap, hT]
  have hcontraction : Q.comap (algebraMap R B) = P.comap (algebraMap R B) := by
    rw [hcomp Q 1 hQ, hcomp P 0 hP]
    ext r
    change (r : A).eval 1 = 0 ↔ (r : A).eval 0 = 0
    rw [base_evaluations_agree p heval r]
  let q := P.comap (algebraMap R B)
  have hP' : P ∈ primesOver q B := ⟨inferInstance, (liesOver_iff _ _).mpr rfl⟩
  have hQ' : Q ∈ primesOver q B := ⟨inferInstance, (liesOver_iff _ _).mpr hcontraction.symm⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq (R := R) (K := K p)
    (L := E) (S := B) hP' hQ'
  let J : Ideal R := Ideal.span {baseGen p}
  have hJ : J.map (algebraMap R B) = Ideal.span {algebraMap A B p} := by
    dsimp [J]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hinj : Function.Injective (algebraMap A B) := by
    have h : Function.Injective ((algebraMap B E).comp (algebraMap A B)) := by
      rw [← IsScalarTower.algebraMap_eq A B E, IsScalarTower.algebraMap_eq A L E]
      exact (algebraMap L E).injective.comp (IsFractionRing.injective A L)
    intro x y heq
    exact h (congrArg (algebraMap B E) heq)
  have hJ0 : J.map (algebraMap R B) ≠ ⊥ := by
    rw [hJ]
    exact mt Ideal.span_singleton_eq_bot.mp ((map_ne_zero_iff _ hinj).mpr hp.monic.ne_zero)
  have heq := Ideal.ramificationIdx'_comap_eq J (galRestrict R (K p) E B σ) P
  rw [hσ, IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hJ0 inferInstance hQ0,
    IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hJ0 inferInstance hP0, hJ] at heq
  simpa [localOrder] using heq.symm
private theorem localOrder_pos_iff {B : Type*} [CommRing B] [IsDedekindDomain B]
    {P : Ideal B} [P.IsPrime] {x : B} (hx : x ≠ 0) :
    0 < localOrder P x ↔ x ∈ P := by
  classical
  have hx' : Ideal.span {x} ≠ (0 : Ideal B) := by
    rw [Ideal.zero_eq_bot]
    exact mt Ideal.span_singleton_eq_bot.mp hx
  rw [localOrder, Multiset.count_pos, Ideal.mem_normalizedFactors_iff hx',
    Ideal.span_singleton_le_iff_mem]
  exact and_iff_right inferInstance

private theorem localOrder_mul {B : Type*} [CommRing B] [IsDedekindDomain B]
    (P : Ideal B) {x y : B} (hx : x ≠ 0) (hy : y ≠ 0) :
    localOrder P (x * y) = localOrder P x + localOrder P y := by
  classical
  have hx' : Ideal.span {x} ≠ (0 : Ideal B) := by
    rw [Ideal.zero_eq_bot]
    exact mt Ideal.span_singleton_eq_bot.mp hx
  have hy' : Ideal.span {y} ≠ (0 : Ideal B) := by
    rw [Ideal.zero_eq_bot]
    exact mt Ideal.span_singleton_eq_bot.mp hy
  simp only [localOrder, ← Ideal.span_singleton_mul_span_singleton,
    normalizedFactors_mul hx' hy', Multiset.count_add]

private theorem localOrder_sq {B : Type*} [CommRing B] [IsDedekindDomain B]
    (P : Ideal B) {x : B} (hx : x ≠ 0) :
    localOrder P (x ^ 2) = 2 * localOrder P x := by
  rw [pow_two, localOrder_mul P hx hx, two_mul]

private theorem no_simultaneous {E : Type*} [Field E] [Algebra L E] [FiniteDimensional L E]
    (hf : IsGalois (K f) E) (hg : IsGalois (K g) E) : False := by
  letI : Algebra A E := Algebra.compHom E (algebraMap A L)
  haveI : IsScalarTower A L E := IsScalarTower.of_algebraMap_eq' rfl
  let B := integralClosure A E
  haveI : Algebra.IsSeparable L E := by infer_instance
  haveI : IsDedekindDomain B := integralClosure.isDedekindDomain A L E
  have hinj : Function.Injective (algebraMap A B) := by
    have h : Function.Injective ((algebraMap B E).comp (algebraMap A B)) := by
      rw [← IsScalarTower.algebraMap_eq A B E, IsScalarTower.algebraMap_eq A L E]
      exact (algebraMap L E).injective.comp (IsFractionRing.injective A L)
    intro x y heq
    exact h (congrArg (algebraMap B E) heq)
  haveI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  obtain ⟨⟨P, hPprime, hPover⟩⟩ := (inferInstance : Nonempty (primesOver (pointIdeal 0) B))
  obtain ⟨⟨Q, hQprime, hQover⟩⟩ := (inferInstance : Nonempty (primesOver (pointIdeal 1) B))
  haveI : P.IsPrime := hPprime
  haveI : Q.IsPrime := hQprime
  have hP : P.comap (algebraMap A B) = pointIdeal 0 := (liesOver_iff _ _).mp hPover |>.symm
  have hQ : Q.comap (algebraMap A B) = pointIdeal 1 := (liesOver_iff _ _).mp hQover |>.symm
  let x : B := algebraMap A B X
  let y : B := algebraMap A B (X - 1)
  have hx : x ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
  have hy : y ≠ 0 := (map_ne_zero_iff _ hinj).mpr monic_translate.monic.ne_zero
  have hxP : x ∈ P := by
    change (X : A) ∈ P.comap (algebraMap A B)
    rw [hP]
    simp [pointIdeal]
  have hyQ : y ∈ Q := by
    change (X - 1 : A) ∈ Q.comap (algebraMap A B)
    rw [hQ]
    simp [pointIdeal]
  have hyP : y ∉ P := by
    change (X - 1 : A) ∉ P.comap (algebraMap A B)
    rw [hP]
    simp [pointIdeal]
  have hxQ : x ∉ Q := by
    change (X : A) ∉ Q.comap (algebraMap A B)
    rw [hQ]
    simp [pointIdeal]
  have hP0 : P ≠ ⊥ := fun h => hx (by rwa [h, Ideal.mem_bot] at hxP)
  have hQ0 : Q ≠ ⊥ := fun h => hy (by rwa [h, Ideal.mem_bot] at hyQ)
  have hxPositive := (localOrder_pos_iff hx).mpr hxP
  have hyPositive := (localOrder_pos_iff hy).mpr hyQ
  have hyP0 : localOrder P y = 0 := by
    by_contra h
    exact hyP ((localOrder_pos_iff hy).mp (Nat.pos_of_ne_zero h))
  have hxQ0 : localOrder Q x = 0 := by
    by_contra h
    exact hxQ ((localOrder_pos_iff hx).mp (Nat.pos_of_ne_zero h))
  have heqf := order_eq_of_galois f degree_f (by simp [f]) P Q hP0 hQ0 hP hQ hf
  have heqg := order_eq_of_galois g degree_g (by simp [g]) P Q hP0 hQ0 hP hQ hg
  change localOrder P (algebraMap A B (X * (X - 1) ^ 2)) =
    localOrder Q (algebraMap A B (X * (X - 1) ^ 2)) at heqf
  change localOrder P (algebraMap A B (X ^ 2 * (X - 1))) =
    localOrder Q (algebraMap A B (X ^ 2 * (X - 1))) at heqg
  simp only [map_mul, map_pow] at heqf heqg
  change localOrder P (x * y ^ 2) = localOrder Q (x * y ^ 2) at heqf
  change localOrder P (x ^ 2 * y) = localOrder Q (x ^ 2 * y) at heqg
  rw [localOrder_mul P hx (pow_ne_zero _ hy), localOrder_mul Q hx (pow_ne_zero _ hy),
    localOrder_sq P hy, localOrder_sq Q hy, hyP0, hxQ0] at heqf
  rw [localOrder_mul P (pow_ne_zero _ hx) hy, localOrder_mul Q (pow_ne_zero _ hx) hy,
    localOrder_sq P hx, localOrder_sq Q hx, hyP0, hxQ0] at heqg
  omega

theorem solution :
    Module.finrank (K f) L = 3 ∧ Module.finrank (K g) L = 3 ∧
    Algebra.IsSeparable (K f) L ∧ Algebra.IsSeparable (K g) L ∧
    K f ⊔ K g = ⊤ ∧
    ∀ (E : Type*) [Field E] [Algebra L E] [FiniteDimensional L E],
      ¬ (IsGalois (K f) E ∧ IsGalois (K g) E) := by
  haveI := field_finite f degree_f
  haveI := field_finite g degree_g
  refine ⟨field_degree f degree_f, field_degree g degree_g,
    inferInstance, inferInstance, compositum, ?_⟩
  intro E _ _ _ h
  exact no_simultaneous h.1 h.2

end OMA.S_mo_402179

theorem OMA.solution : type_of% @OMA.S_mo_402179.main := by
  exact OMA.S_mo_402179.solution
