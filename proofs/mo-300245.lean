import OMAStatements.S_mo_300245

noncomputable section

namespace OMA.S_mo_300245

variable {R S : Type} [CommRing R] [CommRing S]

private theorem map_nonzero (e : R ≃+* S) {a : R} (ha : a ≠ 0) : e a ≠ 0 := by
  intro h
  apply ha
  apply e.injective
  simpa only [map_zero] using h

private theorem ideal_map_inverse (e : R ≃+* S) (I : Ideal R) :
    (I.map e).map e.symm = I := by
  ext x
  rw [Ideal.map_symm]
  exact Ideal.apply_mem_of_equiv_iff (f := e)

private theorem dvd_map_iff (e : R ≃+* S) (a b : R) : e a ∣ e b ↔ a ∣ b := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨e.symm d, e.injective ?_⟩
    simpa only [map_mul, RingEquiv.apply_symm_apply] using hd
  · rintro ⟨d, rfl⟩
    exact ⟨e d, map_mul e a d⟩

private theorem tMem_map_forward (e : R ≃+* S) {I : Ideal R} {x : R}
    (h : tMem I x) : tMem (I.map e) (e x) := by
  classical
  obtain ⟨s, hs, hcolon⟩ := h
  refine ⟨s.map e.toEquiv.toEmbedding, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    exact Ideal.mem_map_of_mem e (hs y hy)
  · intro u v hv huv
    obtain ⟨a, rfl⟩ := e.surjective u
    obtain ⟨b, rfl⟩ := e.surjective v
    have hb : b ≠ 0 := by
      intro hzero
      apply hv
      simp only [hzero, map_zero]
    have hgen : ∀ y ∈ s, b ∣ a * y := by
      intro y hy
      apply (dvd_map_iff e b (a * y)).mp
      rw [map_mul]
      exact huv (e y) (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
    simpa only [map_mul] using (dvd_map_iff e b (a * x)).mpr (hcolon a b hb hgen)

private theorem tMem_map (e : R ≃+* S) (I : Ideal R) (x : R) :
    tMem (I.map e) (e x) ↔ tMem I x := by
  constructor
  · intro h
    have h' := tMem_map_forward e.symm h
    rwa [ideal_map_inverse e, RingEquiv.symm_apply_apply] at h'
  · exact tMem_map_forward e

private theorem tEquals_map (e : R ≃+* S) {I J : Ideal R} (h : tEquals I J) :
    tEquals (I.map e) (J.map e) := by
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [tMem_map, Ideal.apply_mem_of_equiv_iff (f := e)]
  exact h x

private def mapTInv (e : R ≃+* S) (I : TInvIdeal R) : TInvIdeal S := by
  refine ⟨I.val.map e, ?_, tEquals_map e I.property.2.1, ?_⟩
  · intro h
    have h' := congrArg (fun J : Ideal S => J.map e.symm) h
    rw [ideal_map_inverse e, Ideal.map_bot] at h'
    exact I.property.1 h'
  · obtain ⟨J, d, hd, hinv⟩ := I.property.2.2
    refine ⟨J.map e, e d, map_nonzero e hd, ?_⟩
    simpa only [Ideal.map_mul, Ideal.map_span, Set.image_singleton] using tEquals_map e hinv

private theorem sameClass_map (e : R ≃+* S) {I J : TInvIdeal R} (h : sameClass I J) :
    sameClass (mapTInv e I) (mapTInv e J) := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  refine ⟨e a, e b, map_nonzero e ha, map_nonzero e hb, ?_⟩
  change Ideal.span {e a} * I.val.map e = Ideal.span {e b} * J.val.map e
  simpa only [Ideal.map_mul, Ideal.map_span, Set.image_singleton] using
    congrArg (fun L : Ideal R => L.map e) h

private def mapTClass (e : R ≃+* S) : TClass R → TClass S :=
  Quot.map (mapTInv e) (fun _ _ h => sameClass_map e h)

private theorem mapTClass_inverse (e : R ≃+* S) (x : TClass R) :
    mapTClass e.symm (mapTClass e x) = x := by
  refine Quot.induction_on x ?_
  intro I
  change Quot.mk _ (mapTInv e.symm (mapTInv e I)) = Quot.mk _ I
  exact congrArg (Quot.mk _) (Subtype.ext (ideal_map_inverse e I.val))

private def tClassEquiv (e : R ≃+* S) : TClass R ≃ TClass S where
  toFun := mapTClass e
  invFun := mapTClass e.symm
  left_inv := mapTClass_inverse e
  right_inv := mapTClass_inverse e.symm

private theorem classProduct_map (e : R ≃+* S) {x y z : TClass R}
    (h : classProduct x y z) :
    classProduct (mapTClass e x) (mapTClass e y) (mapTClass e z) := by
  obtain ⟨I, J, K, rfl, rfl, rfl, h⟩ := h
  refine ⟨mapTInv e I, mapTInv e J, mapTInv e K, rfl, rfl, rfl, ?_⟩
  change tEquals (I.val.map e * J.val.map e) (K.val.map e)
  simpa only [Ideal.map_mul] using tEquals_map e h

private def tClassIso (e : R ≃+* S) : TClassIso R S where
  toEquiv := tClassEquiv e
  map_mul_iff := by
    intro x y z
    constructor
    · exact classProduct_map e
    · intro h
      have h' := classProduct_map e.symm h
      change classProduct ((tClassEquiv e).symm (tClassEquiv e x))
        ((tClassEquiv e).symm (tClassEquiv e y)) ((tClassEquiv e).symm (tClassEquiv e z)) at h'
      simpa only [Equiv.symm_apply_apply] using h'

private def cusp : Subring (Polynomial ℚ) where
  carrier := {p | (Polynomial.derivative p).eval 0 = 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change (Polynomial.derivative p).eval 0 = 0 at hp
    change (Polynomial.derivative q).eval 0 = 0 at hq
    change (Polynomial.derivative (p + q)).eval 0 = 0
    rw [Polynomial.derivative_add, Polynomial.eval_add, hp, hq, add_zero]
  mul_mem' := by
    intro p q hp hq
    change (Polynomial.derivative p).eval 0 = 0 at hp
    change (Polynomial.derivative q).eval 0 = 0 at hq
    change (Polynomial.derivative (p * q)).eval 0 = 0
    simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, hp, hq,
      zero_mul, mul_zero, add_zero]
  neg_mem' := by
    intro p hp
    change (Polynomial.derivative p).eval 0 = 0 at hp
    change (Polynomial.derivative (-p)).eval 0 = 0
    rw [Polynomial.derivative_neg, Polynomial.eval_neg, hp, neg_zero]

private abbrev ExampleDomain := MvPolynomial ℕ ↥cusp

private def square : ↥cusp :=
  ⟨Polynomial.X ^ 2, by
    change (Polynomial.derivative ((Polynomial.X : Polynomial ℚ) ^ 2)).eval 0 = 0
    simp⟩

private def cube : ↥cusp :=
  ⟨Polynomial.X ^ 3, by
    change (Polynomial.derivative ((Polynomial.X : Polynomial ℚ) ^ 3)).eval 0 = 0
    simp⟩

private theorem cusp_pow_relation : cube ^ 2 = square ^ 2 * square := by
  apply Subtype.ext
  change ((Polynomial.X : Polynomial ℚ) ^ 3) ^ 2 =
    (Polynomial.X ^ 2) ^ 2 * Polynomial.X ^ 2
  ring

private theorem cusp_not_dvd : ¬ square ∣ cube := by
  rintro ⟨q, hq⟩
  have hp := congrArg (fun p : ↥cusp => (p : Polynomial ℚ)) hq
  change (Polynomial.X : Polynomial ℚ) ^ 3 = Polynomial.X ^ 2 * (q : Polynomial ℚ) at hp
  have hX : (q : Polynomial ℚ) = Polynomial.X := by
    apply mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero)
    calc
      _ = (Polynomial.X : Polynomial ℚ) ^ 3 := hp.symm
      _ = _ := by ring
  have hn := q.property
  change (Polynomial.derivative (q : Polynomial ℚ)).eval 0 = 0 at hn
  rw [hX] at hn
  simp at hn

private theorem example_not_closed : ¬ IsIntegrallyClosed ExampleDomain := by
  intro h
  let _ : IsIntegrallyClosed ExampleDomain := h
  let C : ↥cusp →+* ExampleDomain := MvPolynomial.C
  have hp : (C square) ^ 2 ∣ (C cube) ^ 2 := by
    refine ⟨C square, ?_⟩
    simpa only [map_mul, map_pow] using congrArg C cusp_pow_relation
  obtain ⟨q, hq⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hp
  let ev : ExampleDomain →+* ↥cusp := MvPolynomial.eval fun _ => 0
  have hh := congrArg ev hq
  rw [map_mul] at hh
  exact cusp_not_dvd ⟨ev q, by simpa only [C, ev, MvPolynomial.eval_C] using hh⟩

private def shiftVariables : ℕ ≃ Option ℕ where
  toFun
    | 0 => none
    | n + 1 => some n
  invFun
    | none => 0
    | some n => n + 1
  left_inv := by
    intro n
    cases n with
    | zero => rfl
    | succ n => rfl
  right_inv := by
    intro n
    cases n with
    | none => rfl
    | some n => rfl

private def polynomialEquiv : ExampleDomain ≃+* Polynomial ExampleDomain :=
  ((MvPolynomial.renameEquiv ↥cusp shiftVariables).trans
    (MvPolynomial.optionEquivLeft ↥cusp ℕ)).toRingEquiv

theorem exists_nonnormal_domain :
    ∃ (R : Type) (ring : CommRing R),
      letI := ring
      ∃ _ : IsDomain R,
        ¬ IsIntegrallyClosed R ∧ Nonempty (TClassIso R (Polynomial R)) := by
  exact ⟨ExampleDomain, inferInstance, inferInstance, example_not_closed,
    ⟨tClassIso polynomialEquiv⟩⟩

end OMA.S_mo_300245

theorem OMA.solution : type_of% @OMA.S_mo_300245.main :=
  OMA.S_mo_300245.exists_nonnormal_domain

end
