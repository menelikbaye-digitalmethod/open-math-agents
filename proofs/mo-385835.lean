import OMAStatements.S_mo_385835

universe u

open AlgebraicGeometry CategoryTheory OMA.S_mo_385835

namespace OMA.P_mo_385835

variable (A : Type u) [CommRing A]

/-- Polynomial ring on the coefficients `x_{a,n}` of the universal arc. -/
abbrev Pol : Type u := MvPolynomial (A × ℕ) ℤ

/-- Evaluation of the coefficient variables along an arc `f : A → R⟦t⟧`. -/
noncomputable def ev (R : Type u) [CommRing R] (f : A →+* PowerSeries R) : Pol A →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p => PowerSeries.coeff p.2 (f p.1))

/-- Relations satisfied by every arc. -/
noncomputable def Rel : Ideal (Pol A) :=
  ⨅ (R : CommRingCat.{u}) (f : A →+* PowerSeries R), RingHom.ker (ev A R f)

/-- The coordinate ring of the arc space. -/
abbrev Arc : Type u := Pol A ⧸ Rel A

theorem key (p q : Pol A)
    (h : ∀ (R : CommRingCat.{u}) (f : A →+* PowerSeries R), ev A R f p = ev A R f q) :
    Ideal.Quotient.mk (Rel A) p = Ideal.Quotient.mk (Rel A) q := by
  rw [Ideal.Quotient.eq]
  simp only [Rel, Ideal.mem_iInf, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact h

theorem ev_X (R : Type u) [CommRing R] (f : A →+* PowerSeries R) (a : A) (n : ℕ) :
    ev A R f (MvPolynomial.X (a, n)) = PowerSeries.coeff n (f a) := by
  simp [ev]

/-- The universal arc. -/
noncomputable def univ : A →+* PowerSeries (Arc A) where
  toFun a := PowerSeries.mk fun n => Ideal.Quotient.mk (Rel A) (MvPolynomial.X (a, n))
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    have h1 : (if n = 0 then (1 : Arc A) else 0)
        = Ideal.Quotient.mk (Rel A) (if n = 0 then 1 else 0) := by
      split_ifs <;> simp
    rw [h1]
    apply key
    intro R f
    rw [ev_X, map_one, PowerSeries.coeff_one]
    split_ifs <;> simp
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    have h1 : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        Ideal.Quotient.mk (Rel A) (MvPolynomial.X (a, p.1)) *
          Ideal.Quotient.mk (Rel A) (MvPolynomial.X (b, p.2)))
        = Ideal.Quotient.mk (Rel A) (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            MvPolynomial.X (a, p.1) * MvPolynomial.X (b, p.2)) := by
      simp [map_sum, map_mul]
    rw [h1]
    apply key
    intro R f
    rw [ev_X, map_mul, PowerSeries.coeff_mul, map_sum]
    simp [map_mul, ev_X]
  map_zero' := by
    ext n
    rw [PowerSeries.coeff_mk, map_zero, ← map_zero (Ideal.Quotient.mk (Rel A))]
    apply key
    intro R f
    rw [ev_X, map_zero, map_zero, map_zero]
  map_add' a b := by
    ext n
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      ← map_add]
    apply key
    intro R f
    rw [ev_X, map_add, map_add, map_add, ev_X, ev_X]

theorem coeff_univ (a : A) (n : ℕ) :
    PowerSeries.coeff n (univ A a) = Ideal.Quotient.mk (Rel A) (MvPolynomial.X (a, n)) := by
  simp [univ]

/-- The classifying map of an arc. -/
noncomputable def lift (R : Type u) [CommRing R] (f : A →+* PowerSeries R) : Arc A →+* R :=
  Ideal.Quotient.lift (Rel A) (ev A R f) (by
    intro p hp
    have h1 := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hp (CommRingCat.of R)) f
    exact RingHom.mem_ker.mp h1)

theorem lift_mk (R : Type u) [CommRing R] (f : A →+* PowerSeries R) (p : Pol A) :
    lift A R f (Ideal.Quotient.mk (Rel A) p) = ev A R f p := by
  simp [lift]

/-- `Arc A` corepresents the arc functor of `Spec A`. -/
noncomputable def arcEquiv (R : Type u) [CommRing R] :
    (Arc A →+* R) ≃ (A →+* PowerSeries R) where
  toFun φ := (PowerSeries.map φ).comp (univ A)
  invFun f := lift A R f
  left_inv φ := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := RingHom.ext_int
        (((lift A R ((PowerSeries.map φ).comp (univ A))).comp
          (Ideal.Quotient.mk (Rel A))).comp MvPolynomial.C)
        ((φ.comp (Ideal.Quotient.mk (Rel A))).comp MvPolynomial.C)
      exact RingHom.congr_fun h r
    · rintro ⟨a, n⟩
      simp only [RingHom.comp_apply, lift_mk, ev_X, PowerSeries.coeff_map, coeff_univ]
  right_inv f := by
    ext a n
    simp only [RingHom.comp_apply, PowerSeries.coeff_map, coeff_univ, lift_mk, ev_X]

theorem arcEquiv_natural (R S : Type u) [CommRing R] [CommRing S] (g : R →+* S)
    (φ : Arc A →+* R) :
    arcEquiv A S (g.comp φ) = (PowerSeries.map g).comp (arcEquiv A R φ) := by
  simp only [arcEquiv, Equiv.coe_fn_mk, PowerSeries.map_comp, RingHom.comp_assoc]

/-- Morphisms in `CommRingCat` out of `Arc A`. -/
noncomputable def homEquivCat (R : CommRingCat.{u}) : (CommRingCat.of (Arc A) ⟶ R) ≃ (Arc A →+* R) where
  toFun f := f.hom
  invFun f := CommRingCat.ofHom f
  left_inv _ := rfl
  right_inv _ := rfl

end OMA.P_mo_385835

open OMA.P_mo_385835 in
theorem OMA.solution : type_of% @OMA.S_mo_385835.main := by
  intro A _
  refine ⟨Spec (CommRingCat.of (Arc A)),
    fun R => Spec.homEquiv.trans ((homEquivCat A R).trans (arcEquiv A R)), ?_⟩
  intro R S g y
  simp only [Equiv.trans_apply, Spec.homEquiv_apply, Spec.preimage_comp, Spec.preimage_map,
    homEquivCat, Equiv.coe_fn_mk, CommRingCat.hom_comp]
  exact arcEquiv_natural A R S g.hom _
