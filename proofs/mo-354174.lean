import OMAStatements.S_mo_354174
import Mathlib

private theorem liftOver {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra.Etale R A] (b : R →+* B) (I : Ideal B) (hI : I ^ 2 = ⊥)
    (f : A →+* B ⧸ I) (hf : ∀ r, f (algebraMap R A r) = Ideal.Quotient.mk I (b r)) :
    ∃! g : A →+* B, (∀ r, g (algebraMap R A r) = b r) ∧
      (∀ a, Ideal.Quotient.mk I (g a) = f a) := by
  letI : Algebra R B := b.toAlgebra
  let u : A →ₐ[R] B ⧸ I := { f with commutes' := hf }
  have bij := Algebra.FormallyEtale.comp_bijective R A I hI
  obtain ⟨v, hv⟩ := bij.surjective u
  refine ⟨v.toRingHom, ⟨v.commutes, AlgHom.congr_fun hv⟩, ?_⟩
  intro w hw
  let w' : A →ₐ[R] B := { w with commutes' := hw.1 }
  have he : (Ideal.Quotient.mkₐ R I).comp w' = u := AlgHom.ext hw.2
  exact congrArg AlgHom.toRingHom (bij.injective (he.trans hv.symm))

theorem OMA.solution : type_of% @OMA.S_mo_354174.main := by
  intro p hp R A _ _ _ _ h F hF
  let I : Ideal A := Ideal.span {(p : A)}
  let q := Ideal.Quotient.mk I
  have hI : I ^ 2 = ⊥ := by simp [I, Ideal.span_singleton_pow, h]
  have hz : (p : A ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I) p, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let f : A →+* A ⧸ I :=
    { toFun := fun a => q (a^p)
      map_one' := by simp
      map_mul' := by intro x y; simp [mul_pow]
      map_zero' := by simp [hp.out.ne_zero]
      map_add' := by
        intro x y
        simpa [map_pow, hz] using add_pow_prime_pow_eq hp.out (q x) (q y) 1 }
  exact liftOver ((algebraMap R A).comp F) I hI f (fun r => (hF r).symm)
