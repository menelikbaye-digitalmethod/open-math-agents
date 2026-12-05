import OMAStatements.S_mo_283975
import Mathlib

open OMA.S_mo_283975

namespace OMA.P_mo_283975

abbrev A := Localization.Away (2 : ℤ)

theorem odd_scale (p : Polynomial ℤ) (hp : p.Monic) : (p.scaleRoots 2).eval 1 % 2 = 1 := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ,
    Polynomial.coeff_scaleRoots_natDegree, hp.leadingCoeff]
  have h2 : (2 : ℤ) ∣ ∑ i ∈ Finset.range p.natDegree, (p.scaleRoots 2).coeff i * 1 ^ i := by
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_scaleRoots, one_pow, mul_one]
    exact Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _
  obtain ⟨k, hk⟩ := h2
  rw [hk, one_pow, mul_one]
  omega

theorem cast_inj : Function.Injective (Int.castRingHom A) := by
  have h := IsLocalization.injective (M := Submonoid.powers (2 : ℤ)) (S := A)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num))
  intro a b hab
  apply h
  rw [eq_intCast, eq_intCast]
  simpa using hab

end OMA.P_mo_283975

open OMA.P_mo_283975 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283975.main) := by
  intro h
  have hfp := IsLocalization.Away.finitePresentation (R := ℤ) (2 : ℤ) (S := A)
  have hft0 : Algebra.FiniteType ℤ A := inferInstance
  have : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra (R := A)) := by
    convert hft0 using 1 <;> first | rfl | exact Subsingleton.elim _ _
  have : Module.Flat ℤ A := by
    convert IsLocalization.flat A (Submonoid.powers (2 : ℤ)) <;> first | rfl | exact Subsingleton.elim _ _
  have : IsDomain A := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num))
  obtain ⟨d, g, hinj, hfin⟩ := h A
  have hg : ∀ c : ℤ, g (MvPolynomial.C c) = (c : A) := fun c => by
    have := RingHom.ext_int ((g : MvPolynomial (Fin d) ℤ →+* A).comp MvPolynomial.C)
      (Int.castRingHom A)
    exact congrArg (fun φ : ℤ →+* A => φ c) this
  cases d with
  | succ d =>
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (2 : ℤ)) (g (MvPolynomial.X 0))
    simp only [eq_intCast] at hs
    have hs0 : (s : ℤ) ≠ 0 := by
      obtain ⟨k, hk⟩ := s.2
      rw [← hk]; positivity
    have hP : g (MvPolynomial.C (s : ℤ) * MvPolynomial.X 0 - MvPolynomial.C a) = g 0 := by
      rw [map_sub, map_mul, hg, hg, map_zero, mul_comm, hs, sub_self]
    have := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) (hinj hP)
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C, MvPolynomial.coeff_zero] at this
    have hne : (0 : Fin (d + 1) →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h0; have := congrArg (fun f => f 0) h0; simp at this
    rw [if_neg hne] at this
    simp at this
    exact hs0 this
  | zero =>
    have hu : IsUnit (2 : A) := by
      have := IsLocalization.map_units A (⟨2, Submonoid.mem_powers 2⟩ : Submonoid.powers (2 : ℤ))
      rw [eq_intCast] at this
      simpa using this
    obtain ⟨u, hu⟩ := hu
    set x0 : A := ((u⁻¹ : Aˣ) : A) with hx0
    have hinv : (Int.castRingHom A) 2 * x0 = 1 := by
      rw [hx0, eq_intCast, Int.cast_ofNat, ← hu]; simp
    have hint := hfin.to_isIntegral x0
    obtain ⟨p, hpm, hpe⟩ := hint
    change Polynomial.eval₂ (g : MvPolynomial (Fin 0) ℤ →+* A) x0 p = 0 at hpe
    have hcomp : (g : MvPolynomial (Fin 0) ℤ →+* A) =
        (Int.castRingHom A).comp MvPolynomial.constantCoeff := by
      apply RingHom.ext
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add q1 q2 h1 h2 => simp only [map_add] at h1 h2 ⊢; rw [h1, h2]
      | mul_X q i _ => exact Fin.elim0 i
    rw [hcomp, ← Polynomial.eval₂_map] at hpe
    set p' := p.map (MvPolynomial.constantCoeff : MvPolynomial (Fin 0) ℤ →+* ℤ)
    have hm : p'.Monic := hpm.map _
    have h1 := Polynomial.scaleRoots_eval₂_mul (p := p') (Int.castRingHom A) x0 2
    rw [hinv, hpe, mul_zero, Polynomial.eval₂_at_one] at h1
    have h3 : (p'.scaleRoots 2).eval 1 = 0 := cast_inj (by rw [h1, map_zero])
    have := odd_scale p' hm
    rw [h3] at this
    norm_num at this
