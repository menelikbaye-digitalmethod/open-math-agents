import OMAStatements.S_mo_86573

-- Problem: mo-86573 (statement written in this run, statements/mo-86573.lean)
-- Credit: @julianibarz

namespace OMA.Mo86573

open Polynomial


abbrev A := integralClosure ℤ ℂ

-- Twice each trigonometric value is integral. The sine and tangent also contain the factor w² - 1.
lemma lift_angle (p j : ℕ) (hp : p.Prime) (ho : Odd p) :
    ∃ w co si ta : A,
      w ^ (2 * p) = 1 ∧
      (co : ℂ) = 2 * (Real.cos ((j : ℝ) * Real.pi / p) : ℂ) ∧
      (si : ℂ) = 2 * (Real.sin ((j : ℝ) * Real.pi / p) : ℂ) ∧
      (ta : ℂ) = 2 * (Real.tan ((j : ℝ) * Real.pi / p) : ℂ) ∧
      (w ^ 2 - 1 ∣ si) ∧ (w ^ 2 - 1 ∣ ta) := by
  let θ : ℝ := (j : ℝ) * Real.pi / p
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let v : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hwPow : w ^ (2 * p) = 1 := by
    change Complex.exp ((θ : ℂ) * Complex.I) ^ (2 * p) = 1
    rw [← Complex.exp_nat_mul]
    have harg : ((2 * p : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [θ]
      push_cast
      field_simp
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hvPow : v ^ (2 * p) = 1 := by
    change Complex.exp (-(θ : ℂ) * Complex.I) ^ (2 * p) = 1
    rw [neg_mul, Complex.exp_neg, inv_pow]
    change (w ^ (2 * p))⁻¹ = 1
    rw [hwPow, inv_one]
  have hn : 0 < 2 * p := Nat.mul_pos (by decide) hp.pos
  let W : A := ⟨w, IsIntegral.of_pow hn (by rw [hwPow]; exact isIntegral_one)⟩
  let V : A := ⟨v, IsIntegral.of_pow hn (by rw [hvPow]; exact isIntegral_one)⟩
  have hI : IsIntegral ℤ Complex.I := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [pow_two, Complex.I_mul_I]
    exact isIntegral_one.neg
  let I₀ : A := ⟨Complex.I, hI⟩
  let S₀ : A := ∑ k ∈ Finset.range p, (-W ^ 2) ^ k
  let S : ℂ := ∑ k ∈ Finset.range p, (-w ^ 2) ^ k
  let C : ℂ := Real.cos θ
  let T : ℂ := Real.sin θ
  have hw : w = C + T * Complex.I := by
    change Complex.exp ((θ : ℂ) * Complex.I) = _
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hv : v = C - T * Complex.I := by
    change Complex.exp (-(θ : ℂ) * Complex.I) = _
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, neg_mul, sub_eq_add_neg]
  have hwv : w * v = 1 := by
    change Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hco : w + v = 2 * C := by rw [hw, hv]; ring
  have hsi : w - v = 2 * T * Complex.I := by rw [hw, hv]; ring
  have hplus : 1 + w ^ 2 = w * (2 * C) := by
    rw [← hco]
    linear_combination -hwv
  have hminus : w ^ 2 - 1 = w * (2 * T * Complex.I) := by
    rw [← hsi]
    linear_combination hwv
  have hgeom : S * (1 + w ^ 2) = 2 := by
    have h := geom_sum_mul (-w ^ 2) p
    change S * (-w ^ 2 - 1) = (-w ^ 2) ^ p - 1 at h
    rw [ho.neg_pow, ← pow_mul, hwPow] at h
    linear_combination -h
  have hc : C ≠ 0 := by
    intro hz
    rw [hplus, hz, mul_zero, mul_zero, mul_zero] at hgeom
    norm_num at hgeom
  have hS : (S₀ : ℂ) = S := by
    change (integralClosure ℤ ℂ).val (∑ k ∈ Finset.range p, (-W ^ 2) ^ k) = S
    simp only [map_sum, map_pow, map_neg]
    rfl
  refine ⟨W, W + V, -I₀ * (W ^ 2 - 1) * V, -I₀ * (W ^ 2 - 1) * S₀,
    Subtype.ext hwPow, hco, ?_, ?_, ⟨-I₀ * V, by ring⟩, ⟨-I₀ * S₀, by ring⟩⟩
  · change -Complex.I * (w ^ 2 - 1) * v = 2 * T
    rw [hminus]
    calc
      -Complex.I * (w * (2 * T * Complex.I)) * v =
          -(Complex.I * Complex.I) * (w * v) * (2 * T) := by ring
      _ = 2 * T := by rw [Complex.I_mul_I, neg_neg, hwv, mul_one, one_mul]
  · change -Complex.I * (w ^ 2 - 1) * (S₀ : ℂ) = 2 * (Real.tan θ : ℂ)
    rw [hS, Real.tan_eq_sin_div_cos, Complex.ofReal_div, ← mul_div_assoc]
    apply (eq_div_iff hc).mpr
    change -Complex.I * (w ^ 2 - 1) * S * C = 2 * T
    rw [hminus]
    calc
      -Complex.I * (w * (2 * T * Complex.I)) * S * C =
          -(Complex.I * Complex.I) * (T * (S * (w * (2 * C)))) := by ring
      _ = 2 * T := by rw [Complex.I_mul_I, neg_neg, one_mul, ← hplus, hgeom, mul_comm]


-- Frobenius kills each scaled summand modulo p.
lemma lift_sum (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (a b c : ℕ → ℤ) :
    ∃ z : A, (z : ℂ) = 2 * (OMA.S_mo_86573.x0 p a b c : ℂ) ∧ (p : A) ∣ z ^ p := by
  classical
  choose w co si ta hw hco hsi hta hsiD htaD using
    fun j : ℕ => lift_angle p j hp (hp.odd_of_ne_two h2)
  have hsqrt : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (p : ℝ) by positivity)
  have hsint : IsIntegral ℤ (Real.sqrt p : ℂ) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hsqrt]
    exact isIntegral_natCast p
  let s : A := ⟨(Real.sqrt p : ℂ), hsint⟩
  have hs2 : s ^ 2 = (p : A) := Subtype.ext hsqrt
  let z : A := ∑ j ∈ Finset.range p, ((a j : A) * s * co j + (b j : A) * si j + (c j : A) * ta j)
  refine ⟨z, ?_, ?_⟩
  · change (integralClosure ℤ ℂ).val z = _
    unfold z OMA.S_mo_86573.x0
    simp only [map_sum, map_add, map_mul, map_intCast, Complex.ofReal_sum,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (a j : ℂ) * (Real.sqrt p : ℂ) * (co j : ℂ) + (b j : ℂ) * (si j : ℂ) +
      (c j : ℂ) * (ta j : ℂ) = _
    rw [hco, hsi, hta]
    ring
  · let J : Ideal A := Ideal.span {(p : A)}
    let B := A ⧸ J
    let ρ : A →+* B := Ideal.Quotient.mk J
    have hp0 : (p : B) = 0 := by
      rw [← map_natCast ρ]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hz : (ρ z) ^ p = 0 := by
      rcases subsingleton_or_nontrivial B with hB | hB
      · exact hB.elim _ _
      · let : Nontrivial B := hB
        let : CharP B p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
        let : Fact p.Prime := ⟨hp⟩
        have hs : (ρ s) ^ p = 0 := by
          have hsq : (ρ s) ^ 2 = 0 := by
            rw [← map_pow, hs2, map_natCast, hp0]
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp.two_le
          conv_lhs => rw [hk, pow_add, hsq, zero_mul]
        change (frobenius B p) (ρ z) = 0
        unfold z
        rw [map_sum, map_sum]
        apply Finset.sum_eq_zero
        intro j _
        have hw1 : (ρ (w j ^ 2 - 1)) ^ p = 0 := by
          rw [map_sub, map_one, sub_pow_char, one_pow, ← map_pow, ← pow_mul, hw j,
            map_one, sub_self]
        have hleft : (ρ (si j)) ^ p = 0 := by
          obtain ⟨y, hy⟩ := hsiD j
          rw [hy, map_mul, mul_pow, hw1, zero_mul]
        have hright : (ρ (ta j)) ^ p = 0 := by
          obtain ⟨y, hy⟩ := htaD j
          rw [hy, map_mul, mul_pow, hw1, zero_mul]
        change (ρ ((a j : A) * s * co j + (b j : A) * si j + (c j : A) * ta j)) ^ p = 0
        simp only [map_add, map_mul, add_pow_char _ _ p, mul_pow, hs, hleft, hright,
          mul_zero, zero_mul, add_zero]
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    change ρ (z ^ p) = 0
    rw [map_pow]
    exact hz

-- Scale the roots of an integral polynomial and substitute (2X)^p.
lemma annihilator {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (x : ℝ) (u : A)
    (hu : (2 * (x : ℂ)) ^ p = (p : ℂ) * (u : ℂ)) :
    ∃ g : Polynomial ℤ, aeval x g = 0 ∧
      ∃ c : ZMod p, c ≠ 0 ∧ g.map (Int.castRingHom (ZMod p)) = C c * X ^ g.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let red := Int.castRingHom (ZMod p)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact h2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  let q := minpoly ℤ (u : ℂ)
  have hq : q.Monic := minpoly.monic u.property
  let g := (q.scaleRoots (p : ℤ)).comp ((C (2 : ℤ) * X) ^ p)
  have hgdeg : g.natDegree = p * q.natDegree := by
    change ((q.scaleRoots (p : ℤ)).comp ((C (2 : ℤ) * X) ^ p)).natDegree = _
    rw [natDegree_comp, natDegree_scaleRoots, natDegree_pow,
      natDegree_C_mul (by decide : (2 : ℤ) ≠ 0), natDegree_X, mul_one, Nat.mul_comm]
  refine ⟨g, ?_, (2 : ZMod p) ^ g.natDegree, pow_ne_zero _ htwo, ?_⟩
  · have hroot : aeval (x : ℂ) g = 0 := by
      change aeval (x : ℂ) ((q.scaleRoots (p : ℤ)).comp ((C (2 : ℤ) * X) ^ p)) = 0
      rw [aeval_comp, map_pow, map_mul, aeval_C, aeval_X]
      change aeval ((2 * (x : ℂ)) ^ p) (q.scaleRoots (p : ℤ)) = 0
      rw [hu]
      change eval₂ (algebraMap ℤ ℂ) (algebraMap ℤ ℂ (p : ℤ) * (u : ℂ))
        (q.scaleRoots (p : ℤ)) = 0
      rw [scaleRoots_eval₂_mul, ← aeval_def, show aeval (u : ℂ) q = 0 from minpoly.aeval _ _,
        mul_zero]
    apply Complex.ofReal_injective
    change algebraMap ℝ ℂ (aeval x g) = algebraMap ℝ ℂ 0
    rw [← aeval_algebraMap_apply, map_zero]
    exact hroot
  · have hscale : (q.scaleRoots (p : ℤ)).map red = (X : (ZMod p)[X]) ^ q.natDegree := by
      ext i
      rw [coeff_map, coeff_scaleRoots, coeff_X_pow, map_mul, map_pow, map_natCast,
        CharP.cast_eq_zero (ZMod p) p]
      rcases lt_trichotomy i q.natDegree with hi | hi | hi
      · rw [if_neg (ne_of_lt hi), zero_pow (by omega : q.natDegree - i ≠ 0), mul_zero]
      · subst i
        simp [coeff_natDegree, hq.leadingCoeff]
      · rw [if_neg (ne_of_gt hi), coeff_eq_zero_of_natDegree_lt hi, map_zero, zero_mul]
    change map red ((q.scaleRoots (p : ℤ)).comp ((C (2 : ℤ) * X) ^ p)) = _
    rw [map_comp, hscale, pow_comp, X_comp, Polynomial.map_pow, Polynomial.map_mul,
      map_C, map_X, map_ofNat, ← pow_mul, ← hgdeg, mul_pow, ← C_pow]

lemma divides_annihilator (x : ℝ) (f g : Polynomial ℤ) (hf : f.IsPrimitive)
    (hfroot : aeval x f = 0) (hgroot : aeval x g = 0)
    (hfdeg : f.natDegree = (minpoly ℚ x).natDegree) : f ∣ g := by
  apply (hf.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr
  let F := f.map (algebraMap ℤ ℚ)
  change F ∣ g.map (algebraMap ℤ ℚ)
  have hF : F ≠ 0 := by
    intro hz
    exact hf.ne_zero ((Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ ℚ))
      (by simpa only [Polynomial.map_zero] using hz))
  have hFdeg : F.natDegree = (minpoly ℚ x).natDegree := by
    rw [show F.natDegree = f.natDegree from
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) f, hfdeg]
  obtain ⟨k, hk⟩ := minpoly.dvd ℚ x
    (show aeval x F = 0 by simpa only [F, aeval_map_algebraMap] using hfroot)
  have hk0 : k ≠ 0 := by
    intro hz
    exact hF (by simp [hk, hz])
  have hm0 : minpoly ℚ x ≠ 0 := by
    intro hz
    exact hF (by simp [hk, hz])
  have hkd : k.natDegree = 0 := by
    rw [hk, natDegree_mul hm0 hk0] at hFdeg
    omega
  have hkC := eq_C_of_natDegree_eq_zero hkd
  have hkc : k.coeff 0 ≠ 0 := by
    intro hz
    exact hk0 (hkC.trans (by rw [hz, C_0]))
  rw [hk, mul_comm (minpoly ℚ x) k, hkC, C_mul_dvd hkc]
  exact minpoly.dvd ℚ x (by simpa only [aeval_map_algebraMap] using hgroot)

lemma coeff_of_annihilator {p : ℕ} (hp : p.Prime) (f g : Polynomial ℤ) (hfg : f ∣ g)
    (c : ZMod p) (hc : c ≠ 0)
    (hg : g.map (Int.castRingHom (ZMod p)) = C c * X ^ g.natDegree) :
    ∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i := by
  let : Fact p.Prime := ⟨hp⟩
  let red := Int.castRingHom (ZMod p)
  obtain ⟨k, hk⟩ := hfg
  let F := f.map red
  let K := k.map red
  have hprod : F * K = C c * X ^ g.natDegree := by
    change f.map red * k.map red = _
    rw [← Polynomial.map_mul, ← hk]
    exact hg
  have hc0 : C c ≠ 0 := C_ne_zero.mpr hc
  have hX0 : (X : (ZMod p)[X]) ^ g.natDegree ≠ 0 := pow_ne_zero _ X_ne_zero
  have hprod0 : F * K ≠ 0 := hprod ▸ mul_ne_zero hc0 hX0
  have hF : F ≠ 0 := by intro hz; exact hprod0 (by simp [hz])
  have hK : K ≠ 0 := by intro hz; exact hprod0 (by simp [hz])
  have hf0 : f ≠ 0 := by intro hz; exact hF (by simp [F, hz])
  have hk0 : k ≠ 0 := by intro hz; exact hK (by simp [K, hz])
  -- The lowest exponents add to the original degree, so neither factor loses a term at the top.
  have htd := congrArg natTrailingDegree hprod
  rw [natTrailingDegree_mul hF hK, natTrailingDegree_mul hc0 hX0,
    natTrailingDegree_X_pow] at htd
  have hC0 : (C c).natTrailingDegree = 0 := by simp
  rw [hC0, zero_add, hk, natDegree_mul hf0 hk0] at htd
  have hFle : F.natTrailingDegree ≤ f.natDegree :=
    (natTrailingDegree_le_natDegree _).trans natDegree_map_le
  have hKle : K.natTrailingDegree ≤ k.natDegree :=
    (natTrailingDegree_le_natDegree _).trans natDegree_map_le
  intro i hi
  have hcoeff : F.coeff i = 0 := coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change red (f.coeff i) = 0
  simpa only [F, coeff_map] using hcoeff

end OMA.Mo86573

theorem OMA.solution : type_of% @OMA.S_mo_86573.main := by
  intro p hp h2 a b c f hf hroot hdeg
  obtain ⟨z, hz, u, hu⟩ := OMA.Mo86573.lift_sum p hp h2 a b c
  have hx : (2 * (OMA.S_mo_86573.x0 p a b c : ℂ)) ^ p = (p : ℂ) * (u : ℂ) := by
    rw [← hz]
    exact congrArg (fun t : OMA.Mo86573.A => (t : ℂ)) hu
  obtain ⟨g, hg, scalar, hscalar, hmod⟩ :=
    OMA.Mo86573.annihilator hp h2 (OMA.S_mo_86573.x0 p a b c) u hx
  exact OMA.Mo86573.coeff_of_annihilator hp f g
    (OMA.Mo86573.divides_annihilator _ f g hf hroot hg hdeg) scalar hscalar hmod
