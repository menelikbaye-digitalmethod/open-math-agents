import OMAStatements.S_oeis_a333093

section

namespace OMA.A333093

open Polynomial

noncomputable def Qnum : ℤ[X] := 1 - X ^ 2

noncomputable def Qden : ℤ[X] := 1 + X + X ^ 2

noncomputable def delta (p : ℕ) : ℤ[X] := (1 + X) ^ p - 1 - X ^ p

noncomputable def defect (p s : ℕ) : ℤ[X] :=
  (Qnum * delta p ^ s) /ₘ Qden

private theorem qden_degree : Qden.natDegree = 2 := by
  have hsmall : (1 + (X : ℤ[X])).natDegree ≤ 1 := by
    simpa using natDegree_add_le (1 : ℤ[X]) X
  have hlt : (1 + (X : ℤ[X])).natDegree < ((X : ℤ[X]) ^ 2).natDegree := by
    simpa using hsmall.trans_lt (by decide : 1 < 2)
  rw [Qden, add_comm (1 + X) (X ^ 2), natDegree_add_eq_left_of_natDegree_lt hlt]
  simp

private theorem qden_monic : Qden.Monic := by
  change Qden.coeff Qden.natDegree = 1
  rw [qden_degree]
  norm_num [Qden, coeff_add, coeff_one, coeff_X, coeff_X_pow]

private theorem qnum_degree_le : Qnum.natDegree ≤ 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have h0 : i ≠ 0 := by omega
  have h2 : i ≠ 2 := by omega
  simp [Qnum, coeff_sub, coeff_one, coeff_X_pow, h0, h2]

theorem delta_coeff_zero {p : ℕ} (hp : 0 < p) : (delta p).coeff 0 = 0 := by
  have h : p ≠ 0 := by omega
  simp [delta, coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow, Ne.symm h]

private theorem delta_coeff_top {p : ℕ} (hp : 0 < p) : (delta p).coeff p = 0 := by
  have h : p ≠ 0 := by omega
  simp [delta, coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow, h]

theorem delta_degree_le {p : ℕ} (hp : 0 < p) : (delta p).natDegree ≤ p - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases h : i = p
  · subst i
    exact delta_coeff_top hp
  have hlt : p < i := by omega
  have h0 : i ≠ 0 := by omega
  simp [delta, coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow,
    Nat.choose_eq_zero_of_lt hlt, h0, h]

theorem delta_scalar_dvd {p : ℕ} (hp : p.Prime) : C (p : ℤ) ∣ delta p := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  by_cases hi0 : i = 0
  · subst i
    rw [delta_coeff_zero hp.pos]
    exact dvd_zero _
  by_cases hip : i < p
  · have hij : i ≠ p := ne_of_lt hip
    have hcoeff : (delta p).coeff i = (p.choose i : ℤ) := by
      simp [delta, coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow,
        hi0, hij]
    rw [hcoeff]
    exact_mod_cast hp.dvd_choose_self hi0 hip
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (delta_degree_le hp.pos) (by omega))]
    exact dvd_zero _

theorem delta_den_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Qden ∣ delta p := by
  let I : Ideal ℤ[X] := Ideal.span {Qden}
  let π : ℤ[X] →+* ℤ[X] ⧸ I := Ideal.Quotient.mk I
  let x : ℤ[X] ⧸ I := π X
  have hden : π Qden = 0 := Ideal.Quotient.mk_singleton_self Qden
  have hcycl : 1 + x + x ^ 2 = 0 := by
    simpa only [Qden, map_add, map_one, map_pow, x] using hden
  have hx3 : x ^ 3 = 1 := by
    calc
      x ^ 3 = (x - 1) * (1 + x + x ^ 2) + 1 := by ring
      _ = 1 := by rw [hcycl, mul_zero, zero_add]
  have hx4 : (x ^ 2) ^ 2 = x := by
    calc
      (x ^ 2) ^ 2 = x ^ 3 * x := by ring
      _ = x := by rw [hx3, one_mul]
  have h3 : p % 3 ≠ 0 := by
    intro h
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd
    omega
  have hphase : x ^ p = x ^ (p % 3) := by
    calc
      x ^ p = x ^ (p % 3 + 3 * (p / 3)) :=
        congrArg (fun a : ℕ => x ^ a) (Nat.mod_add_div p 3).symm
      _ = x ^ (p % 3) := by rw [pow_add, pow_mul, hx3, one_pow, mul_one]
  have hcycleP : 1 + x ^ p + (x ^ p) ^ 2 = 0 := by
    have h : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h with h | h
    · rw [hphase, h, pow_one]
      exact hcycl
    · rw [hphase, h, hx4]
      calc
        1 + x ^ 2 + x = 1 + x + x ^ 2 := by ring
        _ = 0 := hcycl
  have hneg : 1 + x = -(x ^ 2) := (eq_neg_iff_add_eq_zero).2 hcycl
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  have hpow : (1 + x) ^ p = -(x ^ p) ^ 2 := by
    calc
      (1 + x) ^ p = -(x ^ 2) ^ p := by
        rw [hneg]
        exact hodd.neg_pow (x ^ 2)
      _ = -(x ^ (2 * p)) := by rw [pow_mul]
      _ = -(x ^ p) ^ 2 := by rw [Nat.mul_comm 2 p, pow_mul]
  apply (Ideal.Quotient.eq_zero_iff_dvd Qden (delta p)).mp
  change π (delta p) = 0
  simp only [delta, map_sub, map_pow, map_add, map_one]
  change (1 + x) ^ p - 1 - x ^ p = 0
  calc
    (1 + x) ^ p - 1 - x ^ p = -(1 + x ^ p + (x ^ p) ^ 2) := by rw [hpow]; ring
    _ = 0 := by rw [hcycleP, neg_zero]

theorem den_mul_defect {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s) :
    Qden * defect p s = Qnum * delta p ^ s := by
  have hd : Qden ∣ Qnum * delta p ^ s := by
    apply dvd_mul_of_dvd_right _ Qnum
    calc
      Qden ∣ delta p := delta_den_dvd hp hp5
      _ ∣ delta p ^ s := dvd_pow_self _ (by omega : s ≠ 0)
  have hmod := (modByMonic_eq_zero_iff_dvd qden_monic).2 hd
  simpa only [defect, hmod, zero_add] using modByMonic_add_div (Qnum * delta p ^ s) Qden

theorem defect_coeff_dvd {p s : ℕ} (hp : p.Prime) (_hp5 : 5 ≤ p) (_hs : 0 < s)
    (i : ℕ) : (p : ℤ) ^ s ∣ (defect p s).coeff i := by
  have hC : C ((p : ℤ) ^ s) ∣ delta p ^ s := by
    simpa only [map_pow] using pow_dvd_pow_of_dvd (delta_scalar_dvd hp) s
  obtain ⟨g, hg⟩ := dvd_mul_of_dvd_right hC Qnum
  let f : ℤ →+* ZMod (p ^ s) := Int.castRingHom _
  have hz : f ((p : ℤ) ^ s) = 0 := by
    change (((p : ℤ) ^ s : ℤ) : ZMod (p ^ s)) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    simpa only [Nat.cast_pow] using (dvd_rfl : (p : ℤ) ^ s ∣ (p : ℤ) ^ s)
  have hm : (defect p s).map f = 0 := by
    rw [defect, map_divByMonic f qden_monic, hg, Polynomial.map_mul, map_C, hz]
    simp
  have hc := congrArg (fun P : (ZMod (p ^ s))[X] => P.coeff i) hm
  rw [coeff_map, coeff_zero] at hc
  change (((defect p s).coeff i : ℤ) : ZMod (p ^ s)) = 0 at hc
  simpa only [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc

private theorem defect_degree_le {p s : ℕ} (hp : p.Prime) :
    (defect p s).natDegree ≤ (p - 1) * s := by
  rw [defect, natDegree_divByMonic _ qden_monic, qden_degree]
  have hbound := natDegree_mul_le_of_le qnum_degree_le
    (natDegree_pow_le_of_le s (delta_degree_le hp.pos))
  rw [Nat.mul_comm s (p - 1)] at hbound
  omega

theorem defect_coeff_hi {p s : ℕ} (hp : p.Prime) (_hp5 : 5 ≤ p) (_hs : 0 < s)
    (i : ℕ) (hi : (p - 1) * s < i) : (defect p s).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (defect_degree_le hp) hi)

private theorem qden_reflect : reflect 2 Qden = Qden := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i ≤ 2
  · rw [revAt_le hi]
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;>
      norm_num [Qden, coeff_add, coeff_one, coeff_X, coeff_X_pow]
  · rw [revAt_eq_self_of_lt (by omega : 2 < i)]

private theorem qnum_reflect : reflect 2 Qnum = -Qnum := by
  ext i
  rw [coeff_reflect, coeff_neg]
  by_cases hi : i ≤ 2
  · rw [revAt_le hi]
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;>
      norm_num [Qnum, coeff_sub, coeff_one, coeff_X_pow]
  · rw [revAt_eq_self_of_lt (by omega : 2 < i)]
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt qnum_degree_le (by omega))]
    exact neg_zero.symm

private theorem delta_reflect (p : ℕ) : reflect p (delta p) = delta p := by
  ext i
  rw [coeff_reflect]
  by_cases hi : i ≤ p
  · rw [revAt_le hi]
    have h0 : p - i = 0 ↔ i = p := by omega
    have hp : p - i = p ↔ i = 0 := by omega
    simp only [delta, coeff_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow,
      Nat.choose_symm hi, h0, hp]
    ring
  · rw [revAt_eq_self_of_lt (by omega : p < i)]

private theorem delta_pow_degree {p : ℕ} (hp : 0 < p) (s : ℕ) :
    (delta p ^ s).natDegree ≤ p * s := by
  have h := natDegree_pow_le_of_le s ((delta_degree_le hp).trans (Nat.sub_le p 1))
  simpa only [Nat.mul_comm s p] using h

private theorem delta_pow_reflect {p : ℕ} (hp : 0 < p) (s : ℕ) :
    reflect (p * s) (delta p ^ s) = delta p ^ s := by
  induction s with
  | zero => simp [Polynomial.reflect_one]
  | succ s ih =>
    rw [Nat.mul_succ, pow_succ, reflect_mul _ _ (delta_pow_degree hp s)
      ((delta_degree_le hp).trans (Nat.sub_le p 1)), ih, delta_reflect]

private theorem defect_reflect {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s) :
    reflect (p * s) (defect p s) = -defect p s := by
  have hdeg := (defect_degree_le (s := s) hp).trans (Nat.mul_le_mul_right s (Nat.sub_le p 1))
  apply mul_left_cancel₀ qden_monic.ne_zero
  calc
    Qden * reflect (p * s) (defect p s) =
        reflect (2 + p * s) (Qden * defect p s) := by
          rw [reflect_mul _ _ qden_degree.le hdeg, qden_reflect]
    _ = reflect (2 + p * s) (Qnum * delta p ^ s) := by rw [den_mul_defect hp hp5 hs]
    _ = (-Qnum) * delta p ^ s := by
      rw [reflect_mul _ _ qnum_degree_le (delta_pow_degree hp.pos s),
        qnum_reflect, delta_pow_reflect hp.pos]
    _ = Qden * (-defect p s) := by
      rw [neg_mul, ← den_mul_defect hp hp5 hs, mul_neg]

theorem defect_coeff_anti {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s)
    (i : ℕ) (hi : i ≤ p * s) : (defect p s).coeff (p * s - i) = -(defect p s).coeff i := by
  have h := congrArg (fun P : ℤ[X] => P.coeff i) (defect_reflect hp hp5 hs)
  simpa only [coeff_reflect, revAt_le hi, coeff_neg] using h

private theorem degree_split {p : ℕ} (hp : 0 < p) (s : ℕ) :
    p * s = (p - 1) * s + s := by
  calc
    p * s = ((p - 1) + 1) * s :=
      congrArg (fun q : ℕ => q * s) (Nat.sub_add_cancel hp).symm
    _ = (p - 1) * s + s := by rw [Nat.add_mul, one_mul]

theorem defect_coeff_lo {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s)
    (i : ℕ) (hi : i < s) : (defect p s).coeff i = 0 := by
  have h := degree_split hp.pos s
  have hanti := defect_coeff_anti hp hp5 hs i (by omega)
  rw [defect_coeff_hi hp hp5 hs _ (by omega)] at hanti
  omega

end OMA.A333093

end

section

namespace OMA.A333093

open scoped BigOperators

/-- Contribution of the term of binomial degree `j + h` to the coefficient
indexed by `M - j`. Negative coefficient indices are treated as zero. -/
def pairedChoice (M j h : ℕ) : ℤ :=
  if j ≤ M ∧ h ≤ 2 * M then
    ((3 * M).choose (j + h) : ℤ) * ((3 * M - (j + h)).choose (M - j) : ℤ)
  else 0

theorem pairedChoice_eq {M j h : ℕ} (hj : j ≤ M) :
    pairedChoice M j h =
      ((3 * M).choose (j + h) : ℤ) * ((3 * M - (j + h)).choose (M - j) : ℤ) := by
  by_cases hh : h ≤ 2 * M
  · simp [pairedChoice, hj, hh]
  · by_cases hs : j + h ≤ 3 * M
    · have hsmall : 3 * M - (j + h) < M - j := by omega
      simp [pairedChoice, hj, hh, Nat.choose_eq_zero_of_lt hsmall]
    · have hlarge : 3 * M < j + h := by omega
      simp [pairedChoice, hj, hh, Nat.choose_eq_zero_of_lt hlarge]

private theorem factorial_choose_products_nat {M j h : ℕ}
    (hj : j ≤ M) (hh : h ≤ 2 * M) :
    (j + h).factorial * ((3 * M).choose (j + h) * (3 * M - (j + h)).choose (M - j)) =
      (3 * M).choose M * M.descFactorial j * (2 * M).descFactorial h := by
  have houter := Nat.choose_mul_factorial_mul_factorial
    (n := 3 * M) (k := j + h) (by omega)
  have hinner := Nat.choose_mul_factorial_mul_factorial
    (n := 3 * M - (j + h)) (k := M - j) (by omega)
  rw [show 3 * M - (j + h) - (M - j) = 2 * M - h by omega] at hinner
  have hsplit := Nat.choose_mul_factorial_mul_factorial (n := 3 * M) (k := M) (by omega)
  rw [show 3 * M - M = 2 * M by omega] at hsplit
  have hjfac := Nat.factorial_mul_descFactorial hj
  have hhfac := Nat.factorial_mul_descFactorial hh
  apply Nat.mul_right_cancel
    (Nat.mul_pos (Nat.factorial_pos (M - j)) (Nat.factorial_pos (2 * M - h)))
  calc
    _ = ((3 * M).choose (j + h) * (j + h).factorial) *
        ((3 * M - (j + h)).choose (M - j) * (M - j).factorial *
          (2 * M - h).factorial) := by ac_rfl
    _ = (3 * M).factorial := by rw [hinner, houter]
    _ = (3 * M).choose M * M.factorial * (2 * M).factorial := hsplit.symm
    _ = (3 * M).choose M * ((M - j).factorial * M.descFactorial j) *
        ((2 * M - h).factorial * (2 * M).descFactorial h) := by rw [hjfac, hhfac]
    _ = _ := by ac_rfl

private def fallingInt (x : ℤ) (k : ℕ) : ℤ :=
  ∏ i ∈ Finset.range k, (x - (i : ℤ))

private theorem fallingInt_nat (n k : ℕ) :
    fallingInt n k = (n.descFactorial k : ℤ) := by
  by_cases hk : k ≤ n
  · simp only [fallingInt, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) hk)]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, fallingInt]
    exact Finset.prod_eq_zero (i := n) (Finset.mem_range.mpr (by omega)) (sub_self _)

private def fallingTail (x : ℤ) (k : ℕ) : ℤ :=
  ∏ i ∈ Finset.range k, (x - ((i + 1 : ℕ) : ℤ))

private theorem fallingInt_succ (x : ℤ) (k : ℕ) :
    fallingInt x (k + 1) = fallingTail x k * x := by
  rw [fallingInt, Finset.prod_range_succ']
  simp [fallingTail]

private theorem fallingTail_mod {m x : ℤ} (k : ℕ) (hx : m ∣ x) :
    fallingTail x k ≡ fallingTail 0 k [ZMOD m] := by
  unfold fallingTail
  refine Int.ModEq.prod fun i _ => ?_
  exact hx.modEq_zero_int.sub (Int.ModEq.refl ((i + 1 : ℕ) : ℤ))

/-- Removing the two leading linear factors leaves products equal modulo `M`. -/
private theorem falling_pair_dvd {M j h : ℕ} (hj : 0 < j) (hh : 0 < h) :
    (M : ℤ) ^ 3 ∣ fallingInt M j * fallingInt (2 * (M : ℤ)) h -
      fallingInt M h * fallingInt (2 * (M : ℤ)) j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hdouble : (M : ℤ) ∣ 2 * (M : ℤ) := dvd_mul_left _ _
  have hj' := (fallingTail_mod j (dvd_refl (M : ℤ))).trans (fallingTail_mod j hdouble).symm
  have hh' := (fallingTail_mod h hdouble).trans (fallingTail_mod h (dvd_refl (M : ℤ))).symm
  have htail := hj'.mul hh'
  obtain ⟨c, hc⟩ := htail.symm.dvd
  refine ⟨2 * c, ?_⟩
  simp only [fallingInt_succ]
  linear_combination 2 * (M : ℤ) ^ 2 * hc

private theorem factorial_pairedChoice (M j h : ℕ) :
    ((j + h).factorial : ℤ) * pairedChoice M j h =
      ((3 * M).choose M : ℤ) * fallingInt M j * fallingInt (2 * (M : ℤ)) h := by
  have hTwo : 2 * (M : ℤ) = ((2 * M : ℕ) : ℤ) := by simp
  rw [hTwo, fallingInt_nat, fallingInt_nat]
  by_cases hj : j ≤ M
  · by_cases hh : h ≤ 2 * M
    · simp only [pairedChoice, if_pos (And.intro hj hh)]
      exact_mod_cast factorial_choose_products_nat hj hh
    · have hzero : (2 * M).descFactorial h = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [pairedChoice, hj, hh, hzero]
  · have hzero : M.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [pairedChoice, hj, hzero]

private theorem factorial_val_le {p s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 3 ≤ s) :
    padicValNat p s.factorial ≤ s - 3 := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hsmall : s < 5
  · have hnot : ¬ p ∣ s.factorial := fun hd => by
      have hle := hp.dvd_factorial.mp hd
      omega
    simp [padicValNat.eq_zero_of_not_dvd hnot]
  · have hv := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := s) (by omega)
    have hv' : 4 * padicValNat p s.factorial < s :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 4 ≤ p - 1)) hv
    omega

/-- Antisymmetric binomial coefficient pairs gain three powers of the
divisibility in `M`, with the factorial loss absorbed by the outer power. -/
theorem pairedChoice_dvd {p e M j h : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hM : p ^ e ∣ M) (hj : 0 < j) (hh : 0 < h) (hsize : 3 ≤ j + h) :
    (p : ℤ) ^ (3 * (e + 1)) ∣
      (p : ℤ) ^ (j + h) * (pairedChoice M j h - pairedChoice M h j) := by
  letI : Fact p.Prime := ⟨hp⟩
  let s := j + h
  let a := pairedChoice M j h - pairedChoice M h j
  change (p : ℤ) ^ (3 * (e + 1)) ∣ (p : ℤ) ^ s * a
  by_cases ha : a = 0
  · simp [ha]
  have hcancel : (M : ℤ) ^ 3 ∣ (s.factorial : ℤ) * a := by
    change (M : ℤ) ^ 3 ∣ ((j + h).factorial : ℤ) *
      (pairedChoice M j h - pairedChoice M h j)
    rw [mul_sub, factorial_pairedChoice, add_comm j h, factorial_pairedChoice]
    rw [show ((3 * M).choose M : ℤ) * fallingInt M j * fallingInt (2 * (M : ℤ)) h -
        ((3 * M).choose M : ℤ) * fallingInt M h * fallingInt (2 * (M : ℤ)) j =
        ((3 * M).choose M : ℤ) *
          (fallingInt M j * fallingInt (2 * (M : ℤ)) h -
            fallingInt M h * fallingInt (2 * (M : ℤ)) j) by ring]
    exact dvd_mul_of_dvd_right (falling_pair_dvd hj hh) _
  have hM' : (p : ℤ) ^ e ∣ (M : ℤ) := by exact_mod_cast hM
  have hpow : (p : ℤ) ^ (3 * e) ∣ (M : ℤ) ^ 3 := by
    rw [Nat.mul_comm 3 e, pow_mul]
    exact pow_dvd_pow_of_dvd hM' 3
  have hnat : p ^ (3 * e) ∣ s.factorial * a.natAbs := by
    simpa only [Nat.cast_pow, Int.natAbs_mul, Int.natAbs_natCast] using
      Int.natCast_dvd.mp
        (show ((p ^ (3 * e) : ℕ) : ℤ) ∣ (s.factorial : ℤ) * a by
          rw [Nat.cast_pow]
          exact hpow.trans hcancel)
  have haNat : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hval := (padicValNat_dvd_iff_le
    (p := p) (mul_ne_zero s.factorial_ne_zero haNat)).mp hnat
  rw [padicValNat.mul s.factorial_ne_zero haNat] at hval
  have hbound := factorial_val_le hp hp5 (s := s) hsize
  have hfinal : p ^ (3 * (e + 1)) ∣ p ^ s * a.natAbs := by
    apply (padicValNat_dvd_iff_le (p := p) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) haNat)).mpr
    rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) haNat, padicValNat.prime_pow]
    have hs : 3 ≤ s := hsize
    omega
  rw [← Nat.cast_pow, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact hfinal

end OMA.A333093

end

section

open Finset
open scoped BigOperators Polynomial

namespace OMA.A333093

private theorem coeff_one_add_X_pow (d i : ℕ) :
    PowerSeries.coeff i (((1 : PowerSeries ℤ) + PowerSeries.X) ^ d) = (d.choose i : ℤ) := by
  simpa only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
    using (show PowerSeries.coeff i
        (((1 + Polynomial.X) ^ d : ℤ[X]) : PowerSeries ℤ) = (d.choose i : ℤ) by
      rw [Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow])

/-- Only indices divisible by the expansion factor enter the coefficient. -/
theorem coeff_binomial_expand_mul (F : PowerSeries ℤ) (p M d : ℕ) (hp0 : p ≠ 0) :
    PowerSeries.coeff (p * M) (((1 : PowerSeries ℤ) + PowerSeries.X ^ p) ^ d * F) =
      ∑ i ∈ range (M + 1), (d.choose i : ℤ) * PowerSeries.coeff (p * (M - i)) F := by
  let B : PowerSeries ℤ := ((1 : PowerSeries ℤ) + PowerSeries.X) ^ d
  have hB : PowerSeries.expand p hp0 B =
      ((1 : PowerSeries ℤ) + PowerSeries.X ^ p) ^ d := by
    simp [B]
  rw [← hB, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let S := (range (p * M + 1)).filter (fun i => p ∣ i)
  calc
    _ = ∑ i ∈ S, (PowerSeries.expand p hp0 B).coeff i * F.coeff (p * M - i) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro i hi hnot
      have hno : ¬ p ∣ i := fun h => hnot (mem_filter.mpr ⟨hi, h⟩)
      rw [PowerSeries.coeff_expand_of_not_dvd p hp0 B hno, zero_mul]
    _ = _ := by
      symm
      refine sum_nbij' (fun i => p * i) (fun i => i / p) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        apply mem_filter.mpr
        refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left p ?_)), dvd_mul_right p i⟩
        exact Nat.le_of_lt_succ (mem_range.mp hi)
      · intro i hi
        obtain ⟨hi, hd⟩ := mem_filter.mp hi
        obtain ⟨j, rfl⟩ := hd
        have hle : p * j ≤ p * M := Nat.le_of_lt_succ (mem_range.mp hi)
        have hle' : j ≤ M := Nat.le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero hp0)
        rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp0)]
        exact mem_range.mpr (Nat.lt_succ_of_le hle')
      · intro i _
        exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp0)
      · intro i hi
        obtain ⟨j, rfl⟩ := (mem_filter.mp hi).2
        rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp0)]
      · intro i _
        rw [PowerSeries.coeff_expand_mul, ← Nat.mul_sub_left_distrib]
        simp only [B, coeff_one_add_X_pow]

noncomputable def termSum (p M s : ℕ) : ℤ :=
  ∑ j ∈ Ioo 0 s,
    (defect p s).coeff (p * j) * pairedChoice M j (s - j)

private theorem twice_termSum {p M s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s) :
    2 * termSum p M s =
      ∑ j ∈ Ioo 0 s,
        (defect p s).coeff (p * j) * (pairedChoice M j (s - j) - pairedChoice M (s - j) j) := by
  have hreflect :
      (∑ j ∈ Ioo 0 s, (defect p s).coeff (p * j) * pairedChoice M (s - j) j) =
        -termSum p M s := by
    rw [termSum, ← sum_neg_distrib]
    refine sum_nbij' (fun j => s - j) (fun j => s - j) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro j hj
      have hj0 := (mem_Ioo.mp hj).1
      have hjs := (mem_Ioo.mp hj).2
    · exact mem_Ioo.mpr ⟨by omega, by omega⟩
    · exact mem_Ioo.mpr ⟨by omega, by omega⟩
    · omega
    · omega
    · have hidx : p * s - p * j = p * (s - j) := by rw [Nat.mul_sub_left_distrib]
      have hanti := defect_coeff_anti hp hp5 hs (p * j)
        (Nat.mul_le_mul_left p hjs.le)
      rw [hidx] at hanti
      rw [hanti, show s - (s - j) = j by omega]
      ring
  simp_rw [mul_sub]
  rw [sum_sub_distrib, hreflect]
  change 2 * termSum p M s = termSum p M s - -termSum p M s
  ring

private theorem cancel_two {p t : ℕ} {x : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : (p : ℤ) ^ t ∣ 2 * x) : (p : ℤ) ^ t ∣ x := by
  have hc : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have habs := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] at habs
  change p ^ t ∣ 2 * x.natAbs at habs
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact (hc.pow_left t).dvd_of_dvd_mul_left habs

private theorem termSum_dvd {p e M s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hM : p ^ e ∣ M) (hs : 0 < s) :
    (p : ℤ) ^ (3 * (e + 1)) ∣ termSum p M s := by
  apply cancel_two hp hp5
  rw [twice_termSum hp hp5 hs]
  apply dvd_sum
  intro j hj
  have hj0 := (mem_Ioo.mp hj).1
  have hjs := (mem_Ioo.mp hj).2
  by_cases hsize : 3 ≤ s
  · obtain ⟨v, hv⟩ := defect_coeff_dvd hp hp5 hs (p * j)
    have hdiv := pairedChoice_dvd hp hp5 hM hj0 (show 0 < s - j by omega)
      (show 3 ≤ j + (s - j) by omega)
    rw [show j + (s - j) = s by omega] at hdiv
    rw [hv, mul_right_comm]
    exact dvd_mul_of_dvd_left hdiv v
  · rw [show s - j = j by omega, sub_self, mul_zero]
    exact dvd_zero _

private theorem coeff_sTerm {p M s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s) :
    ((3 * M).choose s : ℤ) *
      PowerSeries.coeff (p * M)
        (((1 : PowerSeries ℤ) + PowerSeries.X ^ p) ^ (3 * M - s) *
          (defect p s : PowerSeries ℤ)) = termSum p M s := by
  rw [coeff_binomial_expand_mul _ p M _ hp.ne_zero]
  rw [← sum_range_reflect
    (fun i => ((3 * M - s).choose i : ℤ) *
      PowerSeries.coeff (p * (M - i)) (defect p s : PowerSeries ℤ)) (M + 1)]
  simp only [Nat.add_sub_cancel, Polynomial.coeff_coe, mul_sum]
  have hcast : ∀ j ∈ range (M + 1),
      ((3 * M).choose s : ℤ) * (((3 * M - s).choose (M - j) : ℤ) *
        (defect p s).coeff (p * (M - (M - j)))) =
      (defect p s).coeff (p * j) * pairedChoice M j (s - j) := by
    intro j hj
    have hjM : j ≤ M := Nat.le_of_lt_succ (mem_range.mp hj)
    by_cases hjs : j ≤ s
    · rw [show M - (M - j) = j by omega, pairedChoice_eq (M := M) (j := j) (h := s - j) hjM,
        show j + (s - j) = s by omega]
      ring
    · have hz : (defect p s).coeff (p * j) = 0 :=
        defect_coeff_hi hp hp5 hs _ (by
          have hlt : p * s < p * j :=
            Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
          exact lt_of_le_of_lt (Nat.mul_le_mul_right s (Nat.sub_le p 1)) hlt)
      rw [show M - (M - j) = j by omega, hz, mul_zero, mul_zero, zero_mul]
  rw [sum_congr rfl hcast, termSum]
  let f : ℕ → ℤ := fun j => (defect p s).coeff (p * j) * pairedChoice M j (s - j)
  change ∑ j ∈ range (M + 1), f j = ∑ j ∈ Ioo 0 s, f j
  calc
    _ = ∑ j ∈ range (M + 1) ∩ Ioo 0 s, f j := by
      symm
      refine sum_subset inter_subset_left ?_
      intro j hj hn
      have hnon : ¬ j ∈ Ioo 0 s := fun h => hn (mem_inter.mpr ⟨hj, h⟩)
      by_cases hj0 : j = 0
      · have hz := defect_coeff_lo hp hp5 hs 0 hs
        simp [f, hj0, hz]
      · have hjs : s ≤ j := by
          by_contra! hlt
          exact hnon (mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hj0, hlt⟩)
        have hidx : (p - 1) * s < p * j := by
          calc
            (p - 1) * s < p * s := Nat.mul_lt_mul_of_pos_right (by omega) hs
            _ ≤ p * j := Nat.mul_le_mul_left p hjs
        simp only [f, defect_coeff_hi hp hp5 hs _ hidx, zero_mul]
    _ = _ := by
      refine sum_subset inter_subset_right ?_
      intro j hj hn
      have hnot : ¬ j ≤ M := fun h => hn (mem_inter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le h), hj⟩)
      simp [f, pairedChoice, hnot]

/-- The integral binomial expansion and reflection prove every adjacent tower congruence. -/
theorem core_congruence (Q : PowerSeries ℤ) {p e M : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hM : p ^ e ∣ M)
    (hQ : Q * (Qden : PowerSeries ℤ) = (Qnum : PowerSeries ℤ))
    (hCartier : ∀ j, Q.coeff (p * j) = Q.coeff j) :
    (p : ℤ) ^ (3 * (e + 1)) ∣
      PowerSeries.coeff (p * M) (((1 : PowerSeries ℤ) + PowerSeries.X) ^ (3 * (p * M)) * Q) -
      PowerSeries.coeff M (((1 : PowerSeries ℤ) + PowerSeries.X) ^ (3 * M) * Q) := by
  let Y : PowerSeries ℤ := 1 + PowerSeries.X ^ p
  have hpow : ((1 : PowerSeries ℤ) + PowerSeries.X) ^ (3 * (p * M)) =
      ((delta p : PowerSeries ℤ) + Y) ^ (3 * M) := by
    rw [show 3 * (p * M) = p * (3 * M) by ring, pow_mul]
    congr 1
    simp only [delta, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_add, Polynomial.coe_X, Y]
    ring
  have hQden : (Qden : PowerSeries ℤ) ≠ 0 := by
    intro he
    have hz := congrArg (PowerSeries.coeff 0) he
    norm_num [Qden, Polynomial.coeff_add] at hz
  have hpoly (s : ℕ) (hs : 0 < s) :
      (delta p : PowerSeries ℤ) ^ s * Q = (defect p s : PowerSeries ℤ) := by
    apply mul_right_cancel₀ hQden
    have h := congrArg (fun P : ℤ[X] => (P : PowerSeries ℤ)) (den_mul_defect hp hp5 hs)
    simp only [Polynomial.coe_mul, Polynomial.coe_pow] at h
    rw [mul_assoc, hQ]
    calc
      _ = (Qnum : PowerSeries ℤ) * (delta p : PowerSeries ℤ) ^ s := mul_comm _ _
      _ = (Qden : PowerSeries ℤ) * (defect p s : PowerSeries ℤ) := h.symm
      _ = _ := mul_comm _ _
  let term : ℕ → ℤ := fun s =>
    ((3 * M).choose s : ℤ) * PowerSeries.coeff (p * M)
      (Y ^ (3 * M - s) * ((delta p : PowerSeries ℤ) ^ s * Q))
  have hsum :
      PowerSeries.coeff (p * M) (((1 : PowerSeries ℤ) + PowerSeries.X) ^ (3 * (p * M)) * Q) =
        ∑ s ∈ range (3 * M + 1), term s := by
    rw [hpow, add_pow, sum_mul, map_sum]
    refine sum_congr rfl ?_
    intro s _
    rw [show (delta p : PowerSeries ℤ) ^ s * Y ^ (3 * M - s) *
        ((3 * M).choose s : PowerSeries ℤ) * Q =
        PowerSeries.C ((3 * M).choose s : ℤ) *
          (Y ^ (3 * M - s) * ((delta p : PowerSeries ℤ) ^ s * Q)) by
      rw [map_natCast]
      ring]
    exact PowerSeries.coeff_C_mul _ _ _
  have hzero : term 0 =
      PowerSeries.coeff M (((1 : PowerSeries ℤ) + PowerSeries.X) ^ (3 * M) * Q) := by
    simp only [term, Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_zero, one_mul, Y]
    rw [coeff_binomial_expand_mul Q p M (3 * M) hp.ne_zero, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [hCartier, coeff_one_add_X_pow]
  rw [hsum, ← hzero]
  let R := range (3 * M + 1)
  have h0mem : 0 ∈ R := by simp [R]
  rw [← sum_erase_add _ _ h0mem, add_sub_cancel_right]
  apply dvd_sum
  intro s hs
  have hs0 : 0 < s := Nat.pos_of_ne_zero (ne_of_mem_erase hs)
  rw [show term s = termSum p M s by
    change ((3 * M).choose s : ℤ) * PowerSeries.coeff (p * M)
        (Y ^ (3 * M - s) * ((delta p : PowerSeries ℤ) ^ s * Q)) = _
    rw [hpoly s hs0]
    exact coeff_sTerm hp hp5 hs0]
  exact termSum_dvd hp hp5 hM hs0

end OMA.A333093

end

section

open scoped Polynomial

namespace OMA.A333093

/-- The integer coefficients of (1-X²)/(1+X+X²). -/
noncomputable def qSeries : PowerSeries ℤ :=
  PowerSeries.mk fun j => if j = 0 then 1 else if 3 ∣ j then 2 else -1

theorem qSeries_coeff (j : ℕ) :
    qSeries.coeff j = if j = 0 then 1 else if 3 ∣ j then 2 else -1 :=
  PowerSeries.coeff_mk _ _

theorem qSeries_mul_den : qSeries * (Qden : PowerSeries ℤ) = (Qnum : PowerSeries ℤ) := by
  have hmul : qSeries * (Qden : PowerSeries ℤ) =
      qSeries + qSeries * PowerSeries.X ^ 1 + qSeries * PowerSeries.X ^ 2 := by
    simp only [Qden, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, pow_one, mul_add, mul_one]
  rw [hmul]
  ext n
  simp only [Qnum, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
    Polynomial.coe_X, map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_mul_X_pow', qSeries_coeff, Nat.dvd_iff_mod_eq_zero]
  by_cases hn : n < 3
  · interval_cases n <;> decide
  have hn0 : n ≠ 0 := by omega
  have hn2 : n ≠ 2 := by omega
  have hn1 : 1 ≤ n := by omega
  have hn2' : 2 ≤ n := by omega
  have hn1z : n - 1 ≠ 0 := by omega
  have hn2z : n - 2 ≠ 0 := by omega
  simp only [if_neg hn0, if_neg hn2, if_pos hn1, if_pos hn2', if_neg hn1z, if_neg hn2z]
  have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrem with h | h | h
  · have h1 : (n - 1) % 3 = 2 := by omega
    have h2 : (n - 2) % 3 = 1 := by omega
    norm_num [h, h1, h2]
  · have h1 : (n - 1) % 3 = 0 := by omega
    have h2 : (n - 2) % 3 = 2 := by omega
    norm_num [h, h1, h2]
  · have h1 : (n - 1) % 3 = 1 := by omega
    have h2 : (n - 2) % 3 = 0 := by omega
    norm_num [h, h1, h2]

theorem qSeries_cartier {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (j : ℕ) :
    qSeries.coeff (p * j) = qSeries.coeff j := by
  have hnot : ¬ 3 ∣ p := by
    intro hd
    obtain h | h := (Nat.dvd_prime hp).mp hd <;> omega
  have hdiv : 3 ∣ p * j ↔ 3 ∣ j := by
    rw [(by decide : Nat.Prime 3).dvd_mul, or_iff_right hnot]
  simp only [qSeries_coeff, Nat.mul_eq_zero, hp.ne_zero, false_or, hdiv]

end OMA.A333093

end

section

namespace OMA.A333093

/-- Transfer the finite coefficient congruence to any sequence with this coefficient formula. -/
theorem tower_congruence (a : ℕ → ℤ)
    (ha : ∀ N, a N = PowerSeries.coeff N
      (((1 : PowerSeries ℤ) + PowerSeries.X) ^ (3 * N) * qSeries))
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n k : ℕ) (hk : 1 ≤ k) :
    (p : ℤ) ^ (3 * k) ∣ a (n * p ^ k) - a (n * p ^ (k - 1)) := by
  let e := k - 1
  let M := n * p ^ e
  have he : e + 1 = k := by
    dsimp [e]
    omega
  have hM : p ^ e ∣ M := ⟨n, by simp only [M, mul_comm]⟩
  have hpM : n * p ^ k = p * M := by
    rw [← he, pow_succ]
    dsimp [M]
    ring
  have h := core_congruence qSeries hp hp5 hM qSeries_mul_den (qSeries_cartier hp hp5)
  simpa only [he, ← hpM, ← ha] using h

end OMA.A333093

end

section

namespace OMA.A333093Catalan

open PowerSeries
open scoped PowerSeries

/-- The Catalan generating series with rational coefficients. -/
noncomputable def Cq : ℚ⟦X⟧ := mk fun n => (catalan n : ℚ)

/-- The substitution X/(1+X)^2, using inverse of a unit power series. -/
noncomputable def W : ℚ⟦X⟧ := X * (((1 + X)^2 : ℚ⟦X⟧)⁻¹)

theorem Cq_map_int :
    map (Int.castRingHom ℚ) (mk fun n => (catalan n : ℤ)) = Cq := by
  ext n
  simp [Cq, coeff_map]

theorem W_constantCoeff : constantCoeff W = 0 := by
  simp [W]

theorem W_mul_sq : W * (1 + X)^2 = X := by
  rw [W, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]

private theorem Cq_eq_map : Cq = map (Nat.castRingHom ℚ) catalanSeries := by
  ext n
  simp [Cq, coeff_map]

theorem Cq_fixed : Cq = 1 + X * Cq^2 := by
  have h := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X, ← Cq_eq_map] at h
  calc
    Cq = Cq^2 * X + 1 := h.symm
    _ = 1 + X * Cq^2 := by ring

/-- The equation F = 1 + w F^2 determines F when w has zero constant term. -/
theorem fixed_unique {w f g : ℚ⟦X⟧} (hw : constantCoeff w = 0)
    (hf : f = 1 + w * f^2) (hg : g = 1 + w * g^2) : f = g := by
  have hprod : (1 - w * (f + g)) * (f - g) = 0 := by
    calc
      (1 - w * (f + g)) * (f - g) =
        (f - (1 + w * f^2)) - (g - (1 + w * g^2)) := by ring
      _ = 0 := by simp only [← hf, ← hg, sub_self]
  have hnonzero : (1 - w * (f + g)) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simpa [hw] using hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hnonzero)

theorem catalan_subst : Cq.subst W = 1 + X := by
  have hw := HasSubst.of_constantCoeff_zero' W_constantCoeff
  let φ : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := substAlgHom hw
  have hX : φ X = W := substAlgHom_X hw
  rw [← coe_substAlgHom hw]
  change φ Cq = 1 + X
  apply fixed_unique W_constantCoeff
  · simpa only [map_add, map_mul, map_pow, map_one, hX] using congrArg φ Cq_fixed
  · rw [W_mul_sq]

end OMA.A333093Catalan

end

section

namespace OMA.A333093Transfer

open PowerSeries
open scoped BigOperators

abbrev Series := PowerSeries ℚ

noncomputable def base : Series := 1 + X

noncomputable def arg : Series := X * (base ^ 2)⁻¹

noncomputable def weight (n : ℕ) : Series := (1 - X) * base ^ (2 * n - 1)

theorem arg_hasSubst : HasSubst arg :=
  HasSubst.of_constantCoeff_zero' (by simp [arg])

private theorem base_mul_arg : base ^ 2 * arg = X := by
  have hunit : base ^ 2 * (base ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [base])
  calc
    base ^ 2 * arg = X * (base ^ 2 * (base ^ 2)⁻¹) := by
      unfold arg
      ac_rfl
    _ = X := by rw [hunit, mul_one]

private theorem coeff_base_pow (m d : ℕ) :
    coeff d (base ^ m) = (m.choose d : ℚ) := by
  have hp : base ^ m = ((((1 : Polynomial ℚ) + Polynomial.X) ^ m : Polynomial ℚ) : Series) := by
    simp [base]
  rw [hp, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private theorem weight_cancel (r : ℕ) (hr : 0 < r) :
    coeff r (weight r) = 0 := by
  have hX : coeff r (X * base ^ (2 * r - 1)) =
      coeff (r - 1) (base ^ (2 * r - 1)) := by
    have hle : 1 ≤ r := by omega
    simpa only [pow_one, if_pos hle] using
      (coeff_X_pow_mul' (base ^ (2 * r - 1)) 1 r)
  have hchoose : (2 * r - 1).choose r = (2 * r - 1).choose (r - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [weight, sub_mul, one_mul, map_sub, hX, coeff_base_pow, coeff_base_pow,
    hchoose, sub_self]

private theorem transferred_monomial (n j : ℕ) (hj : j ≤ n) :
    coeff n (weight n * arg ^ j) = if j = n then 1 else 0 := by
  by_cases hEq : j = n
  · subst j
    rw [if_pos rfl]
    have hrearrange : weight n * arg ^ n =
        X ^ n * (weight n * ((base ^ 2)⁻¹) ^ n) := by
      rw [show arg ^ n = X ^ n * ((base ^ 2)⁻¹) ^ n from mul_pow _ _ _,
        mul_left_comm (weight n) (X ^ n)]
    rw [hrearrange, coeff_X_pow_mul' _ _ _, if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply]
    simp [weight, base, constantCoeff_inv]
  · have hlt := lt_of_le_of_ne hj hEq
    rw [if_neg hEq]
    have he : 2 * n - 1 = (2 * (n - j) - 1) + 2 * j := by omega
    have hp : (base ^ 2) ^ j * arg ^ j = X ^ j := by
      rw [← mul_pow, base_mul_arg]
    have hs : weight n = weight (n - j) * (base ^ 2) ^ j := by
      unfold weight
      rw [he, pow_add, ← pow_mul]
      simp only [mul_assoc]
    rw [hs, mul_assoc, hp, coeff_mul_X_pow' _ _ _, if_pos hj]
    exact weight_cancel _ (Nat.sub_pos_of_lt hlt)

private theorem subst_trunc (B : Series) (n : ℕ) :
    ((B.trunc n : Series).subst arg) =
      ∑ j ∈ Finset.range n, C (coeff j B) * arg ^ j := by
  rw [subst_coe arg_hasSubst, Polynomial.aeval_def, eval₂_trunc_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rfl

/-- The change of variables for one coefficient under the Catalan substitution. -/
theorem coeff_transfer (B : Series) (n : ℕ) :
    coeff n (weight n * B.subst arg) = coeff n B := by
  let tail : Series := mk fun i => coeff (i + (n + 1)) B
  have hsplit : B = X ^ (n + 1) * tail + (B.trunc (n + 1) : Series) :=
    eq_X_pow_mul_shift_add_trunc (n + 1) B
  have htail : coeff n (weight n * (arg ^ (n + 1) * tail.subst arg)) = 0 := by
    have hrearrange : weight n * (arg ^ (n + 1) * tail.subst arg) =
        X ^ (n + 1) * (weight n * (((base ^ 2)⁻¹) ^ (n + 1) * tail.subst arg)) := by
      rw [show arg ^ (n + 1) = X ^ (n + 1) * ((base ^ 2)⁻¹) ^ (n + 1) from
        mul_pow _ _ _, mul_assoc (X ^ (n + 1)), mul_left_comm (weight n) (X ^ (n + 1))]
    rw [hrearrange, coeff_X_pow_mul' _ _ _, if_neg (by omega : ¬ n + 1 ≤ n)]
  have hpoly : coeff n (weight n * ((B.trunc (n + 1) : Series).subst arg)) =
      coeff n B := by
    rw [subst_trunc, Finset.mul_sum, map_sum]
    trans ∑ j ∈ Finset.range (n + 1), coeff j B * (if j = n then 1 else 0)
    · apply Finset.sum_congr rfl
      intro j hj
      rw [mul_left_comm (weight n) (C (coeff j B)), coeff_C_mul,
        transferred_monomial n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    · simp
  conv_lhs => rw [hsplit]
  rw [subst_add arg_hasSubst, subst_mul arg_hasSubst, subst_pow arg_hasSubst,
    subst_X arg_hasSubst, mul_add, map_add, htail, zero_add, hpoly]

end OMA.A333093Transfer

end

section

namespace OMA.A333093Transfer

open PowerSeries
open OMA.A333093Catalan (Cq W Cq_map_int W_mul_sq catalan_subst)
open scoped BigOperators

private def geom : Series := mk (fun _ => 1)

private theorem geom_mul : (1 - X) * geom = 1 := by
  ext j
  cases j with
  | zero => simp [geom, sub_mul, coeff_zero_eq_constantCoeff_apply]
  | succ j => simp [geom, sub_mul]

private theorem coeff_prefix (C : Series) (n : ℕ) :
    coeff n (C * geom) = ∑ j ∈ Finset.range (n + 1), coeff j C := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [geom, Nat.succ_eq_add_one]

private theorem arg_mul_base : arg * base ^ 2 = X := by
  exact W_mul_sq

private theorem geom_subst_den :
    geom.subst arg * (1 + X + X ^ 2) = base ^ 2 := by
  let φ : Series →ₐ[ℚ] Series := substAlgHom arg_hasSubst
  have hm := congrArg φ geom_mul
  have hgeom : (1 - arg) * geom.subst arg = 1 := by
    simpa only [φ, map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] using hm
  have hden : (1 - arg) * base ^ 2 = (1 + X + X ^ 2 : Series) := by
    rw [sub_mul, one_mul, arg_mul_base]
    unfold base
    ring
  calc
    geom.subst arg * (1 + X + X ^ 2) =
        geom.subst arg * ((1 - arg) * base ^ 2) := by rw [hden]
    _ = ((1 - arg) * geom.subst arg) * base ^ 2 := by
      rw [← mul_assoc, mul_comm (geom.subst arg) (1 - arg)]
    _ = base ^ 2 := by rw [hgeom, one_mul]

private theorem rational_prefix (Q : Series)
    (hQ : Q * (1 + X + X ^ 2) = 1 - X ^ 2) (n m : ℕ) :
    coeff n (Cq ^ m * geom) = coeff n (base ^ (2 * n + m) * Q) := by
  by_cases hn : n = 0
  · subst n
    have hq := congrArg (constantCoeff (R := ℚ)) hQ
    have hq0 : constantCoeff Q = 1 := by simpa using hq
    simp [base, geom, Cq, coeff_zero_eq_constantCoeff_apply, hq0]
  have hcast : Cq.subst arg = base := catalan_subst
  have hden_ne : (1 + X + X ^ 2 : Series) ≠ 0 := by
    intro h
    have hh := congrArg (constantCoeff (R := ℚ)) h
    simp at hh
  have hpow : (2 * n - 1) + m + 2 = (2 * n + m) + 1 := by omega
  have hfactor : (1 - X) * base = (1 - X ^ 2 : Series) := by
    unfold base
    ring
  have ha : weight n * (base ^ m * geom.subst arg) =
      base ^ (2 * n + m) * Q := by
    apply mul_right_cancel₀ hden_ne
    calc
      (weight n * (base ^ m * geom.subst arg)) * (1 + X + X ^ 2) =
          (((1 - X) * base ^ (2 * n - 1)) * base ^ m) *
            (geom.subst arg * (1 + X + X ^ 2)) := by
        unfold weight
        simp only [mul_assoc]
      _ = (1 - X) * base ^ ((2 * n - 1) + m + 2) := by
        rw [geom_subst_den]
        simp only [pow_add, mul_assoc]
      _ = base ^ (2 * n + m) * (1 - X ^ 2) := by
        rw [hpow, pow_succ, mul_left_comm (1 - X), hfactor]
      _ = (base ^ (2 * n + m) * Q) * (1 + X + X ^ 2) := by
        rw [mul_assoc, hQ]
  calc
    coeff n (Cq ^ m * geom) =
        coeff n (weight n * (Cq ^ m * geom).subst arg) := (coeff_transfer _ n).symm
    _ = coeff n (base ^ (2 * n + m) * Q) := by
      rw [subst_mul arg_hasSubst, subst_pow arg_hasSubst, hcast, ha]

theorem catalan_prefix_int (Q : PowerSeries ℤ)
    (hQ : Q * (1 + X + X ^ 2) = 1 - X ^ 2) (n m : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      coeff j ((mk fun i => (catalan i : ℤ)) ^ m)) =
      coeff n (((1 : PowerSeries ℤ) + X) ^ (2 * n + m) * Q) := by
  let ι := Int.castRingHom ℚ
  have hQrat : (Q.map ι) * (1 + X + X ^ 2) = 1 - X ^ 2 := by
    simpa only [map_mul, map_add, map_one, map_pow, map_X, map_sub] using
      congrArg (PowerSeries.map ι) hQ
  apply (Int.cast_injective (α := ℚ))
  calc
    ι (∑ j ∈ Finset.range (n + 1), coeff j ((mk fun i => (catalan i : ℤ)) ^ m)) =
        coeff n (Cq ^ m * geom) := by
      rw [map_sum, coeff_prefix]
      apply Finset.sum_congr rfl
      intro j _
      rw [← coeff_map, map_pow, Cq_map_int]
    _ = coeff n (base ^ (2 * n + m) * Q.map ι) := rational_prefix _ hQrat n m
    _ = coeff n (map ι (((1 : PowerSeries ℤ) + X) ^ (2 * n + m) * Q)) := by
      simp only [map_mul, map_pow, map_add, map_one, map_X, base]
    _ = ι (coeff n (((1 : PowerSeries ℤ) + X) ^ (2 * n + m) * Q)) :=
      coeff_map ι n _

end OMA.A333093Transfer

end

section

open scoped Polynomial

namespace OMA.A333093

private theorem registered_coeff (N : ℕ) :
    OMA.S_oeis_a333093.a N =
      PowerSeries.coeff N (((1 : PowerSeries ℤ) + PowerSeries.X) ^ (3 * N) * qSeries) := by
  have hQ : qSeries * (1 + PowerSeries.X + PowerSeries.X ^ 2) = 1 - PowerSeries.X ^ 2 := by
    simpa only [Qden, Qnum, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, Polynomial.coe_pow] using qSeries_mul_den
  simpa only [OMA.S_oeis_a333093.a, OMA.S_oeis_a333093.c, show 2 * N + N = 3 * N by omega]
    using OMA.A333093Transfer.catalan_prefix_int qSeries hQ N N

end OMA.A333093

theorem OMA.solution : type_of% @OMA.S_oeis_a333093.main := by
  intro p hp hp5 n k _ hk
  exact OMA.A333093.tower_congruence _ OMA.A333093.registered_coeff p hp hp5 n k hk

end
