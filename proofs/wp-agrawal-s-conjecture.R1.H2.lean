import OMAReductions.R_wp_agrawal_s_conjecture_R1

-- Step H2 of reduction wp-agrawal-s-conjecture.R1 (reductions/wp-agrawal-s-conjecture.R1.lean)
-- Credit: @julianibarz

namespace OMA.R_wp_agrawal_s_conjecture_R1_H2

open Polynomial Finset

/-- Sum of coefficients of `f` at indices congruent to `r` modulo `d`. -/
def resCoeff {R : Type*} [CommRing R] (d r : ℕ) (f : R[X]) : R :=
  f.sum (fun i c => if i % d = r % d then c else 0)

lemma resCoeff_add {R : Type*} [CommRing R] (d r : ℕ) (f g : R[X]) :
    resCoeff d r (f + g) = resCoeff d r f + resCoeff d r g := by
  unfold resCoeff
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)

lemma resCoeff_sub {R : Type*} [CommRing R] (d r : ℕ) (f g : R[X]) :
    resCoeff d r (f - g) = resCoeff d r f - resCoeff d r g := by
  have h := resCoeff_add d r (f - g) g
  rw [sub_add_cancel] at h
  linear_combination -h

lemma resCoeff_zero {R : Type*} [CommRing R] (d r : ℕ) :
    resCoeff d r (0 : R[X]) = 0 := by
  unfold resCoeff; simp

lemma resCoeff_C_mul_X_pow {R : Type*} [CommRing R] (d r k : ℕ) (c : R) :
    resCoeff d r (C c * X ^ k) = if k % d = r % d then c else 0 := by
  unfold resCoeff
  rw [C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index]
  simp

lemma resCoeff_X_pow_mul {R : Type*} [CommRing R] (d r : ℕ) (g : R[X]) :
    resCoeff d r (X ^ d * g) = resCoeff d r g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, resCoeff_add, resCoeff_add, hp, hq]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, show X ^ d * (C c * X ^ k) = C c * X ^ (d + k) by
      rw [pow_add]; ring]
    rw [resCoeff_C_mul_X_pow, resCoeff_C_mul_X_pow, Nat.add_mod_left]

lemma resCoeff_dvd_zero {R : Type*} [CommRing R] (d r : ℕ) {f : R[X]}
    (h : (X ^ d - 1 : R[X]) ∣ f) : resCoeff d r f = 0 := by
  obtain ⟨g, rfl⟩ := h
  rw [sub_mul, one_mul, resCoeff_sub, resCoeff_X_pow_mul, sub_self]

lemma resCoeff_sum {R : Type*} [CommRing R] {ι : Type*} (d r : ℕ)
    (s : Finset ι) (f : ι → R[X]) :
    resCoeff d r (∑ i ∈ s, f i) = ∑ i ∈ s, resCoeff d r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [resCoeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, resCoeff_add, ih, Finset.sum_insert ha]

lemma pow_prime_eq_of_sub_mul {R : Type*} [CommRing R] {q : ℕ} (hq : q.Prime)
    (hq2 : (q : R) ^ 2 = 0) {A B u : R} (h : A = B + (q : R) * u) :
    A ^ q = B ^ q := by
  rw [h, add_pow]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero]
  have hrest : ∑ k ∈ range q, B ^ (k + 1) * ((q : R) * u) ^ (q - (k + 1)) * (q.choose (k + 1) : R) =
      B ^ q := by
    have hmem : q - 1 ∈ range q := mem_range.mpr (by have := hq.pos; omega)
    rw [← Finset.add_sum_erase _ _ hmem]
    have hmain : B ^ (q - 1 + 1) * ((q : R) * u) ^ (q - (q - 1 + 1)) * (q.choose (q - 1 + 1) : R) =
        B ^ q := by
      have h1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.pos
      rw [h1, Nat.sub_self, pow_zero, Nat.choose_self]
      simp
    rw [hmain]
    have hzero : ∑ k ∈ (range q).erase (q - 1),
        B ^ (k + 1) * ((q : R) * u) ^ (q - (k + 1)) * (q.choose (k + 1) : R) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk_lt : k < q := mem_range.mp (mem_of_mem_erase hk)
      have hk_ne : k ≠ q - 1 := ne_of_mem_erase hk
      by_cases h1 : q - (k + 1) = 1
      · rw [h1, pow_one]
        have hch : q ∣ q.choose (k + 1) := hq.dvd_choose_self (by omega) (by omega)
        obtain ⟨t, ht⟩ := hch
        rw [ht, Nat.cast_mul]
        calc B ^ (k + 1) * ((q : R) * u) * ((q : R) * (t : R))
            = (q : R) ^ 2 * (B ^ (k + 1) * u * (t : R)) := by ring
          _ = 0 := by rw [hq2, zero_mul]
      · have hge2 : 2 ≤ q - (k + 1) := by omega
        have hpow : ((q : R) * u) ^ (q - (k + 1)) = 0 := by
          rw [mul_pow]
          calc (q : R) ^ (q - (k + 1)) * u ^ (q - (k + 1))
              = (q : R) ^ (2 + (q - (k + 1) - 2)) * u ^ (q - (k + 1)) := by
                rw [Nat.add_sub_cancel' hge2]
            _ = 0 := by rw [pow_add, hq2, zero_mul, zero_mul]
        rw [hpow, mul_zero, zero_mul]
    rw [hzero, add_zero]
  have hge2 : 2 ≤ q := hq.two_le
  have h0 : ((q : R) * u) ^ q = 0 := by
    rw [mul_pow]
    calc (q : R) ^ q * u ^ q
        = (q : R) ^ (2 + (q - 2)) * u ^ q := by rw [Nat.add_sub_cancel' hge2]
      _ = 0 := by rw [pow_add, hq2, zero_mul, zero_mul]
  rw [hrest, h0, zero_mul, add_zero]

lemma sub_one_pow_prime_pow_mod_prime {q : ℕ} (hq : q.Prime) (m : ℕ) :
    ((X - 1 : (ZMod q)[X]) ^ (q ^ m)) = X ^ (q ^ m) - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_succ, one_pow]

lemma exists_mul_q_of_map_eq_zero {q : ℕ} (hq : q.Prime) (f : (ZMod (q ^ 2))[X])
    (hf : f.map (ZMod.castHom (dvd_pow_self q (by norm_num : 2 ≠ 0)) (ZMod q)) = 0) :
    ∃ u : (ZMod (q ^ 2))[X], f = C (q : ZMod (q ^ 2)) * u := by
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcoeff : ∀ k : ℕ, ∃ c : ZMod (q ^ 2), f.coeff k = (q : ZMod (q ^ 2)) * c := by
    intro k
    have hk := congrArg (fun p : (ZMod q)[X] => p.coeff k) hf
    simp only [coeff_map, coeff_zero] at hk
    rw [← ZMod.natCast_zmod_val (f.coeff k), map_natCast, ZMod.natCast_eq_zero_iff] at hk
    obtain ⟨t, ht⟩ := hk
    refine ⟨(t : ZMod (q ^ 2)), ?_⟩
    rw [← ZMod.natCast_zmod_val (f.coeff k), ht, Nat.cast_mul]
  choose g hg using hcoeff
  refine ⟨∑ k ∈ f.support, C (g k) * X ^ k, ?_⟩
  ext k
  rw [coeff_C_mul, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ f.support
  · rw [Finset.sum_ite_eq f.support k g, if_pos hk, hg k]
  · rw [Finset.sum_ite_eq f.support k g, if_neg hk, mul_zero]
    exact notMem_support_iff.mp hk

lemma H2_proof : OMA.R_wp_agrawal_s_conjecture_R1.H2 := by
  intro q a d hq ha hd hcop hdiv
  by_contra hle
  have hqd : q ≤ d := Nat.le_of_not_lt hle
  have hdiv2 : ((X : (ZMod (q ^ 2))[X]) ^ d - 1) ∣
      (X - 1) ^ (q ^ a) - (X ^ (q ^ a) - 1) := by
    have hmap := Polynomial.map_dvd (ZMod.castHom (pow_dvd_pow q ha) (ZMod (q ^ 2))) hdiv
    simpa using hmap
  set m := q ^ (a - 1)
  have hma : m * q = q ^ a := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hmodq : (((X - 1 : (ZMod (q ^ 2))[X]) ^ m - (X ^ m - 1)).map
      (ZMod.castHom (dvd_pow_self q (by norm_num : 2 ≠ 0)) (ZMod q))) = 0 := by
    simp [sub_one_pow_prime_pow_mod_prime hq (a - 1), m]
  obtain ⟨u, hu⟩ := exists_mul_q_of_map_eq_zero hq _ hmodq
  have hq2_zero : ((q : (ZMod (q ^ 2))[X]) ^ 2) = 0 := by
    rw [← C_eq_natCast, ← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
  have hlift : (X - 1 : (ZMod (q ^ 2))[X]) ^ (q ^ a) = (X ^ m - 1) ^ q := by
    rw [← hma, pow_mul]
    apply pow_prime_eq_of_sub_mul hq hq2_zero (u := u)
    rw [← C_eq_natCast]
    linear_combination hu
  rw [hlift] at hdiv2
  have hres0 := resCoeff_dvd_zero d m hdiv2
  have hexp : ((X : (ZMod (q ^ 2))[X]) ^ m - 1) ^ q - (X ^ (q ^ a) - 1) =
      (∑ k ∈ range q, C ((q.choose k : ZMod (q ^ 2)) * (-1) ^ (q - k)) * X ^ (k * m)) + 1 := by
    rw [show (X : (ZMod (q ^ 2))[X]) ^ m - 1 = X ^ m + C (-1) by simp [sub_eq_add_neg]]
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one]
    rw [← pow_mul, hma]
    have hterms : ∑ k ∈ range q, ((X : (ZMod (q ^ 2))[X]) ^ m) ^ k * (C (-1)) ^ (q - k) * (q.choose k : (ZMod (q ^ 2))[X]) =
        ∑ k ∈ range q, C ((q.choose k : ZMod (q ^ 2)) * (-1) ^ (q - k)) * X ^ (k * m) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← pow_mul, mul_comm m k, ← map_pow, ← C_eq_natCast, map_mul]
      ring
    rw [hterms]
    ring
  rw [hexp, resCoeff_add, resCoeff_sum] at hres0
  have hcop_m : Nat.Coprime m d := hcop.pow_left _
  have hm_mod_ne_zero : m % d ≠ 0 := by
    intro h0
    have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero h0
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one (hcop_m.symm ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have := hq.two_le
    omega
  have hone : resCoeff d m (1 : (ZMod (q ^ 2))[X]) = 0 := by
    rw [show (1 : (ZMod (q ^ 2))[X]) = C 1 * X ^ 0 by simp]
    rw [resCoeff_C_mul_X_pow]
    simp [hm_mod_ne_zero.symm]
  rw [hone, add_zero] at hres0
  have h1_mem : 1 ∈ range q := mem_range.mpr hq.one_lt
  rw [← Finset.add_sum_erase _ _ h1_mem] at hres0
  have hrest_zero : ∑ k ∈ (range q).erase 1,
      resCoeff d m (C ((q.choose k : ZMod (q ^ 2)) * (-1) ^ (q - k)) * X ^ (k * m)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [resCoeff_C_mul_X_pow]
    have hk_lt : k < q := mem_range.mp (mem_of_mem_erase hk)
    have hk_ne : k ≠ 1 := ne_of_mem_erase hk
    have hneq : (k * m) % d ≠ m % d := by
      intro heq
      have hmodeq : k * m ≡ 1 * m [MOD d] := by simpa [Nat.ModEq] using heq
      have hk1 : k ≡ 1 [MOD d] := Nat.ModEq.cancel_right_of_coprime hcop_m.symm hmodeq
      have hkd : k % d = k := Nat.mod_eq_of_lt (by omega)
      have h1d : 1 % d = 1 := Nat.mod_eq_of_lt (by have := hq.two_le; omega)
      rw [Nat.ModEq, hkd, h1d] at hk1
      exact hk_ne hk1
    simp [hneq]
  rw [hrest_zero, add_zero] at hres0
  rw [resCoeff_C_mul_X_pow] at hres0
  simp only [one_mul, ↓reduceIte, Nat.choose_one_right] at hres0
  have hu1 : IsUnit ((-1 : ZMod (q ^ 2)) ^ (q - 1)) := (isUnit_one.neg).pow _
  have hq0 : (q : ZMod (q ^ 2)) = 0 := hu1.mul_left_eq_zero.mp hres0
  have hdvd : q ^ 2 ∣ q := (ZMod.natCast_eq_zero_iff q (q ^ 2)).mp hq0
  have hle' : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos hdvd
  have := hq.two_le
  nlinarith

end OMA.R_wp_agrawal_s_conjecture_R1_H2

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1.H2 :=
  OMA.R_wp_agrawal_s_conjecture_R1_H2.H2_proof
