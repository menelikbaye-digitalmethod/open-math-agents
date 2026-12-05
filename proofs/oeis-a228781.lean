import OMAStatements.S_oeis_a228781

namespace OMA.P_oeis_a228781
open OMA.S_oeis_a228781 Polynomial

/-- telescoping: (Σ_{k=1..n} 2 sin(kθ)) sin(θ/2) = cos(θ/2) - cos((2n+1)θ/2) -/
theorem tele (θ : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, 2 * Real.sin (k * θ)) * Real.sin (θ / 2) =
      Real.cos (θ / 2) - Real.cos ((2 * n + 1) * θ / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    have h := Real.cos_sub_cos ((2 * n + 1) * θ / 2) ((2 * (n + 1 : ℕ) + 1) * θ / 2)
    push_cast at h ⊢
    have e1 : ((2 * (n : ℝ) + 1) * θ / 2 + (2 * ((n : ℝ) + 1) + 1) * θ / 2) / 2 = ((n : ℝ) + 1) * θ := by ring
    have e2 : ((2 * (n : ℝ) + 1) * θ / 2 - (2 * ((n : ℝ) + 1) + 1) * θ / 2) / 2 = -(θ / 2) := by ring
    rw [e1, e2, Real.sin_neg] at h
    linarith

/-- pairing even and odd indices -/
theorem sum_pair {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

theorem sum_eq_cot (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, 2 * Real.sin (k * Real.pi / (2 * m + 1 : ℕ))) =
      Real.cos (Real.pi / (2 * (2 * m + 1 : ℕ))) / Real.sin (Real.pi / (2 * (2 * m + 1 : ℕ))) := by
  set θ : ℝ := Real.pi / (2 * m + 1 : ℕ) with hθ
  have hpos : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
  have hs : 0 < Real.sin (θ / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hθ]; positivity
    · rw [hθ, div_div]
      apply div_lt_self Real.pi_pos
      have : (1 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
      linarith
  have ht := tele θ m
  have hc : Real.cos ((2 * m + 1) * θ / 2) = 0 := by
    rw [hθ]
    have : (2 * (m : ℝ) + 1) * (Real.pi / ((2 * m + 1 : ℕ) : ℝ)) / 2 = Real.pi / 2 := by
      push_cast; field_simp
    rw [this, Real.cos_pi_div_two]
  rw [hc, sub_zero] at ht
  have e : ∀ k : ℕ, (k : ℝ) * Real.pi / ((2 * m + 1 : ℕ) : ℝ) = k * θ := by
    intro k; rw [hθ]; ring
  simp_rw [e]
  have e2 : Real.pi / (2 * ((2 * m + 1 : ℕ) : ℝ)) = θ / 2 := by rw [hθ]; ring
  rw [e2, eq_div_iff hs.ne']
  exact ht

theorem I_pow_re_even (j : ℕ) : (Complex.I ^ (2 * j)).re = (-1) ^ j := by
  rw [pow_mul, Complex.I_sq]
  have : ((-1 : ℂ) ^ j) = ((((-1 : ℝ) ^ j : ℝ)) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]

theorem I_pow_re_odd (j : ℕ) : (Complex.I ^ (2 * j + 1)).re = 0 := by
  rw [pow_succ, pow_mul, Complex.I_sq]
  have : ((-1 : ℂ) ^ j) = ((((-1 : ℝ) ^ j : ℝ)) : ℂ) := by push_cast; rfl
  rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem root (m : ℕ) (y s : ℝ) (hs : s ≠ 0) (hy : y ≠ 0)
    (hkey : ((s : ℂ) * ((y : ℂ) + Complex.I)) ^ (2 * m + 1) = Complex.I) :
    ∑ i ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - i) * ((2 * m + 1).choose (2 * i + 1) : ℝ) * (y ^ 2) ^ i = 0 := by
  have h1 : ((y : ℂ) + Complex.I) ^ (2 * m + 1) = Complex.I * ((1 / s ^ (2 * m + 1) : ℝ) : ℂ) := by
    rw [mul_pow] at hkey
    have hs' : ((s : ℂ) ^ (2 * m + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hs)
    calc ((y : ℂ) + Complex.I) ^ (2 * m + 1)
        = ((s : ℂ) ^ (2 * m + 1) * ((y : ℂ) + Complex.I) ^ (2 * m + 1)) * (1 / (s : ℂ) ^ (2 * m + 1)) := by
          field_simp
      _ = Complex.I * ((1 / s ^ (2 * m + 1) : ℝ) : ℂ) := by rw [hkey]; push_cast; ring
  have hre : (((y : ℂ) + Complex.I) ^ (2 * m + 1)).re = 0 := by
    rw [h1, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  rw [add_comm, add_pow, Complex.re_sum] at hre
  have hterm : ∀ k ∈ Finset.range (2 * m + 1 + 1),
      (Complex.I ^ k * (y : ℂ) ^ (2 * m + 1 - k) * ((2 * m + 1).choose k : ℂ)).re =
        (Complex.I ^ k).re * (y ^ (2 * m + 1 - k) * ((2 * m + 1).choose k : ℝ)) := by
    intro k _
    have : (y : ℂ) ^ (2 * m + 1 - k) * ((2 * m + 1).choose k : ℂ) =
        ((y ^ (2 * m + 1 - k) * ((2 * m + 1).choose k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [mul_assoc, this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [Finset.sum_congr rfl hterm, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_pair] at hre
  simp only [I_pow_re_even, I_pow_re_odd, zero_mul, add_zero] at hre
  -- hre : Σ_j (-1)^j * (y^(2m+1-2j) * C(2m+1, 2j)) = 0
  have hre2 : y * ∑ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ j * ((2 * m + 1).choose (2 * j) : ℝ) * (y ^ 2) ^ (m - j) = 0 := by
    rw [Finset.mul_sum, ← hre]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show 2 * m + 1 - 2 * j = 2 * (m - j) + 1 by omega]
    ring
  have hsum := (mul_eq_zero.mp hre2).resolve_left hy
  rw [← hsum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show m + 1 - 1 - i = m - i by omega, show m - (m - i) = i by omega]
  have hc : (2 * m + 1).choose (2 * (m - i)) = (2 * m + 1).choose (2 * i + 1) := by
    rw [show 2 * (m - i) = 2 * m + 1 - (2 * i + 1) by omega, Nat.choose_symm (by omega)]
  rw [hc]

noncomputable def fZ (m : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (m + 1), C ((-1 : ℤ) ^ (m - i) * ((2 * m + 1).choose (2 * i + 1) : ℤ)) * X ^ i

theorem fZ_coeff (m n : ℕ) : (fZ m).coeff n =
    if n < m + 1 then (-1 : ℤ) ^ (m - n) * ((2 * m + 1).choose (2 * n + 1) : ℤ) else 0 := by
  unfold fZ
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem fZ_natDegree_le (m : ℕ) : (fZ m).natDegree ≤ m := by
  unfold fZ
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [Finset.mem_range] at hi
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem fZ_monic (m : ℕ) : (fZ m).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one m (fZ_natDegree_le m)
  rw [fZ_coeff, if_pos (by omega), Nat.sub_self, pow_zero, one_mul,
    show 2 * m + 1 = 2 * m + 1 from rfl, Nat.choose_self]
  simp

theorem fZ_natDegree (m : ℕ) : (fZ m).natDegree = m := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (fZ_natDegree_le m)
  rw [fZ_coeff, if_pos (by omega), Nat.sub_self, pow_zero, one_mul, Nat.choose_self]
  simp

theorem fZ_irr (m : ℕ) (hm : 1 ≤ m) (hp : (2 * m + 1).Prime) : Irreducible (fZ m) := by
  set p := 2 * m + 1 with hpdef
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hprime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp0).mpr (Nat.prime_iff_prime_int.mp hp)
  have hne : Ideal.span {(p : ℤ)} ≠ ⊤ := hprime.ne_top
  have hE : (fZ m).IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
    apply (fZ_monic m).isEisensteinAt_of_mem_of_notMem hne
    · intro n hn
      rw [fZ_natDegree] at hn
      rw [fZ_coeff, if_pos (by omega), Ideal.mem_span_singleton]
      apply dvd_mul_of_dvd_right
      exact Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
    · rw [fZ_coeff, if_pos (by omega), Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro h
      simp only [Nat.sub_zero, mul_zero, zero_add, Nat.choose_one_right] at h
      have h2 : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
        have hu : IsUnit ((-1 : ℤ) ^ m) := (isUnit_neg_one (α := ℤ)).pow m
        exact (hu.dvd_mul_left).mp h
      have h3 : p ^ 2 ∣ p := by exact_mod_cast h2
      have h4 := Nat.le_of_dvd (by omega) h3
      have h5 := hp.two_le
      nlinarith
  exact hE.irreducible hprime (fZ_monic m).isPrimitive (by rw [fZ_natDegree]; omega)

theorem mustonen_eq (m : ℕ) : mustonen (2 * m + 1) = (fZ m).map (Int.castRingHom ℚ) := by
  unfold mustonen fZ
  rw [show (2 * m + 1 - 1) / 2 = m by omega, Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

end OMA.P_oeis_a228781

open OMA.S_oeis_a228781 Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a228781.main := by
  intro p hp hp2
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨m, hm⟩
    · exact absurd h hp2
    · exact ⟨m, hm⟩
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd hp (by norm_num)
    · exact h
  set h : ℝ := Real.pi / (2 * (2 * m + 1 : ℕ)) with hh
  have hpos : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
  have hs : 0 < Real.sin h := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [hh]; positivity
    · rw [hh]
      apply div_lt_self Real.pi_pos
      have : (1 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
      linarith
  have hc : 0 < Real.cos h := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < h := by rw [hh]; positivity
      linarith [Real.pi_pos]
    · rw [hh]
      have : (2 : ℝ) < 2 * ((2 * m + 1 : ℕ) : ℝ) := by
        have : (3 : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
        linarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
  set y : ℝ := Real.cos h / Real.sin h with hy
  have hy0 : y ≠ 0 := (div_pos hc hs).ne'
  have hS : S2 (2 * m + 1) = y ^ 2 := by
    unfold S2
    rw [show (2 * m + 1 - 1) / 2 = m by omega, OMA.P_oeis_a228781.sum_eq_cot m]
  have hkey : (((Real.sin h : ℝ) : ℂ) * ((y : ℂ) + Complex.I)) ^ (2 * m + 1) = Complex.I := by
    have e1 : ((Real.sin h : ℝ) : ℂ) * ((y : ℂ) + Complex.I) =
        Complex.cos (h : ℂ) + Complex.sin (h : ℂ) * Complex.I := by
      rw [hy, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have : Complex.sin (h : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hs.ne'
      push_cast
      field_simp
    rw [e1, Complex.cos_add_sin_mul_I_pow]
    have e2 : ((2 * m + 1 : ℕ) : ℂ) * (h : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
      have : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 1 ≠ 0)
      rw [hh]; push_cast; field_simp
    rw [e2, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hroot := OMA.P_oeis_a228781.root m y (Real.sin h) hs.ne' hy0 hkey
  have haeval : aeval (S2 (2 * m + 1)) (mustonen (2 * m + 1)) = 0 := by
    rw [hS, ← hroot]
    unfold mustonen
    rw [show (2 * m + 1 - 1) / 2 = m by omega, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [OMA.P_oeis_a228781.mustonen_eq] at haeval ⊢
  have hirr := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (OMA.P_oeis_a228781.fZ_monic m).isPrimitive).mp (OMA.P_oeis_a228781.fZ_irr m hm hp)
  exact (minpoly.eq_of_irreducible_of_monic hirr haeval ((OMA.P_oeis_a228781.fZ_monic m).map _)).symm

-- The statement statements/oeis-a228781.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
