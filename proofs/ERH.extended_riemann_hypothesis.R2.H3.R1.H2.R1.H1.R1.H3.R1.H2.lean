import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1

namespace OMA.Batch3ERH

open Filter Real

lemma sq_form (c' j : ℕ) :
    ∃ u : ℕ, Odd u ∧ (1 + 4 * c') ^ (2 ^ j) = 1 + 2 ^ j * (4 * c') * u := by
  induction j with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ j ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨u + 2 * (2 ^ j * c' * u ^ 2), hu.add_even (even_two_mul _), ?_⟩
    rw [pow_succ, pow_mul, h]
    ring

lemma unit_exists (c s : ℕ) (hc4 : 4 ∣ c) (hc0 : 0 < c) (p : 2 ^ (s + 1) ∣ c * 2 ^ s) :
    ∃ g : (ZMod (c * 2 ^ s))ˣ, ZMod.unitsMap (dvd_mul_right c (2 ^ s)) g = 1 ∧
      2 ^ (s + 1) ≤ orderOf (ZMod.unitsMap p g) * c := by
  obtain ⟨c', rfl⟩ := hc4
  have hodd : Nat.Coprime (1 + 4 * c') 2 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
  have hcop : Nat.Coprime (1 + 4 * c') (4 * c' * 2 ^ s) :=
    Nat.Coprime.mul_right (Nat.coprime_add_self_left.2 (Nat.coprime_one_left _))
      (hodd.pow_right s)
  refine ⟨ZMod.unitOfCoprime (1 + 4 * c') hcop, ?_, ?_⟩
  · ext
    have hc := map_natCast (ZMod.castHom (dvd_mul_right (4 * c') (2 ^ s)) (ZMod (4 * c')))
      (1 + 4 * c')
    have h1 : ((1 + 4 * c' : ℕ) : ZMod (4 * c')) = 1 := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
    rw [h1] at hc
    simpa [ZMod.unitsMap_def] using hc
  · set h := ZMod.unitsMap p (ZMod.unitOfCoprime (1 + 4 * c') hcop) with hh
    have hval : (h : ZMod (2 ^ (s + 1))) = ((1 + 4 * c' : ℕ) : ZMod (2 ^ (s + 1))) := by
      have hc := map_natCast (ZMod.castHom p (ZMod (2 ^ (s + 1)))) (1 + 4 * c')
      simpa [hh, ZMod.unitsMap_def] using hc
    have hdvd : orderOf h ∣ 2 ^ s := by
      have h0 := orderOf_dvd_card (x := h)
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two] at h0
      simpa using h0
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    obtain ⟨u, hu, hpow⟩ := sq_form c' j
    have h1 : h ^ (2 ^ j) = 1 := hj ▸ pow_orderOf_eq_one h
    have h2 : (((1 + 4 * c') ^ (2 ^ j) : ℕ) : ZMod (2 ^ (s + 1))) = ((1 : ℕ) : ZMod (2 ^ (s + 1))) := by
      rw [Nat.cast_pow, ← hval, ← Units.val_pow_eq_pow_val, h1]
      simp
    rw [ZMod.natCast_eq_natCast_iff, hpow] at h2
    have h3 : 2 ^ (s + 1) ∣ 2 ^ j * (4 * c') * u := by
      have := (Nat.modEq_iff_dvd' (by omega)).1 h2.symm
      simpa using this
    have hcu : Nat.Coprime (2 ^ (s + 1)) u :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hu.not_two_dvd_nat)
    have h4 : 2 ^ (s + 1) ∣ 2 ^ j * (4 * c') := hcu.dvd_of_dvd_mul_right h3
    have := Nat.le_of_dvd (Nat.mul_pos (pow_pos two_pos j) hc0) h4
    rw [hj]
    exact this

lemma poly_le_two_pow (c m : ℕ) : ∃ T : ℕ, ∀ t ≥ T, c * (t + 1) ^ m ≤ 2 ^ t := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (m + 1) (r := (2 : ℝ)) one_lt_two
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max T0 (c * 2 ^ m + 1), fun t ht => ?_⟩
  have ht0 : T0 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : c * 2 ^ m + 1 ≤ t := le_trans (le_max_right _ _) ht
  have h := hT0 t ht0
  have h2pos : (0 : ℝ) < 2 ^ t := by positivity
  rw [div_lt_one h2pos] at h
  have hnat : t ^ (m + 1) < 2 ^ t := by exact_mod_cast h
  have hle : (t + 1) ^ m ≤ (2 * t) ^ m := Nat.pow_le_pow_left (by omega) m
  calc c * (t + 1) ^ m ≤ c * (2 * t) ^ m := Nat.mul_le_mul_left c hle
    _ = c * 2 ^ m * t ^ m := by rw [mul_pow]; ring
    _ ≤ t * t ^ m := Nat.mul_le_mul_right _ (by omega)
    _ = t ^ (m + 1) := by ring
    _ ≤ 2 ^ t := hnat.le

lemma cube_le_exp (z : ℝ) (hz : 0 ≤ z) : z ^ 3 / 27 ≤ exp z := by
  have h := Real.add_one_le_exp (z / 3)
  have h3 : exp z = exp (z / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h3]
  calc z ^ 3 / 27 = (z / 3) ^ 3 := by ring
    _ ≤ exp (z / 3) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3

end OMA.Batch3ERH

open Filter Real in
theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro M _ hM ε hε6 hε1
  have hε : 0 < ε := by linarith
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hqε : 1 < ε * q := by
    rw [div_lt_iff₀ hε] at hq
    linarith
  have hqn : 0 < q := by exact_mod_cast hq0
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 8 * q := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 22 * r := ⟨_, rfl⟩
  have hr0 : 0 < r := by omega
  have hd0 : 0 < d := by omega
  obtain ⟨T, hT⟩ := OMA.Batch3ERH.poly_le_two_pow
    ((324 * (22 * r)) ^ (d + 2) * M * (243 * (22 * r)) * (d + 2)) (d + 2 + 1)
  have h6 : (1e6 : ℝ) = 1000000 := by norm_num
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop
    (1000000000000 * (18 / ε) ^ 3 + 2000000 / ε + 2 * ((r : ℝ) * (T + d) + 2) + 2),
    eventually_gt_atTop (1 : ℝ)] with x hy hx1
  have hx0 : 0 < x := by linarith
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = log x := ⟨_, rfl⟩
  rw [← hydef] at hy
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hpos1 : (0 : ℝ) ≤ 1000000000000 * (18 / ε) ^ 3 := by positivity
  have hpos2 : (0 : ℝ) ≤ 2000000 / ε := by positivity
  have hpos3 : (0 : ℝ) ≤ 2 * ((r : ℝ) * (T + d) + 2) := by positivity
  have hy1 : 1000000000000 * (18 / ε) ^ 3 ≤ y := by linarith
  have hy2 : 2000000 / ε ≤ y := by linarith
  have hy3 : 2 * ((r : ℝ) * (T + d) + 2) ≤ y := by linarith
  have hy4 : 2 ≤ y := by linarith
  have hB : x ^ ε = exp (y * ε) := by rw [Real.rpow_def_of_pos hx0, hydef]
  have hv : x ^ (ε / 6) = exp (y * (ε / 6)) := by rw [Real.rpow_def_of_pos hx0, hydef]
  have hsq : √x = exp (y / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0, hydef]
    congr 1
    ring
  -- the first four conjuncts
  have c1 : (1e6 * log x) ^ 2 ≤ x ^ (ε / 6) := by
    rw [hv, h6, ← hydef]
    have hc := OMA.Batch3ERH.cube_le_exp (y * (ε / 6)) (by positivity)
    have hk : 1000000000000 ≤ y * (ε / 18) ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hy1 (by positivity : (0 : ℝ) ≤ (ε / 18) ^ 3)
      have e : (1000000000000 : ℝ) * (18 / ε) ^ 3 * (ε / 18) ^ 3 = 1000000000000 := by
        field_simp
      linarith
    have h2 := mul_le_mul_of_nonneg_right hk (sq_nonneg y)
    have e2 : (y * (ε / 6)) ^ 3 / 27 = y * (ε / 18) ^ 3 * y ^ 2 := by ring
    have e3 : (1000000 * y) ^ 2 = 1000000000000 * y ^ 2 := by ring
    linarith
  have c2 : 100 * log (x ^ ε) ≤ log x := by
    rw [Real.log_rpow hx0, ← hydef]
    have := mul_le_mul_of_nonneg_right hε1.le (by linarith : (0 : ℝ) ≤ y)
    linarith
  have c3 : 1e6 * x ^ (ε / 6) ≤ x ^ ε := by
    have hsplit : x ^ ε = x ^ (ε / 6) * x ^ (5 * ε / 6) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have hbig : (1e6 : ℝ) ≤ x ^ (5 * ε / 6) := by
      rw [Real.rpow_def_of_pos hx0, ← hydef, h6]
      have h1 := Real.add_one_le_exp (y * (5 * ε / 6))
      have h2 := mul_le_mul_of_nonneg_right hy2 (by positivity : (0 : ℝ) ≤ 5 * ε / 6)
      have e : (2000000 : ℝ) / ε * (5 * ε / 6) = 5000000 / 3 := by field_simp; ring
      linarith
    rw [hsplit, mul_comm]
    exact mul_le_mul_of_nonneg_left hbig (Real.rpow_nonneg hx0.le _)
  have c4 : 6 * log (x ^ (ε / 6)) ≤ log (x ^ ε) := by
    rw [Real.log_rpow hx0, Real.log_rpow hx0]
    linarith
  -- the exponent E
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = ⌈y / (2 * log 2)⌉₊ := ⟨_, rfl⟩
  have hlogpos : 0 < log 2 := by linarith
  have hEge : y / (2 * log 2) ≤ E := by rw [hEdef]; exact Nat.le_ceil _
  have hElt : (E : ℝ) < y / (2 * log 2) + 1 := by
    rw [hEdef]; exact Nat.ceil_lt_add_one (by positivity)
  have hE1 : y / 2 ≤ E * log 2 := by
    rw [div_le_iff₀ (by positivity)] at hEge
    linarith
  have hE2 : E * log 2 < y / 2 + log 2 := by
    have h := mul_lt_mul_of_pos_right hElt hlogpos
    have e1 : (y / (2 * log 2) + 1) * log 2 = y / 2 + log 2 := by field_simp
    linarith
  have h2E : ((2 ^ E : ℕ) : ℝ) = exp (E * log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
    push_cast
    rfl
  have hmem : ((2 ^ E : ℕ) : ℝ) ∈ Set.Icc (√x) (2 * √x) := by
    rw [h2E, hsq]
    constructor
    · exact Real.exp_le_exp.mpr hE1
    · have e : 2 * exp (y / 2) = exp (y / 2 + log 2) := by
        rw [Real.exp_add, Real.exp_log two_pos]; ring
      rw [e]
      exact Real.exp_le_exp.mpr hE2.le
  have hEnn : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hEbig : (r : ℝ) * (T + d) + 2 ≤ E := by
    have h := mul_le_mul_of_nonneg_left hl2b.le hEnn
    have : y / 2 ≤ E := by linarith
    linarith
  have hEbigN : r * (T + d) + 2 ≤ E := by exact_mod_cast hEbig
  have hs32 : ((E * 22 : ℕ) : ℝ) ≤ 32 * log x := by
    rw [← hydef]
    push_cast
    have h073 : y / (2 * log 2) ≤ 73 / 100 * y := by
      rw [div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left hl2a.le (by linarith : (0 : ℝ) ≤ y)
      linarith
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = E / r := ⟨_, rfl⟩
  have htl : r * t ≤ E := by rw [ht]; exact Nat.mul_div_le E r
  have htu : E < r * t + r := by
    have h := Nat.lt_mul_div_succ E hr0
    rw [mul_add, mul_one, ← ht] at h
    exact h
  have htT : T + d ≤ t := by
    rw [ht, Nat.le_div_iff_mul_le hr0, mul_comm]
    linarith
  have ht_le_E : t ≤ E := le_trans (Nat.le_mul_of_pos_left t hr0) htl
  -- lower bound for B
  have hBlow : ((2 ^ (8 * t) : ℕ) : ℝ) ≤ x ^ ε := by
    rw [hB]
    have e : ((2 ^ (8 * t) : ℕ) : ℝ) = exp (((8 * t : ℕ) : ℝ) * log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
      push_cast
      rfl
    rw [e]
    apply Real.exp_le_exp.mpr
    have hrt : (8 : ℝ) * t * q ≤ E := by
      have h : 8 * t * q ≤ E := by
        rw [hr] at htl
        calc 8 * t * q = 8 * q * t := by ring
          _ ≤ E := htl
      exact_mod_cast h
    have hE2' : (2 : ℝ) ≤ E := by
      have : (0 : ℝ) ≤ (r : ℝ) * (T + d) := by positivity
      linarith
    have h1 : E * log 2 ≤ y := by linarith
    have ht0 : (0 : ℝ) ≤ 8 * t * log 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hqε.le ht0
    have h3 := mul_le_mul_of_nonneg_right hrt (by positivity : (0 : ℝ) ≤ ε * log 2)
    have h4 := mul_le_mul_of_nonneg_right h1 hε.le
    push_cast
    linarith
  -- the sizes
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = E * 22 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 3 ^ (Nat.log 3 s + 5) := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by omega
  have hA1 : A ≤ 243 * s := by
    rw [hA, pow_add]
    have := Nat.pow_log_le_self 3 hs0
    omega
  have hA0 : 0 < A := by rw [hA]; positivity
  have h4 : 4 ∣ M * A := Dvd.dvd.mul_right (dvd_trans (by norm_num) hM) A
  have hc0 : 0 < M * A := Nat.mul_pos hM0 hA0
  have p : 2 ^ (s + 1) ∣ M * A * 2 ^ s := by
    rw [pow_succ, mul_comm (2 ^ s) 2]
    exact mul_dvd_mul (dvd_trans (by norm_num) h4) dvd_rfl
  obtain ⟨g, hg1, hgo⟩ := OMA.Batch3ERH.unit_exists (M * A) s h4 hc0 p
  -- the parameters
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = 22 * E - 7 * t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = a / d := ⟨_, rfl⟩
  have ha_eq : a + 7 * t = 22 * E := by omega
  have hwd : w * d ≤ a := by rw [hw]; exact Nat.div_mul_le_self a d
  have hwd2 : a < d * (w + 1) := by rw [hw]; exact Nat.lt_mul_div_succ a hd0
  have hwt : w ≤ t := by
    have h1 : d * w < d * (t + 1) := by
      have e : d * (t + 1) = 22 * (r * t + r) := by rw [hd]; ring
      rw [e, mul_comm]
      omega
    have := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hI : t + s ≤ 8 * t + (w + 1) * d := by
    rw [hs, mul_comm (w + 1) d]
    omega
  have hII : t + (w + 1) * (d + 2) ≤ s + 1 := by
    have e : (w + 1) * (d + 2) = w * d + 2 * w + d + 2 := by ring
    rw [hs, e]
    omega
  have hJ := hT t (by omega)
  have hjunk : (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2) ≤ 2 ^ t := by
    refine le_trans ?_ hJ
    have e : r * (t + 1) = r * t + r := by ring
    have h1 : 324 * s ≤ 324 * (22 * r) * (t + 1) := by
      rw [hs, mul_assoc, mul_assoc, e]
      omega
    have h2 : 243 * s ≤ 243 * (22 * r) * (t + 1) := by
      rw [hs, mul_assoc, mul_assoc, e]
      omega
    calc (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2)
        ≤ (324 * (22 * r) * (t + 1)) ^ (d + 2) * M * (243 * (22 * r) * (t + 1)) * (d + 2) := by
          gcongr
      _ = (324 * (22 * r)) ^ (d + 2) * M * (243 * (22 * r)) * (d + 2) * (t + 1) ^ (d + 2 + 1) := by
          rw [mul_pow, pow_succ (t + 1)]
          ring
  have hR1 : (324 * s * 2 ^ (w + 1)) ^ (d + 2) ≤ orderOf (ZMod.unitsMap p g) := by
    have hjunk1 : (324 * s) ^ (d + 2) * (M * A) ≤ 2 ^ t := by
      refine le_trans ?_ hjunk
      calc (324 * s) ^ (d + 2) * (M * A) = (324 * s) ^ (d + 2) * M * A * 1 := by ring
        _ ≤ (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hA1) (by omega)
    have h : (324 * s * 2 ^ (w + 1)) ^ (d + 2) * (M * A) ≤
        orderOf (ZMod.unitsMap p g) * (M * A) := by
      calc (324 * s * 2 ^ (w + 1)) ^ (d + 2) * (M * A)
          = (324 * s) ^ (d + 2) * (M * A) * 2 ^ ((w + 1) * (d + 2)) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ 2 ^ t * 2 ^ ((w + 1) * (d + 2)) := Nat.mul_le_mul_right _ hjunk1
        _ = 2 ^ (t + (w + 1) * (d + 2)) := (pow_add 2 t _).symm
        _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right two_pos hII
        _ ≤ _ := hgo
    exact Nat.le_of_mul_le_mul_right h hc0
  have hR2 : (d + 2) * A * 2 ^ s ≤ 2 ^ (8 * t) * (2 ^ (w + 1)) ^ d := by
    have hjunk2 : (d + 2) * A ≤ 2 ^ t := by
      refine le_trans ?_ hjunk
      have h1 : 1 ≤ (324 * s) ^ (d + 2) * M :=
        Nat.mul_pos (pow_pos (by omega) _) hM0
      calc (d + 2) * A = 1 * A * (d + 2) := by ring
        _ ≤ (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 hA1)
    calc (d + 2) * A * 2 ^ s ≤ 2 ^ t * 2 ^ s := Nat.mul_le_mul_right _ hjunk2
      _ = 2 ^ (t + s) := (pow_add 2 t s).symm
      _ ≤ 2 ^ (8 * t + (w + 1) * d) := Nat.pow_le_pow_right two_pos hI
      _ = 2 ^ (8 * t) * (2 ^ (w + 1)) ^ d := by rw [pow_add, pow_mul 2 (w + 1) d]
  set K : ℝ := ((2 ^ (w + 1) : ℕ) : ℝ) with hKdef
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hR2r : (((d + 2) * A * 2 ^ s : ℕ) : ℝ) ≤ ((2 ^ (8 * t) : ℕ) : ℝ) * K ^ d := by
    rw [hKdef, ← Nat.cast_pow, ← Nat.cast_mul]
    exact_mod_cast hR2
  have e1 : (((d + 2) * A * 2 ^ s : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) * ((A * 2 ^ s : ℕ) : ℝ) := by
    push_cast; ring
  rw [e1] at hR2r
  have c7 : ((A * 2 ^ s : ℕ) : ℝ) / x ^ ε ≤ K ^ (d + 2) / (((d + 2 : ℕ) : ℝ) * K ^ 2) := by
    have hBpos : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
    have hKpos : 0 < K := by rw [hKdef]; positivity
    rw [div_le_div_iff₀ hBpos (by positivity), pow_add]
    have h1 := mul_le_mul_of_nonneg_right hR2r (pow_nonneg hK 2)
    have h2 := mul_le_mul_of_nonneg_right hBlow (mul_nonneg (pow_nonneg hK d) (pow_nonneg hK 2))
    linarith
  obtain ⟨e, rfl⟩ : ∃ e, E = e + 1 := ⟨E - 1, by omega⟩
  subst hs
  subst hA
  exact ⟨c1, c2, c3, c4, e, hmem, hs32, p, g, d + 2, 2 ^ (w + 1), hg1, hR1, c7⟩
