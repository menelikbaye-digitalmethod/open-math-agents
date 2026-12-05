import OMAStatements.S_oeis_a234520

open Polynomial BigOperators


-- A positive real with rational nonzero power has zero trace unless rational.
set_option maxHeartbeats 2000000 in
private theorem pure_trace (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    (x : K) (hx : 0 < (x : ℝ)) {N : ℕ} (hN : N ≠ 0)
    (r : ℚ) (hr : (x : ℝ) ^ N = (r : ℝ))
    (hirr : ∀ q : ℚ, (x : ℝ) ≠ (q : ℝ)) :
    Algebra.trace ℚ K x = 0 := by
  classical
  have hxint : IsIntegral ℚ x := by
    first | exact IsIntegral.of_finite ℚ x | exact?
  let S := IntermediateField.adjoin ℚ ({x} : Set K)
  letI : FiniteDimensional ℚ S := IntermediateField.adjoin.finiteDimensional hxint
  let y : S := IntermediateField.AdjoinSimple.gen ℚ x
  let d := (minpoly ℚ x).natDegree
  let q := |Algebra.norm ℚ y|
  have hd : Module.finrank ℚ S = d := IntermediateField.adjoin.finrank hxint
  have hdpos : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  have hy : y ^ N = algebraMap ℚ S r := by
    apply Subtype.ext
    change x ^ N = algebraMap ℚ K r
    apply Subtype.ext
    change (x : ℝ) ^ N = (r : ℝ)
    exact hr
  have hnorm : (Algebra.norm ℚ y) ^ N = r ^ d := by
    rw [← map_pow, hy, Algebra.norm_algebraMap, hd]
  have hrpos : 0 < (r : ℝ) := hr ▸ pow_pos hx N
  have hrealnorm : (q : ℝ) ^ N = ((x : ℝ) ^ d) ^ N := by
    have hcast := congrArg (fun z : ℚ => (z : ℝ)) hnorm
    push_cast at hcast
    dsimp [q]
    rw [Rat.cast_abs, ← abs_pow, hcast, abs_of_pos (pow_pos hrpos d)]
    rw [← hr, ← pow_mul, ← pow_mul, Nat.mul_comm N d]
  have hq0 : 0 ≤ (q : ℝ) := by
    exact_mod_cast (show 0 ≤ q from abs_nonneg _)
  have hroot : (q : ℝ) = (x : ℝ) ^ d :=
    (pow_left_inj₀ hq0 (pow_nonneg hx.le d) hN).mp hrealnorm
  have hd2 : 2 ≤ d := by
    by_contra! h
    have hd1 : d = 1 := by omega
    exact hirr q (by simpa [hd1] using hroot.symm)
  have hxpow : x ^ d = algebraMap ℚ K q := by
    apply Subtype.ext
    change (x : ℝ) ^ d = (q : ℝ)
    exact hroot.symm
  have hpmonic : (X ^ d - C q : Polynomial ℚ).Monic :=
    monic_X_pow_sub_C q (by omega)
  have hpoly : (X ^ d - C q : Polynomial ℚ) = minpoly ℚ x := by
    apply minpoly.unique_of_degree_le_degree_minpoly ℚ x hpmonic
    · simp [hxpow]
    · rw [degree_eq_natDegree hpmonic.ne_zero,
        degree_eq_natDegree (minpoly.ne_zero hxint), natDegree_X_pow_sub_C] <;> rfl
  have hc : (X ^ d - C q : Polynomial ℚ).nextCoeff = 0 := by
    unfold Polynomial.nextCoeff
    simp [natDegree_X_pow_sub_C, coeff_sub, coeff_X_pow, coeff_C,
      show d - 1 ≠ d by omega, show d ≠ d - 1 by omega,
      show d - 1 ≠ 0 by omega, show 0 ≠ d - 1 by omega]
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, ← hpoly, hc]
  simp

private def SmallRad (N : ℕ) (x : ℝ) : Prop :=
  0 < x ∧ x < 2 ∧ ∃ A : ℕ, x ^ N = (A : ℝ)

-- Distinct positive radicals below two cannot have a rational ratio.
set_option maxHeartbeats 2000000 in
private theorem small_ratio {N : ℕ} (hN : N ≠ 0) {x y : ℝ}
    (hx : SmallRad N x) (hy : SmallRad N y) (r : ℚ)
    (hr : x / y = (r : ℝ)) : x = y := by
  obtain ⟨hx0, hx2, A, hA⟩ := hx
  obtain ⟨hy0, hy2, B, hB⟩ := hy
  have hr0 : 0 < (r : ℝ) := hr ▸ div_pos hx0 hy0
  have hrq : 0 < r := by exact_mod_cast hr0
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr hrq.le
  let u := r.num.natAbs
  let v := r.den
  have hu : (u : ℤ) = r.num := Int.natAbs_of_nonneg hnum
  have hv : 0 < v := r.den_pos
  have hcop : Nat.Coprime u v := r.reduced
  have hrat : (r : ℝ) = (u : ℝ) / (v : ℝ) := by
    rw [Rat.cast_def, ← hu]
    push_cast <;> rfl
  have huv : x * (v : ℝ) = y * (u : ℝ) := by
    have h := (div_eq_div_iff hy0.ne' (by positivity : (v : ℝ) ≠ 0)).mp (hr.trans hrat)
    rw [h]
    ring
  have hu0 : 0 < u := by
    by_contra! h
    have hzero : u = 0 := by omega
    rw [hzero, Nat.cast_zero, mul_zero] at huv
    exact (mul_pos hx0 (by positivity : 0 < (v : ℝ))).ne' huv
  have heqR := congrArg (fun t : ℝ => t ^ N) huv
  rw [mul_pow, mul_pow, hA, hB] at heqR
  have heq : A * v ^ N = B * u ^ N := by exact_mod_cast heqR
  have hcopN : Nat.Coprime (u ^ N) (v ^ N) := hcop.pow N N
  have hdu : u ^ N ∣ A := by
    apply hcopN.dvd_of_dvd_mul_right
    rw [heq]
    exact dvd_mul_left _ _
  have hdv : v ^ N ∣ B := by
    apply hcopN.symm.dvd_of_dvd_mul_right
    rw [← heq]
    exact dvd_mul_left _ _
  have hA0 : 0 < A := by
    have : 0 < (A : ℝ) := hA ▸ pow_pos hx0 N
    exact_mod_cast this
  have hB0 : 0 < B := by
    have : 0 < (B : ℝ) := hB ▸ pow_pos hy0 N
    exact_mod_cast this
  have hule : (u : ℝ) ≤ x := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg u) hx0.le hN).mp
    rw [hA]
    exact_mod_cast Nat.le_of_dvd hA0 hdu
  have hvle : (v : ℝ) ≤ y := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg v) hy0.le hN).mp
    rw [hB]
    exact_mod_cast Nat.le_of_dvd hB0 hdv
  have hu2 : u < 2 := by exact_mod_cast hule.trans_lt hx2
  have hv2 : v < 2 := by exact_mod_cast hvle.trans_lt hy2
  have hu1 : u = 1 := by omega
  have hv1 : v = 1 := by omega
  simpa [hu1, hv1] using huv

set_option maxHeartbeats 2000000 in
private theorem small_integral {N : ℕ} (hN : N ≠ 0) {x : ℝ}
    (hx : SmallRad N x) : IsIntegral ℚ x := by
  obtain ⟨_, _, A, hA⟩ := hx
  refine ⟨X ^ N - C (A : ℚ), monic_X_pow_sub_C _ hN, ?_⟩
  simp [hA]

set_option maxHeartbeats 2000000 in
private theorem ratio_trace (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    {N : ℕ} (hN : N ≠ 0) (x y : K)
    (hx : SmallRad N (x : ℝ)) (hy : SmallRad N (y : ℝ)) :
    Algebra.trace ℚ K (x / y) = if x = y then (Module.finrank ℚ K : ℚ) else 0 := by
  classical
  by_cases hxy : x = y
  · have hyne : y ≠ 0 := by
      intro h
      have hh := hy.1
      change 0 < (y : ℝ) at hh
      simpa [h] using hh
    simp only [if_pos hxy, hxy, div_self hyne]
    simpa [nsmul_eq_mul] using
      (Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ))
  · rw [if_neg hxy]
    have hirr : ∀ r : ℚ, ((x / y : K) : ℝ) ≠ (r : ℝ) := by
      intro r hr
      apply hxy
      apply Subtype.ext
      exact small_ratio hN hx hy r hr
    have hp : 0 < ((x / y : K) : ℝ) := div_pos hx.1 hy.1
    obtain ⟨_, _, A, hA⟩ := hx
    obtain ⟨_, _, B, hB⟩ := hy
    apply pure_trace K (x / y) hp hN ((A : ℚ) / (B : ℚ)) _ hirr
    rw [IntermediateField.coe_div, div_pow, hA, hB]
    push_cast
    ring

-- Apply the trace to a divided four-term equality in a finite field.
set_option maxHeartbeats 2000000 in
private theorem small_difference {N : ℕ} (hN : N ≠ 0) {a b c d : ℝ}
    (ha : SmallRad N a) (hb : SmallRad N b) (hc : SmallRad N c) (hd : SmallRad N d)
    (hab : b < a) (hcd : d < c) (heq : a - b = c - d) : a = c ∧ b = d := by
  classical
  let T : Set ℝ := {a, b, c, d}
  have hT : T.Finite := by simp [T]
  letI := hT.fintype
  let K := IntermediateField.adjoin ℚ T
  letI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    intro z hz
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact small_integral hN ha
    · exact small_integral hN hb
    · exact small_integral hN hc
    · exact small_integral hN hd)
  let A : K := ⟨a, IntermediateField.subset_adjoin ℚ T (by simp [T])⟩
  let B : K := ⟨b, IntermediateField.subset_adjoin ℚ T (by simp [T])⟩
  let C' : K := ⟨c, IntermediateField.subset_adjoin ℚ T (by simp [T])⟩
  let D : K := ⟨d, IntermediateField.subset_adjoin ℚ T (by simp [T])⟩
  have heqK : A + D = B + C' := by
    apply Subtype.ext
    change a + d = b + c
    linarith
  have heqdiv : A / A + D / A = B / A + C' / A := by
    rw [← add_div, ← add_div, heqK]
  have ht := congrArg (fun z : K => Algebra.trace ℚ K z) heqdiv
  simp only [map_add] at ht
  have hBA : B ≠ A := by
    intro h
    have : b = a := congrArg (fun z : K => (z : ℝ)) h
    linarith
  have hAC : a = c := by
    by_contra h
    have hCA : C' ≠ A := by
      intro hh
      exact h ((congrArg (fun z : K => (z : ℝ)) hh).symm)
    rw [ratio_trace K hN A A ha ha, ratio_trace K hN D A hd ha,
      ratio_trace K hN B A hb ha, ratio_trace K hN C' A hc ha,
      if_pos rfl, if_neg hBA, if_neg hCA] at ht
    have hdeg : 0 < (Module.finrank ℚ K : ℚ) := by
      exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
    split at ht <;> linarith
  exact ⟨hAC, by linarith⟩

set_option maxHeartbeats 2000000 in
private theorem sum_range_bound (n : ℕ) (hn : 4 ≤ n) :
    (∑ i ∈ Finset.range (n + 1), i) < 2 ^ n ∧ n + 1 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

set_option maxHeartbeats 2000000 in
private theorem sigma_bounds (n : ℕ) (hn : 1 < n) (hp : ¬ n.Prime) :
    n + 1 < ArithmeticFunction.sigma 1 n ∧ ArithmeticFunction.sigma 1 n < 2 ^ n ∧
    n + 1 < 2 ^ n := by
  have hn0 : n ≠ 0 := by omega
  have h4 : 4 ≤ n := by
    by_contra! h
    interval_cases n <;> norm_num at hp
  obtain ⟨d, hd, hd1, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
  have hsub : ({1, d, n} : Finset ℕ) ⊆ n.divisors := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [Nat.mem_divisors, hn0, hd]
  have hlow := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun (i : ℕ) _ _ => Nat.zero_le i)
  have hdn' : d ≠ n := by omega
  have h1d : (1 : ℕ) ≠ d := by omega
  have h1n : (1 : ℕ) ≠ n := by omega
  have hlow' : 1 + d + n ≤ ∑ i ∈ n.divisors, i := by
    simpa [Finset.sum_insert, hdn', h1d, h1n, add_assoc] using hlow
  have hsub' : n.divisors ⊆ Finset.range (n + 1) := by
    intro z hz
    exact Finset.mem_range.mpr (by
      have hh := Nat.le_of_dvd (by omega : 0 < n) (Nat.mem_divisors.mp hz).1
      omega)
  have hupper := Finset.sum_le_sum_of_subset_of_nonneg hsub'
    (fun (i : ℕ) _ _ => Nat.zero_le i)
  have hbound := sum_range_bound n h4
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  omega

set_option maxHeartbeats 2000000 in
private theorem root_power (t n : ℕ) (hn : n ≠ 0) :
    ((t : ℝ) ^ (1 / (n : ℝ))) ^ n = (t : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  calc
    _ = ((t : ℝ) ^ (1 / (n : ℝ))) ^ (n : ℝ) := by rw [Real.rpow_natCast]
    _ = (t : ℝ) ^ ((1 / (n : ℝ)) * (n : ℝ)) := by
      rw [Real.rpow_mul (Nat.cast_nonneg t)]
    _ = (t : ℝ) := by rw [div_mul_cancel₀ _ hnR, Real.rpow_one]

set_option maxHeartbeats 2000000 in
private theorem root_small (t n k : ℕ) (hn : n ≠ 0) (ht : 0 < t)
    (ht2 : t < 2 ^ n) : SmallRad (n * k) ((t : ℝ) ^ (1 / (n : ℝ))) := by
  let x := (t : ℝ) ^ (1 / (n : ℝ))
  have hx : 0 < x := Real.rpow_pos_of_pos (by exact_mod_cast ht) _
  have hpow : x ^ n = (t : ℝ) := root_power t n hn
  refine ⟨hx, ?_, ⟨t ^ k, ?_⟩⟩
  · apply (pow_lt_pow_iff_left₀ hx.le (by norm_num : (0 : ℝ) ≤ 2) hn).mp
    rw [hpow]
    exact_mod_cast ht2
  · change x ^ (n * k) = ((t ^ k : ℕ) : ℝ)
    rw [pow_mul, hpow]
    push_cast <;> rfl

-- For a fixed x > 1 the mean of the first n powers of x increases strictly.
set_option maxHeartbeats 2000000 in
private theorem root_index_unique {x : ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hx : 1 < x) (hnp : x ^ n = (n : ℝ) + 1)
    (hmp : x ^ m = (m : ℝ) + 1) : n = m := by
  have geom : ∀ k : ℕ, (∑ i ∈ Finset.range k, x ^ i) * (x - 1) = x ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have inc : ∀ j k : ℕ, 0 < j → j < k → x ^ j = (j : ℝ) + 1 →
      x ^ k = (k : ℝ) + 1 → False := by
    intro j k hj hjk hjp hkp
    have hlt : (∑ i ∈ Finset.range j, x ^ i) < ∑ _i ∈ Finset.range j, x ^ j := by
      apply Finset.sum_lt_sum
      · intro i hi
        exact (pow_lt_pow_right₀ hx (Finset.mem_range.mp hi)).le
      · exact ⟨0, Finset.mem_range.mpr hj, pow_lt_pow_right₀ hx hj⟩
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hlt' : (j : ℝ) < (j : ℝ) * (x ^ j * (x - 1)) := by
      calc
        (j : ℝ) = (∑ i ∈ Finset.range j, x ^ i) * (x - 1) := by
          rw [geom, hjp] <;> ring
        _ < ((j : ℝ) * x ^ j) * (x - 1) :=
          mul_lt_mul_of_pos_right hlt (sub_pos.mpr hx)
        _ = _ := by ring
    have hbound : 1 < x ^ j * (x - 1) := by
      by_contra! h
      have hle := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      rw [mul_one] at hle
      exact (not_lt_of_ge hle) hlt'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    have hd : 0 < d := by omega
    have htail : (∑ _i ∈ Finset.range d, x ^ j) ≤ ∑ i ∈ Finset.range d, x ^ (j + i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_right₀ hx.le (by omega)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htail
    have hg := geom (j + d)
    rw [Finset.sum_range_add, add_mul, geom j, hjp, hkp] at hg
    push_cast at hg
    have htail_eq : (∑ i ∈ Finset.range d, x ^ (j + i)) * (x - 1) = (d : ℝ) := by
      linarith only [hg]
    have hle := mul_le_mul_of_nonneg_right htail (sub_nonneg.mpr hx.le)
    rw [htail_eq] at hle
    have hstrict := mul_lt_mul_of_pos_left hbound (Nat.cast_pos.mpr hd : (0 : ℝ) < d)
    rw [mul_one, ← mul_assoc] at hstrict
    exact (not_lt_of_ge hle) hstrict
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim (inc n m hn h hnp hmp)
  · exact h
  · exact False.elim (inc m n hm h hmp hnp)

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a234520.main := by
  classical
  intro n hn m hm heq
  change 1 < n ∧ ¬ n.Prime at hn
  change 1 < m ∧ ¬ m.Prime at hm
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hnB := sigma_bounds n hn.1 hn.2
  have hmB := sigma_bounds m hm.1 hm.2
  let a := ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) ^ (1 / (n : ℝ))
  let b := ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))
  let c := ((ArithmeticFunction.sigma 1 m : ℕ) : ℝ) ^ (1 / (m : ℝ))
  let d := ((m + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))
  have ha : SmallRad (n * m) a := root_small _ n m hn0 (by omega) hnB.2.1
  have hb : SmallRad (n * m) b := root_small _ n m hn0 (by omega) hnB.2.2
  have hc : SmallRad (n * m) c := by
    rw [Nat.mul_comm n m]
    exact root_small _ m n hm0 (by omega) hmB.2.1
  have hd : SmallRad (n * m) d := by
    rw [Nat.mul_comm n m]
    exact root_small _ m n hm0 (by omega) hmB.2.2
  have hab : b < a := by
    apply (pow_lt_pow_iff_left₀ hb.1.le ha.1.le hn0).mp
    change (((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ^ n <
      (((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) ^ (1 / (n : ℝ))) ^ n
    rw [root_power _ _ hn0, root_power _ _ hn0]
    exact_mod_cast hnB.1
  have hcd : d < c := by
    apply (pow_lt_pow_iff_left₀ hd.1.le hc.1.le hm0).mp
    change (((m + 1 : ℕ) : ℝ) ^ (1 / (m : ℝ))) ^ m <
      (((ArithmeticFunction.sigma 1 m : ℕ) : ℝ) ^ (1 / (m : ℝ))) ^ m
    rw [root_power _ _ hm0, root_power _ _ hm0]
    exact_mod_cast hmB.1
  have heq' : a - b = c - d := by
    simpa [OMA.S_oeis_a234520.beta, a, b, c, d, Nat.cast_add] using heq
  have hbd := (small_difference (mul_ne_zero hn0 hm0) ha hb hc hd hab hcd heq').2
  have hbn : b ^ n = (n : ℝ) + 1 := by
    dsimp [b]
    rw [root_power _ _ hn0]
    push_cast <;> rfl
  have hdm : d ^ m = (m : ℝ) + 1 := by
    dsimp [d]
    rw [root_power _ _ hm0]
    push_cast <;> rfl
  have hb1 : 1 < b := by
    apply (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1) hb.1.le hn0).mp
    rw [one_pow, hbn]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    linarith
  exact root_index_unique (by omega) (by omega) hb1 hbn (hbd.symm ▸ hdm)
