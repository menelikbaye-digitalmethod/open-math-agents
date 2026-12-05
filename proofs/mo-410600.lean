import OMAStatements.S_mo_410600

/-!
# mo-410600: `∏ (1 + x^3/n^3) = 1 / (Γ(1+x) Γ(1+ωx) Γ(1+ω²x))`

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/410600 (the factorisation
`1 + x^3/n^3 = (1 + x/n)(1 + ωx/n)(1 + ω²x/n)` is in the question itself, by Orges Leka).

Proof. With `ω = exp(2πi/3)` we have `ω^3 = 1` and `1 + ω + ω^2 = 0`, so each factor splits as
above. Euler's limit formula (`Complex.GammaSeq_tendsto_Gamma` in Mathlib) at `s = 1 + z` reads
`GammaSeq (1+z) n = n^z * (n/(n+1)) / ∏_{m=1}^{n+1} (1 + z/m)`. Multiplying the three instances
`z = x, ωx, ω²x`, the powers of `n` cancel because `x + ωx + ω²x = 0`, so the partial product
`P (n+1)` equals `(n/(n+1))^3` over the product of the three `GammaSeq`s. If the Gamma product is
nonzero this gives the limit. Otherwise some `1 + ω^j x` is `-m` for a natural `m`, hence
`x^3 = -(m+1)^3`, the factor `n = m+1` vanishes, and both sides are `0` (Mathlib has `0⁻¹ = 0`).
-/

open Filter Topology

namespace OMA.P410600

lemma w_cube : Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := by
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma w_ne_one : Complex.exp (2 * Real.pi * Complex.I / 3) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  have h3 : ((3 * n : ℤ) : ℂ) = 1 := by
    push_cast
    have h4 : (2 * (Real.pi : ℂ) * Complex.I) * (3 * n) = (2 * (Real.pi : ℂ) * Complex.I) * 1 := by
      linear_combination (-3 : ℂ) * hn
    exact mul_left_cancel₀ hpi h4
  have h5 : (3 * n : ℤ) = 1 := by exact_mod_cast h3
  omega

lemma w_sum (w : ℂ) (h3 : w ^ 3 = 1) (h1 : w ≠ 1) : 1 + w + w ^ 2 = 0 := by
  have h : (w - 1) * (1 + w + w ^ 2) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · exact h

lemma factor (x w m : ℂ) (h3 : w ^ 3 = 1) (hs : 1 + w + w ^ 2 = 0) :
    (1 + x / m) * (1 + w * x / m) * (1 + w ^ 2 * x / m) = 1 + x ^ 3 / m ^ 3 := by
  rw [← div_pow, mul_div_assoc, mul_div_assoc]
  linear_combination (x / m + w * (x / m) ^ 2) * hs + (x / m) ^ 3 * h3

lemma prod_shift (z : ℂ) (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + z + (j : ℂ)) =
      (N.factorial : ℂ) * ∏ m ∈ Finset.Icc 1 N, (1 + z / (m : ℂ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN : ((N : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero N
    rw [Finset.prod_range_succ, Finset.prod_Icc_succ_top (by omega), Nat.factorial_succ, ih]
    push_cast
    field_simp
    ring

lemma alg1 (a n f Q : ℂ) (hf : f ≠ 0) (hn : n + 1 ≠ 0) :
    n * a * f / ((n + 1) * f * Q) = a * (n / (n + 1)) / Q := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · field_simp

lemma gammaSeq_one_add (z : ℂ) (n : ℕ) (hn : n ≠ 0) :
    Complex.GammaSeq (1 + z) n =
      (n : ℂ) ^ z * ((n : ℂ) / ((n : ℂ) + 1)) / ∏ m ∈ Finset.Icc 1 (n + 1), (1 + z / (m : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [Complex.GammaSeq, prod_shift z (n + 1), Complex.cpow_add _ _ hn', Complex.cpow_one,
    Nat.factorial_succ]
  push_cast
  exact alg1 _ _ _ _ hf hn1

lemma alg2 (a b d c Qa Qb Qc : ℂ) (h : a * b * d = 1) (hc : c ≠ 0) :
    Qa * Qb * Qc = (a * c / Qa * (b * c / Qb) * (d * c / Qc))⁻¹ * c ^ 3 := by
  have h1 : a * c / Qa * (b * c / Qb) * (d * c / Qc) = c ^ 3 / (Qa * Qb * Qc) := by
    rw [div_mul_div_comm, div_mul_div_comm]
    congr 1
    linear_combination c ^ 3 * h
  rw [h1, inv_div, div_mul_cancel₀ _ (pow_ne_zero 3 hc)]

lemma key (x w : ℂ) (h3 : w ^ 3 = 1) (hs : 1 + w + w ^ 2 = 0) (n : ℕ) (hn : n ≠ 0) :
    ∏ m ∈ Finset.Icc 1 (n + 1), (1 + x ^ 3 / (m : ℂ) ^ 3) =
      (Complex.GammaSeq (1 + x) n * Complex.GammaSeq (1 + w * x) n *
        Complex.GammaSeq (1 + w ^ 2 * x) n)⁻¹ * ((n : ℂ) / ((n : ℂ) + 1)) ^ 3 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hP : ∏ m ∈ Finset.Icc 1 (n + 1), (1 + x ^ 3 / (m : ℂ) ^ 3) =
      (∏ m ∈ Finset.Icc 1 (n + 1), (1 + x / (m : ℂ))) *
      (∏ m ∈ Finset.Icc 1 (n + 1), (1 + w * x / (m : ℂ))) *
      (∏ m ∈ Finset.Icc 1 (n + 1), (1 + w ^ 2 * x / (m : ℂ))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun m _ => (factor x w m h3 hs).symm)
  have hpow : (n : ℂ) ^ x * (n : ℂ) ^ (w * x) * (n : ℂ) ^ (w ^ 2 * x) = 1 := by
    rw [← Complex.cpow_add _ _ hn', ← Complex.cpow_add _ _ hn']
    have h0 : x + w * x + w ^ 2 * x = 0 := by linear_combination x * hs
    rw [h0, Complex.cpow_zero]
  rw [hP, gammaSeq_one_add x n hn, gammaSeq_one_add (w * x) n hn,
    gammaSeq_one_add (w ^ 2 * x) n hn]
  exact alg2 _ _ _ _ _ _ _ hpow (div_ne_zero hn' hn1)

lemma gamma_zero (s : ℂ) (h : Complex.Gamma s = 0) : ∃ m : ℕ, s = -(m : ℂ) := by
  by_contra hc
  push_neg at hc
  exact Complex.Gamma_ne_zero hc h

lemma vanish (x u : ℂ) (m : ℕ) (hu : 1 + u = -(m : ℂ)) (hx : u ^ 3 = x ^ 3) (N : ℕ)
    (hN : m + 1 ≤ N) : ∏ n ∈ Finset.Icc 1 N, (1 + x ^ 3 / (n : ℂ) ^ 3) = 0 := by
  apply Finset.prod_eq_zero (i := m + 1) (Finset.mem_Icc.mpr ⟨by omega, hN⟩)
  have hne : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hu' : u = -((m : ℂ) + 1) := by linear_combination hu
  have h1 : x ^ 3 = -((m : ℂ) + 1) ^ 3 := by rw [← hx, hu']; ring
  rw [h1]
  push_cast
  rw [neg_div, div_self (pow_ne_zero 3 hne)]
  ring

theorem aux (x w : ℂ) (h3 : w ^ 3 = 1) (hs : 1 + w + w ^ 2 = 0) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, (1 + x ^ 3 / (n : ℂ) ^ 3)) atTop
      (𝓝 (Complex.Gamma (1 + x) * Complex.Gamma (1 + w * x) *
        Complex.Gamma (1 + w ^ 2 * x))⁻¹) := by
  by_cases hG : Complex.Gamma (1 + x) * Complex.Gamma (1 + w * x) *
      Complex.Gamma (1 + w ^ 2 * x) = 0
  · rw [hG, inv_zero]
    have hex : ∃ u : ℂ, ∃ m : ℕ, 1 + u = -(m : ℂ) ∧ u ^ 3 = x ^ 3 := by
      rcases mul_eq_zero.mp hG with h | h
      · rcases mul_eq_zero.mp h with h | h
        · obtain ⟨m, hm⟩ := gamma_zero _ h
          exact ⟨x, m, hm, rfl⟩
        · obtain ⟨m, hm⟩ := gamma_zero _ h
          exact ⟨w * x, m, hm, by linear_combination x ^ 3 * h3⟩
      · obtain ⟨m, hm⟩ := gamma_zero _ h
        exact ⟨w ^ 2 * x, m, hm, by linear_combination x ^ 3 * (w ^ 3 + 1) * h3⟩
    obtain ⟨u, m, hu, hx⟩ := hex
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with N hN
    exact (vanish x u m hu hx N hN).symm
  · have hT := ((Complex.GammaSeq_tendsto_Gamma (1 + x)).mul
      (Complex.GammaSeq_tendsto_Gamma (1 + w * x))).mul
      (Complex.GammaSeq_tendsto_Gamma (1 + w ^ 2 * x))
    have hinv := hT.inv₀ hG
    have hc : Tendsto (fun n : ℕ => ((n : ℂ) / ((n : ℂ) + 1)) ^ 3) atTop (𝓝 ((1 : ℂ) ^ 3)) :=
      (tendsto_natCast_div_add_atTop (1 : ℂ)).pow 3
    have hlim := hinv.mul hc
    rw [one_pow, mul_one] at hlim
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (key x w h3 hs n hn).symm

end OMA.P410600

theorem OMA.solution : type_of% @OMA.S_mo_410600.main := by
  intro x
  exact OMA.P410600.aux x _ OMA.P410600.w_cube
    (OMA.P410600.w_sum _ OMA.P410600.w_cube OMA.P410600.w_ne_one)
