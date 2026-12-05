import OMAStatements.S_oeis_a301421

-- Problem: A301421: Sums of positive coefficients of generalized Chebyshev polynomials of the first
--   kind, for a family of 6 data; conjectured g.f. (1 - x(1+x)^5) / ((1-x)(2-(1+x)^6)).
-- Upstream: statements/oeis-a301421.lean (declaration OMA.S_oeis_a301421.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Prior work. The m = 5 sibling (A301420) was proved in Lean by the Omega Institute's trureturing
-- (the-omega-institute/trureturing, D5/S3/Combinatorics/PowerSeries/PositiveNewtonSums.lean), with
-- m = 5 hardcoded. The method used here is theirs: split the positive part as (sum |c| + sum c)/2
-- and identify the signed and the unsigned coefficient sums through the logarithmic derivative of
-- 1 - sum_i C(m,i) (+-t)^i. The cases m = 6, 7 are not proved there. The Lean development below
-- is written independently for a general number m of data (no code is taken from that file) and
-- replaces the formal logarithm by a finite geometric sum.
--
-- Proof sketch. For weights w_1..w_m put p = sum_i w_i X^i and, for a multiplicity vector mu of
-- weight k and count r, term(mu) = (k/r) * multinomial(mu) * prod w_i^(mu_i). By the multinomial
-- theorem sum_mu term(mu) = sum_{r=1..k} (k/r) [X^k] p^r. Since X (p^r)' = r X p' p^(r-1) this is
-- [X^k] X p' (1 + p + ... + p^(k-1)), which is [X^k] G for any G with G (1 - p) = X p', because
-- G p^k is divisible by X^(k+1). The coefficient b(mu) equals term(mu)/m for the weights
-- w_i = (-1)^(i+1) C(m,i), and |b(mu)| equals term(mu)/m for w_i = C(m,i). There
-- p = 1 - (1-X)^m resp. p = (1+X)^m - 1, so G = m X/(1-X) resp. G = m X (1+X)^(m-1)/(2-(1+X)^m).
-- Hence 2 m a(k) = [X^k] (m X/(1-X) + m X (1+X)^(m-1)/(2-(1+X)^m)), which is the claim.

namespace OMA.P301421
open OMA.S_oeis_a301421 PowerSeries Finset

/-- The series `sum_i w_i X^(i+1)`. -/
noncomputable def P {m : ℕ} (w : Fin m → ℚ) : ℚ⟦X⟧ := ∑ i : Fin m, C (w i) * X ^ (i.val + 1)

/-- The weighted multinomial term attached to a multiplicity vector. -/
def term {m : ℕ} (k : ℕ) (w : Fin m → ℚ) (μ : Fin m → ℕ) : ℚ :=
  (k : ℚ) / (count μ : ℚ) * (Nat.multinomial univ μ : ℚ) * ∏ i, w i ^ μ i

theorem constantCoeff_P {m : ℕ} (w : Fin m → ℚ) : constantCoeff (P w) = 0 := by
  rw [P, map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [map_mul, map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero _), mul_zero]

theorem coeff_P_pow {m : ℕ} (w : Fin m → ℚ) (r k : ℕ) :
    coeff k (P w ^ r) =
      ∑ μ ∈ (piAntidiag (univ : Finset (Fin m)) r).filter (fun μ => weight μ = k),
        (Nat.multinomial univ μ : ℚ) * ∏ i, w i ^ μ i := by
  have key : ∀ μ : Fin m → ℕ, (∏ i, (C (w i) * X ^ (i.val + 1) : ℚ⟦X⟧) ^ μ i) =
      C (∏ i, w i ^ μ i) * X ^ weight μ := by
    intro μ
    simp only [mul_pow, ← pow_mul, prod_mul_distrib, prod_pow_eq_pow_sum, weight, map_prod,
      map_pow]
  rw [P, Finset.sum_pow_eq_sum_piAntidiag, map_sum, sum_filter]
  refine sum_congr rfl fun μ _ => ?_
  rw [key, ← map_natCast (C : ℚ →+* ℚ⟦X⟧), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
  by_cases h : weight μ = k
  · simp [h]
  · have h' : ¬ k = weight μ := fun e => h e.symm
    simp [h, h']

theorem count_le_weight {m : ℕ} (μ : Fin m → ℕ) : count μ ≤ weight μ :=
  sum_le_sum fun _ _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem le_weight {m : ℕ} (μ : Fin m → ℕ) (i : Fin m) : μ i ≤ weight μ :=
  le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (single_le_sum (f := fun i => (i.val + 1) * μ i) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem sum_monomials {m : ℕ} (k : ℕ) (f : (Fin m → ℕ) → ℚ) :
    ∑ μ ∈ monomials m k, f μ =
      ∑ r ∈ range (k + 1),
        ∑ μ ∈ (piAntidiag (univ : Finset (Fin m)) r).filter (fun μ => weight μ = k), f μ := by
  have hmaps : ∀ μ ∈ monomials m k, count μ ∈ range (k + 1) := by
    intro μ hμ
    have h := (mem_filter.mp hμ).2
    have := count_le_weight μ
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun r _ => sum_congr ?_ fun _ _ => rfl
  ext μ
  constructor
  · intro h
    obtain ⟨h1, hr⟩ := mem_filter.mp h
    have h2 := (mem_filter.mp h1).2
    exact mem_filter.mpr ⟨mem_piAntidiag.mpr ⟨hr, fun i _ => mem_univ i⟩, h2⟩
  · intro h
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    have hr := (mem_piAntidiag.mp h1).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_, h2⟩, hr⟩
    have := le_weight μ i
    omega

theorem sum_term {m : ℕ} (k : ℕ) (w : Fin m → ℚ) :
    ∑ μ ∈ monomials m k, term k w μ =
      ∑ r ∈ range (k + 1), (k : ℚ) / (r : ℚ) * coeff k (P w ^ r) := by
  rw [sum_monomials]
  refine sum_congr rfl fun r _ => ?_
  rw [coeff_P_pow, mul_sum]
  refine sum_congr rfl fun μ hμ => ?_
  have hr : count μ = r := (mem_piAntidiag.mp (mem_filter.mp hμ).1).1
  rw [term, hr, mul_assoc]

theorem X_mul_derivative_pow (p : ℚ⟦X⟧) (r : ℕ) :
    X * derivative ℚ (p ^ (r + 1)) = C ((r : ℚ) + 1) * (X * derivative ℚ p * p ^ r) := by
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_add, map_natCast,
    map_one, Nat.cast_add, Nat.cast_one]
  ring

theorem coeff_X_mul_derivative (f : ℚ⟦X⟧) (k : ℕ) :
    coeff k (X * derivative ℚ f) = (k : ℚ) * coeff k f := by
  cases k with
  | zero => simp
  | succ j => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one, mul_comm]

/-- The coefficient extraction: if `G * (1 - p) = X * p'` then `[X^k] G = sum_r (k/r) [X^k] p^r`. -/
theorem coeff_of_mul_one_sub (p G : ℚ⟦X⟧) (hp : constantCoeff p = 0)
    (hG : G * (1 - p) = X * derivative ℚ p) (k : ℕ) :
    ∑ r ∈ range (k + 1), (k : ℚ) / (r : ℚ) * coeff k (p ^ r) = coeff k G := by
  have step : ∀ r : ℕ, (k : ℚ) / ((r + 1 : ℕ) : ℚ) * coeff k (p ^ (r + 1)) =
      coeff k (X * derivative ℚ p * p ^ r) := by
    intro r
    have h1 := congrArg (coeff k) (X_mul_derivative_pow p r)
    rw [coeff_X_mul_derivative, coeff_C_mul] at h1
    have h2 : ((r : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div, h1]
    field_simp
  have hG0 : constantCoeff G = 0 := by
    have h := congrArg constantCoeff hG
    simpa [hp] using h
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr hG0
  obtain ⟨q, rfl⟩ := X_dvd_iff.mpr hp
  have hdvd : (X : ℚ⟦X⟧) ^ (k + 1) ∣ X * g * (X * q) ^ k := ⟨g * q ^ k, by ring⟩
  have hzero : coeff k (X * g * (X * q) ^ k) = 0 := X_pow_dvd_iff.mp hdvd k (Nat.lt_succ_self k)
  rw [sum_range_succ', Nat.cast_zero, div_zero, zero_mul, add_zero, sum_congr rfl fun r _ => step r,
    ← map_sum, ← mul_sum, ← hG, mul_assoc, mul_neg_geom_sum, mul_sub, mul_one, map_sub, hzero,
    sub_zero]

/-- The unsigned weights `C(m, i+1)`. -/
def wu (m : ℕ) (i : Fin m) : ℚ := (m.choose (i.val + 1) : ℚ)

/-- The signed weights `(-1)^i C(m, i+1)`. -/
def ws (m : ℕ) (i : Fin m) : ℚ := (-1) ^ i.val * (m.choose (i.val + 1) : ℚ)

theorem P_wu (m : ℕ) : P (wu m) = (1 + X) ^ m - 1 := by
  rw [P, add_comm, add_pow, sum_range_succ',
    ← Fin.sum_univ_eq_sum_range (fun j => (X : ℚ⟦X⟧) ^ (j + 1) * 1 ^ (m - (j + 1)) *
      ((m.choose (j + 1) : ℕ) : ℚ⟦X⟧)) m]
  simp only [wu, one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right,
    map_natCast]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem P_ws (m : ℕ) : P (ws m) = 1 - (1 - X) ^ m := by
  rw [P, sub_eq_neg_add 1 X, add_pow, sum_range_succ',
    ← Fin.sum_univ_eq_sum_range (fun j => (-X : ℚ⟦X⟧) ^ (j + 1) * 1 ^ (m - (j + 1)) *
      ((m.choose (j + 1) : ℕ) : ℚ⟦X⟧)) m]
  simp only [ws, one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, map_mul, map_pow,
    map_neg, map_one, map_natCast, sub_add_cancel_right, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [neg_pow X, pow_succ (-1 : ℚ⟦X⟧)]
  ring

theorem factorial_ratio {m : ℕ} (μ : Fin m → ℕ) (h : 0 < count μ) :
    ((count μ - 1).factorial : ℚ) / ∏ i, ((μ i).factorial : ℚ) =
      (Nat.multinomial univ μ : ℚ) / (count μ : ℚ) := by
  have hspec : (∏ i, ((μ i).factorial : ℚ)) * (Nat.multinomial univ μ : ℚ) =
      ((count μ).factorial : ℚ) := by
    have h0 : (∏ i, (μ i).factorial) * Nat.multinomial univ μ = (count μ).factorial :=
      Nat.multinomial_spec (univ : Finset (Fin m)) μ
    have h1 := congrArg (Nat.cast : ℕ → ℚ) h0
    push_cast at h1
    exact h1
  have hne : (∏ i, ((μ i).factorial : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  obtain ⟨c, hc⟩ : ∃ c, count μ = c + 1 := ⟨count μ - 1, by omega⟩
  rw [hc] at hspec ⊢
  rw [Nat.factorial_succ, Nat.cast_mul] at hspec
  have hc' : ((c + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c)
  rw [Nat.add_sub_cancel, div_eq_div_iff hne hc']
  linear_combination -hspec

theorem sign_prod {m : ℕ} (k : ℕ) (μ : Fin m → ℕ) (h : weight μ = k) :
    (-1 : ℚ) ^ (k + count μ) * ∏ i, wu m i ^ μ i = ∏ i, ws m i ^ μ i := by
  have hw : k + count μ = ∑ i : Fin m, i.val * μ i + 2 * count μ := by
    have e : weight μ = ∑ i : Fin m, i.val * μ i + count μ := by
      unfold weight count
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    omega
  simp only [ws, wu, mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum]
  rw [hw, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem term_wu_nonneg {m : ℕ} (k : ℕ) (μ : Fin m → ℕ) : 0 ≤ term k (wu m) μ := by
  unfold term wu
  positivity

theorem meanCoeff_eq {m : ℕ} (k : ℕ) (μ : Fin m → ℕ) (hk : 0 < k) (h : weight μ = k) :
    meanCoeff m k μ = term k (ws m) μ / (m : ℚ) ∧
      |meanCoeff m k μ| = term k (wu m) μ / (m : ℚ) := by
  have hpos : 0 < count μ := by
    rcases Nat.eq_zero_or_pos (count μ) with h0 | h0
    · exfalso
      have hz : ∀ i, μ i = 0 := fun i => by
        have := (sum_eq_zero_iff.mp h0) i (mem_univ i)
        exact this
      have : weight μ = 0 := sum_eq_zero fun i _ => by rw [hz i, mul_zero]
      omega
    · exact h0
  have hs := sign_prod k μ h
  have e1 : meanCoeff m k μ = (-1) ^ (k + count μ) * (term k (wu m) μ / (m : ℚ)) := by
    rw [meanCoeff, factorial_ratio μ hpos, term]
    simp only [wu]
    ring
  refine ⟨?_, ?_⟩
  · rw [meanCoeff, factorial_ratio μ hpos, term, ← hs]
    simp only [wu]
    ring
  · have hnn : 0 ≤ term k (wu m) μ / (m : ℚ) := div_nonneg (term_wu_nonneg k μ) (Nat.cast_nonneg m)
    rw [e1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn]

theorem two_mul_a {m : ℕ} (k : ℕ) (hk : 0 < k) :
    2 * (m : ℚ) * a m k * (m : ℚ) = (m : ℚ) *
      (∑ μ ∈ monomials m k, term k (ws m) μ + ∑ μ ∈ monomials m k, term k (wu m) μ) := by
  have hterm : ∀ μ ∈ monomials m k,
      (if 0 < meanCoeff m k μ then meanCoeff m k μ else 0) =
        (term k (ws m) μ / (m : ℚ) + term k (wu m) μ / (m : ℚ)) / 2 := by
    intro μ hμ
    obtain ⟨e1, e2⟩ := meanCoeff_eq k μ hk (mem_filter.mp hμ).2
    rw [← e1, ← e2]
    split_ifs with hp
    · rw [abs_of_pos hp]
      ring
    · rw [abs_of_nonpos (not_lt.mp hp)]
      ring
  rw [a, sum_filter, sum_congr rfl hterm, ← sum_add_distrib, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun μ _ => ?_
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

/-- The general theorem: for `M + 1` data, the series `sum_n a(n+1) X^n` times
`(1 - X) (2 - (1+X)^(M+1))` is `1 - X (1+X)^M`. -/
theorem general (M : ℕ) :
    (PowerSeries.mk (fun n => a (M + 1) (n + 1)) : ℚ⟦X⟧) * ((1 - X) * (2 - (1 + X) ^ (M + 1))) =
      1 - X * (1 + X) ^ M := by
  set c : ℚ⟦X⟧ := C ((M : ℚ) + 1) with hc
  set D : ℚ⟦X⟧ := 2 - (1 + X) ^ (M + 1) with hD
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => a (M + 1) (n + 1)) with hA
  have hD0 : constantCoeff D ≠ 0 := by
    rw [hD, map_sub, map_pow, map_add, map_one, constantCoeff_X, map_ofNat]
    norm_num
  have h10 : constantCoeff (1 - X : ℚ⟦X⟧) ≠ 0 := by simp
  set Gs : ℚ⟦X⟧ := c * (1 - X)⁻¹ with hGs
  set Gu : ℚ⟦X⟧ := c * (1 + X) ^ M * D⁻¹ with hGu
  have hs : Gs * (1 - X) = c := by
    rw [hGs, mul_assoc, PowerSeries.inv_mul_cancel _ h10, mul_one]
  have hu : Gu * D = c * (1 + X) ^ M := by
    rw [hGu, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]
  have dws : derivative ℚ (P (ws (M + 1))) = c * (1 - X) ^ M := by
    rw [P_ws, map_sub, Derivation.leibniz_pow, map_sub, derivative_one, derivative_X,
      Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, hc, map_add, map_natCast, map_one,
      Nat.cast_add, Nat.cast_one]
    ring
  have dwu : derivative ℚ (P (wu (M + 1))) = c * (1 + X) ^ M := by
    rw [P_wu, map_sub, Derivation.leibniz_pow, map_add, derivative_one, derivative_X,
      Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, hc, map_add, map_natCast, map_one,
      Nat.cast_add, Nat.cast_one]
    ring
  have es : (X * Gs) * (1 - P (ws (M + 1))) = X * derivative ℚ (P (ws (M + 1))) := by
    rw [dws, P_ws]
    linear_combination X * (1 - X) ^ M * hs
  have eu : (X * Gu) * (1 - P (wu (M + 1))) = X * derivative ℚ (P (wu (M + 1))) := by
    rw [dwu, P_wu]
    linear_combination X * hu
  have hXA : 2 * c * (X * A) * c = c * (X * Gs + X * Gu) := by
    ext n
    have h2 : (2 : ℚ⟦X⟧) * c = C (2 * ((M : ℚ) + 1)) := by
      rw [hc, map_mul, map_ofNat]
    rw [h2, hc, mul_assoc, mul_comm (X * A), ← mul_assoc, ← map_mul, coeff_C_mul, coeff_C_mul,
      map_add]
    cases n with
    | zero => simp
    | succ j =>
      rw [← coeff_of_mul_one_sub _ _ (constantCoeff_P _) es (j + 1),
        ← coeff_of_mul_one_sub _ _ (constantCoeff_P _) eu (j + 1), ← sum_term, ← sum_term,
        coeff_succ_X_mul, hA, coeff_mk]
      have := two_mul_a (m := M + 1) (j + 1) (Nat.succ_pos j)
      rw [Nat.cast_add, Nat.cast_one] at this
      linear_combination this
  have hc0 : c ≠ 0 := by
    rw [hc]
    intro h
    have h' := C_injective (h.trans (map_zero C).symm)
    have : (0 : ℚ) < (M : ℚ) + 1 := by positivity
    exact absurd h' (ne_of_gt this)
  have h2ne : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' : (C (2 : ℚ) : ℚ⟦X⟧) = C 0 := by
      rw [map_ofNat, map_zero]
      exact h
    exact two_ne_zero (C_injective h')
  have hne : 2 * c * X * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h2ne hc0) X_ne_zero) hc0
  apply mul_left_cancel₀ hne
  linear_combination (1 - X) * D * hXA + c * X * D * hs + c * X * (1 - X) * hu

end OMA.P301421

theorem OMA.solution : type_of% @OMA.S_oeis_a301421.main := by
  refine ⟨?_, by ring⟩
  have h := OMA.P301421.general 5
  norm_num at h
  linear_combination h
