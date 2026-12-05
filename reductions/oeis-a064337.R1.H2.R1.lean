import OMAReductions.R_oeis_a064337_R1

-- Reduction oeis-a064337.R1.H2.R1 of the accumulated rounding error in A064337.
-- Credit: @Cameron-Lyons
-- Each rounding error fits into a distinct consecutive-prime gap. This reduces
-- the step to two classical estimates about ordinary primes alone.

namespace OMA.R_oeis_a064337_R1_H2_R1

open OMA.S_oeis_a064337 Filter Topology

/-- A fourth-power formulation of the mean-square gap bound with exponent 5/4.
Stadlmann, On the mean square gap between primes, Theorem 1 (arXiv:2212.10867),
gives exponent 1.23 plus any positive epsilon. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ,
    (∑ q ∈ (Finset.range N).filter Nat.Prime, (primeAtLeast (q + 1) - q)^2)^4
      ≤ C * N^5

/-- The classical upper bound of order n log n for the nth ordinary prime.
The shift makes the right side positive at index zero. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ,
    (primeAt i : ℝ) ≤ C * ((i : ℝ) + 2) * Real.log ((i : ℝ) + 2)

section PrimeGaps

private lemma round_prime_spec (n : ℕ) : n ≤ primeAtLeast n ∧ (primeAtLeast n).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes n)

private lemma round_prime_min {n p : ℕ} (h : n ≤ p) (hp : p.Prime) : primeAtLeast n ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes n) ⟨h,hp⟩

private lemma round_prime_index (i : ℕ) : i + 2 ≤ primeAt i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h := (round_prime_spec (primeAt i + 1)).1
    change i + 1 + 2 ≤ primeAtLeast (primeAt i + 1)
    omega

private lemma round_term_step (i : ℕ) : term i + primeAt i ≤ term (i+1) :=
  (round_prime_spec _).1

private lemma round_term_prime (i : ℕ) : (term i).Prime := by
  cases i with
  | zero => decide
  | succ i => exact (round_prime_spec _).2

private theorem term_quad (i : ℕ) : i^2 ≤ 2 * term i := by
  induction i with
  | zero => simp
  | succ i ih => nlinarith [round_prime_index i, round_term_step i]

private theorem term_sum_round (i : ℕ) :
    term i = 2 + (∑ j ∈ Finset.range i, primeAt j) +
      (∑ j ∈ Finset.range i, (term (j+1) - (term j + primeAt j))) := by
  induction i with
  | zero => simp [term]
  | succ i ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := round_term_step i
    omega

private theorem sum_sq_round (i : ℕ) :
    (∑ j ∈ Finset.range i, (term (j+1) - (term j + primeAt j)) ^ 2) ≤
      ∑ q ∈ (Finset.range (term i)).filter Nat.Prime, (primeAtLeast (q+1) - q)^2 := by
  classical
  induction i with
  | zero => simp
  | succ i ih =>
    let t := term (i+1)
    let q := Nat.findGreatest Nat.Prime (t-1)
    have hs : term i + primeAt i ≤ t := round_term_step i
    have hi := round_prime_index i
    have hlt : term i ≤ t-1 := by omega
    have hqp : q.Prime := Nat.findGreatest_spec hlt (round_term_prime i)
    have hqlo : term i ≤ q := Nat.le_findGreatest hlt (round_term_prime i)
    have hqhi : q < t := by
      have : q ≤ t-1 := Nat.findGreatest_le _
      omega
    have hnext : primeAtLeast (q+1) = t := by
      refine le_antisymm (round_prime_min (by omega) (round_term_prime (i+1))) ?_
      by_contra! h
      obtain ⟨h1,h2⟩ := round_prime_spec (q+1)
      have : primeAtLeast (q+1) ≤ q := Nat.le_findGreatest (by omega : primeAtLeast (q+1) ≤ t-1) h2
      omega
    have hthreshold : q < term i + primeAt i := by
      by_contra! h
      have : t ≤ q := round_prime_min h hqp
      omega
    have hsq : (term (i+1) - (term i + primeAt i))^2 ≤ (primeAtLeast (q+1) - q)^2 := by
      rw [hnext]
      apply Nat.pow_le_pow_left
      change t - (term i + primeAt i) ≤ t - q
      omega
    let P := (Finset.range (term i)).filter Nat.Prime
    have hn : q ∉ P := by simp [P, Nat.not_lt_of_ge hqlo]
    have hsub : insert q P ⊆ (Finset.range t).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqhi,hqp⟩
      · obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
        have hlt' : p < term i := Finset.mem_range.mp hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hprime⟩
    rw [Finset.sum_range_succ]
    calc
      _ ≤ (∑ p ∈ P, (primeAtLeast (p+1) - p)^2) + (primeAtLeast (q+1)-q)^2 :=
        Nat.add_le_add ih hsq
      _ = ∑ p ∈ insert q P, (primeAtLeast (p+1) - p)^2 := by rw [Finset.sum_insert hn, Nat.add_comm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private theorem eighth_power_rounding (i x e g C : ℕ)
    (hquad : i ^ 2 ≤ 2*x) (hcs : e ^ 2 ≤ i*g)
    (hmean : g ^ 4 ≤ C*x^5) : e ^ 8 ≤ (4*C)*x^7 := by
  calc
    e^8 = (e^2)^4 := by ring
    _ ≤ (i*g)^4 := Nat.pow_le_pow_left hcs _
    _ = (i^2)^2 * g^4 := by ring
    _ ≤ (2*x)^2 * (C*x^5) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hquad _) hmean
    _ = _ := by ring

private theorem tendsto_quadratic_lb (x : ℕ → ℕ) (h : ∀ i, i^2 ≤ 2*x i) :
    Tendsto (fun i => (x i : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2*b+1)] with i hi
  have hle := h i
  nlinarith [Nat.mul_self_le_mul_self hi]

private theorem rounding_cauchy (i : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range i, f j)^2 ≤ i * ∑ j ∈ Finset.range i, (f j)^2 := by
  simpa only [Finset.card_range, Nat.cast_id] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.range i) (f := f))

private theorem relative_rounding (X E : ℕ → ℝ)
    (hX : Tendsto X atTop atTop) (hE : ∀ i, 0 ≤ E i) (hX0 : ∀ i, 0 ≤ X i)
    (C : ℝ) (hbound : ∀ᶠ i in atTop, E i ^ 8 ≤ C * X i ^ 7) :
    Tendsto (fun i => (2 + E i) / X i) atTop (nhds 0) := by
  have hconst : Tendsto (fun i => C / X i) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hX
  have hr : Tendsto (fun i => E i / X i) atTop (nhds 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact Eventually.of_forall fun i => ha.trans_le (div_nonneg (hE i) (hX0 i))
    · have hsmall := (tendsto_order.1 hconst).2 (b ^ 8) (pow_pos hb 8)
      filter_upwards [hbound, hsmall, hX.eventually_gt_atTop 0] with i hi hbi hxi
      refine lt_of_pow_lt_pow_left₀ 8 hb.le (lt_of_le_of_lt ?_ hbi)
      calc
        (E i / X i) ^ 8 = E i ^ 8 / X i ^ 8 := div_pow _ _ _
        _ ≤ C * X i ^ 7 / X i ^ 8 := div_le_div_of_nonneg_right hi (by positivity)
        _ = C / X i := by field_simp
  have htwo : Tendsto (fun i => (2 : ℝ) / X i) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hX
  simpa only [add_div, zero_add] using htwo.add hr

private theorem mean_square_relative (h : H1) :
    Tendsto (fun i : ℕ =>
      ((term i : ℝ) - ∑ k ∈ Finset.range i, (primeAt k : ℝ)) / (term i : ℝ))
      atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := h
  let e (j : ℕ) := term (j + 1) - (term j + primeAt j)
  let E (i : ℕ) := ∑ j ∈ Finset.range i, e j
  let G (N : ℕ) := ∑ q ∈ (Finset.range N).filter Nat.Prime, (primeAtLeast (q + 1) - q)^2
  have bound (i : ℕ) : E i ^ 8 ≤ (4*C)*(term i)^7 := by
    have hcs : E i ^ 2 ≤ i * G (term i) :=
      (rounding_cauchy i e).trans (Nat.mul_le_mul_left i (sum_sq_round i))
    exact eighth_power_rounding i (term i) (E i) (G (term i)) C (term_quad i) hcs (hC _)
  have hg := relative_rounding (fun i => (term i : ℝ)) (fun i => (E i : ℝ))
    (tendsto_quadratic_lb term term_quad) (fun _ => Nat.cast_nonneg _)
    (fun _ => Nat.cast_nonneg _) ((4*C : ℕ) : ℝ)
    (Eventually.of_forall fun i => by exact_mod_cast bound i)
  refine hg.congr fun i => ?_
  have ht : (term i : ℝ) = 2 + (∑ j ∈ Finset.range i, (primeAt j : ℝ)) + (E i : ℝ) := by
    exact_mod_cast term_sum_round i
  congr 1
  linarith

private theorem rounding_limit
    (hg : Tendsto (fun i : ℕ => (((term i : ℝ) -
      (∑ k ∈ Finset.range i, (primeAt k : ℝ))) / (term i : ℝ))) atTop (𝓝 0))
    (hs : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, (primeAt i : ℝ) ≤
      C * ((i : ℝ) + 2) * Real.log ((i : ℝ) + 2)) : OMA.R_oeis_a064337_R1.H2 := by
  obtain ⟨C, hC, hp⟩ := hs
  let S (i : ℕ) : ℝ := ∑ k ∈ Finset.range i, (primeAt k : ℝ)
  let D (i : ℕ) : ℝ := 1 / 2 * ((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1)
  have hterm (i : ℕ) : 0 < (term i : ℝ) := by
    cases i with
    | zero => norm_num [term]
    | succ j =>
      exact_mod_cast (Nat.find_spec (Nat.exists_infinite_primes (term j + primeAt j))).2.pos
  have hnorm (i : ℕ) (hi : 1 ≤ i) : 0 < D i := by
    have hi' : 1 < (i : ℝ) + 1 := by exact_mod_cast (by omega : 1 < i + 1)
    have := Real.log_pos hi'
    dsimp [D]
    positivity
  have hsum (i : ℕ) : S i ≤ 2 * C * D i := by
    have hlog : 0 ≤ Real.log ((i : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg i (α := ℝ)])
    calc
      S i ≤ ∑ _k ∈ Finset.range i, C * ((i : ℝ) + 1) * Real.log ((i : ℝ) + 1) := by
        refine Finset.sum_le_sum fun k hk => (hp k).trans ?_
        have hk' : (k : ℝ) + 2 ≤ i + 1 := by
          exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k + 2 ≤ i + 1)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hk' hC)
          (Real.log_le_log (by positivity) hk') (Real.log_nonneg (by linarith [Nat.cast_nonneg k (α := ℝ)])) (by positivity)
      _ = (i : ℝ) * (C * ((i : ℝ) + 1) * Real.log ((i : ℝ) + 1)) := by simp
      _ ≤ ((i : ℝ) + 1) * (C * ((i : ℝ) + 1) * Real.log ((i : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * C * D i := by dsimp [D]; ring
  have hbound : ∀ᶠ i : ℕ in atTop, (term i : ℝ) / D i ≤ 4 * C := by
    have hh := hg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hh, eventually_ge_atTop 1] with i h hi
    change ((term i : ℝ) - S i) / (term i : ℝ) < 1 / 2 at h
    have h' := (div_lt_iff₀ (hterm i)).mp h
    apply (div_le_iff₀ (hnorm i hi)).mpr
    linarith [hsum i]
  have he : Tendsto (fun i => ((term i : ℝ) - S i) / D i) atTop (𝓝 0) := by
    have ht := hg.norm.mul_const (4 * C)
    simp only [norm_zero, zero_mul] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hbound, eventually_ge_atTop 1] with i h hi
    change ‖((term i : ℝ) - S i) / D i‖ ≤ ‖((term i : ℝ) - S i) / (term i : ℝ)‖ * (4 * C)
    calc
      _ = ‖((term i : ℝ) - S i) / (term i : ℝ)‖ * ((term i : ℝ) / D i) := by
        rw [← Real.norm_of_nonneg (div_nonneg (hterm i).le (hnorm i hi).le), ← norm_mul]
        congr 1
        field_simp [ne_of_gt (hterm i), ne_of_gt (hnorm i hi)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hprime : Tendsto (fun i => (primeAt i : ℝ) / D i) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (8 * C)
    rw [mul_zero] at ht
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [eventually_ge_atTop 1] with i hi
      exact div_nonneg (by positivity) (hnorm i hi).le
    · filter_upwards [eventually_ge_atTop 1] with i hi
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      have hd := hnorm i hi
      have hq : (i : ℝ) + 2 ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (i : ℝ)]
      have hl := Real.log_le_log (by positivity) hq
      rw [Real.log_pow] at hl
      have hl' : Real.log ((i : ℝ) + 2) ≤ 2 * Real.log ((i : ℝ) + 1) := by simpa using hl
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left
        (by linarith : (i : ℝ) + 2 ≤ 2 * ((i : ℝ) + 1)) hC) hl'
        (Real.log_nonneg (by linarith)) (by positivity)
      apply (div_le_iff₀ hd).mpr
      refine (hp i).trans (hm.trans_eq ?_)
      dsimp [D]
      field_simp
      ring
  have h := he.sub hprime
  rw [sub_zero] at h
  apply h.congr
  intro i
  change ((term i : ℝ) - S i) / D i - (primeAt i : ℝ) / D i =
    ((term i : ℝ) - S (i + 1)) / D i
  simp only [S, Finset.sum_range_succ]
  ring

end PrimeGaps

theorem main : H1 → H2 → OMA.R_oeis_a064337_R1.H2 :=
  fun hg hp => rounding_limit (mean_square_relative hg) hp

end OMA.R_oeis_a064337_R1_H2_R1
