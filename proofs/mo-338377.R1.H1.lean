import OMAReductions.R_mo_338377_R1

open Filter Topology

namespace Mo338377H1

private lemma primeCounting_div_tendsto_zero :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (Real.log 4 + 1) / Real.log x) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) hx.le
  · filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one,
      eventually_gt_atTop (0 : ℝ)] with x hbound hx
    apply (div_le_iff₀ hx).2
    calc
      _ ≤ (Real.log 4 + 1) * x / Real.log x := hbound
      _ = _ := by ring

private lemma nthPrime_ratio_tendsto_zero :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / Nat.nth Nat.Prime n) atTop (𝓝 0) := by
  have hp : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n))
      tendsto_id
  have hcast : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hcount (n : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  simpa only [Function.comp_def, Nat.floor_natCast, hcount] using
    primeCounting_div_tendsto_zero.comp hcast

private lemma twice_le_nthPrime_succ (n : ℕ) : 2 * n + 3 ≤ Nat.nth Nat.Prime (n + 1) := by
  have hodd {j : ℕ} (hj : 0 < j) : Nat.nth Nat.Prime j % 2 = 1 :=
    (Nat.prime_nth_prime j).eq_two_or_odd.resolve_left (by
      have h := Nat.add_two_le_nth_prime j
      omega)
  induction n with
  | zero => simp [Nat.nth_prime_one_eq_three]
  | succ n ih =>
    change 2 * (n + 1) + 3 ≤ Nat.nth Nat.Prime (n + 1 + 1)
    have hlt : Nat.nth Nat.Prime (n + 1) < Nat.nth Nat.Prime (n + 1 + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (n + 1))
    have h₁ : Nat.nth Nat.Prime (n + 1) % 2 = 1 := hodd (by omega)
    have h₂ : Nat.nth Nat.Prime (n + 1 + 1) % 2 = 1 := hodd (by omega)
    omega

private lemma nthPrime_ratio_mem (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) / Nat.nth Nat.Prime n ∈ Set.Icc (0 : ℝ) (2 / 3) := by
  have hp : 0 < (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  constructor
  · positivity
  · cases n with
    | zero => norm_num [Nat.nth_prime_zero_eq_two]
    | succ n =>
      apply (div_le_iff₀ hp).2
      have h : (2 : ℝ) * n + 3 ≤ (Nat.nth Nat.Prime (n + 1) : ℝ) := by
        exact_mod_cast twice_le_nthPrime_succ n
      push_cast
      linarith

private lemma quadratic_invariant {x a : ℝ} (hx : x ∈ Set.Icc (-1 / 4 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) (2 / 3)) : x ^ 2 - x + a ∈ Set.Icc (-1 / 4 : ℝ) 1 := by
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨ha₁, ha₂⟩ := ha
  constructor
  · nlinarith [sq_nonneg (x - 1 / 2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx₂) (show 0 ≤ x + 1 / 4 by linarith)]

private lemma quadratic_two_step {x : ℝ} (hx : x ∈ Set.Icc (-1 / 4 : ℝ) 1) :
    |(x ^ 2 - x) ^ 2 - (x ^ 2 - x)| ≤ |x| - |x| ^ 3 := by
  obtain ⟨hx₁, hx₂⟩ := hx
  have hb : x ^ 2 - x ≤ 5 / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx₂) (show 0 ≤ x + 1 / 4 by linarith)]
  have hc : 0 ≤ (1 - x) * (1 + x - x ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hx₂) (by linarith)
  rw [show (x ^ 2 - x) ^ 2 - (x ^ 2 - x) = x * ((1 - x) * (1 + x - x ^ 2)) by ring,
    abs_mul, abs_of_nonneg hc]
  have hd : (1 - x) * (1 + x - x ^ 2) ≤ 1 - x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx₂) (sq_nonneg x)]
  rw [show |x| ^ 3 = |x| * x ^ 2 by rw [pow_succ', sq_abs]]
  calc
    _ ≤ |x| * (1 - x ^ 2) := mul_le_mul_of_nonneg_left hd (abs_nonneg x)
    _ = _ := by ring


private lemma tendsto_zero_of_cubic_drift {u e : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) (h1 : ∀ n, u n ≤ 1)
    (he : Tendsto e atTop (𝓝 0)) (hstep : ∀ n, u (n + 2) ≤ u n - (u n) ^ 3 + e n) :
    Tendsto u atTop (𝓝 0) := by
  let L := limsup u atTop
  have hb : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall h1)
  have hL : L ≤ 0 := by
    by_contra! hpos
    let d := min (L / 4) ((L / 2) ^ 3 / 4)
    have hhalf : 0 < L / 2 := by positivity
    have hd : 0 < d := lt_min (by positivity) (by positivity)
    have hleft : d ≤ L / 4 := min_le_left _ _
    have hright : d ≤ (L / 2) ^ 3 / 4 := min_le_right _ _
    have huL : ∀ᶠ n in atTop, u n < L + d :=
      eventually_lt_of_limsup_lt (show L < L + d by linarith only [hd]) hb
    have heL : ∀ᶠ n in atTop, e n < d := (tendsto_order.1 he).2 d hd
    have htail : limsup (fun n => u (n + 2)) atTop ≤ L - d := by
      apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n => h0 (n + 2))
      filter_upwards [huL, heL] with n hn hen
      by_cases hs : u n < L / 2
      · linarith only [hs, hleft, hen, hstep n, pow_nonneg (h0 n) 3]
      · have hpow : (L / 2) ^ 3 ≤ (u n) ^ 3 :=
          pow_le_pow_left₀ hhalf.le (le_of_not_gt hs) 3
        linarith only [hn, hen, hstep n, hright, hpow, hd]
    rw [limsup_nat_add] at htail
    change L ≤ L - d at htail
    linarith only [htail, hd]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (h0 n), ?_⟩
  exact fun a ha => eventually_lt_of_limsup_lt (hL.trans_lt ha) hb

private lemma quadratic_lipschitz {x y : ℝ} (hx : x ∈ Set.Icc (-1 / 4 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 / 4 : ℝ) 1) :
    |(x ^ 2 - x) - (y ^ 2 - y)| ≤ 2 * |x - y| := by
  rw [show (x ^ 2 - x) - (y ^ 2 - y) = (x - y) * (x + y - 1) by ring, abs_mul, mul_comm 2]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
  · linarith only [hx.1, hy.1]
  · linarith only [hx.2, hy.2]

private lemma quadratic_orbit_tendsto_zero {u a : ℕ → ℝ} (hinit : u 0 ∈ Set.Icc (-1 / 4 : ℝ) 1)
    (hrec : ∀ n, u (n + 1) = u n ^ 2 - u n + a n)
    (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) (2 / 3)) (ha0 : Tendsto a atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hu (n : ℕ) : u n ∈ Set.Icc (-1 / 4 : ℝ) 1 := by
    induction n with
    | zero => exact hinit
    | succ n ih =>
      rw [hrec n]
      exact quadratic_invariant ih (ha n)
  have he : Tendsto (fun n : ℕ => 2 * a n + a (n + 1)) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul ha0).add
      (ha0.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_apply, mul_zero, add_zero] using h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_zero_of_cubic_drift (fun n => abs_nonneg _) (fun n => ?_) he (fun n => ?_)
  · exact abs_le.2 ⟨by linarith only [(hu n).1], (hu n).2⟩
  · let x := u (n + 1)
    let y := u n ^ 2 - u n
    have hy : y ∈ Set.Icc (-1 / 4 : ℝ) 1 := by
      simpa only [add_zero] using quadratic_invariant (hu n) (a := 0) (by constructor <;> norm_num)
    have habs : |x - y| = a n := by
      rw [show x - y = a n by dsimp [x, y]; rw [hrec n]; ring, abs_of_nonneg (ha n).1]
    have hdiff := quadratic_lipschitz (hu (n + 1)) hy
    change |(x ^ 2 - x) - (y ^ 2 - y)| ≤ 2 * |x - y| at hdiff
    rw [habs] at hdiff
    have htriangle := abs_add_le ((x ^ 2 - x) - (y ^ 2 - y)) (y ^ 2 - y)
    rw [sub_add_cancel] at htriangle
    have hnext := abs_add_le (x ^ 2 - x) (a (n + 1))
    have hEq : u (n + 2) = x ^ 2 - x + a (n + 1) := hrec (n + 1)
    rw [← hEq, abs_of_nonneg (ha (n + 1)).1] at hnext
    have hcubic : |y ^ 2 - y| ≤ |u n| - |u n| ^ 3 := quadratic_two_step (hu n)
    change |u (n + 2)| ≤ |u n| - |u n| ^ 3 + (2 * a n + a (n + 1))
    linarith only [hdiff, htriangle, hnext, hcubic]

end Mo338377H1

-- Step mo-338377.R1.H1: hypothesis H1 of reduction mo-338377.R1
-- Credit: @apullin

theorem OMA.solution : OMA.R_mo_338377_R1.H1 := by
  change Tendsto OMA.S_mo_338377.term atTop (𝓝 0)
  apply Mo338377H1.quadratic_orbit_tendsto_zero
    (a := fun n : ℕ => ((n + 1 : ℕ) : ℝ) / Nat.nth Nat.Prime n)
  · change (1 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) 1
    constructor <;> norm_num
  · intro n
    rfl
  · exact Mo338377H1.nthPrime_ratio_mem
  · exact Mo338377H1.nthPrime_ratio_tendsto_zero
