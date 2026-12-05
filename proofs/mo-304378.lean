import OMAStatements.S_mo_304378
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Complex.BigOperators

/-!
# Disproof of mo-304378 via a single integral of the imaginary part

Integrating `Im(∑_{p ≤ x} exp(2πi x / p)) = ∑_{p ≤ x} sin(2π x / p)` once over `[0, t]` yields
`∑_{p ≤ t} (p / 2π) * (1 - cos(2π t / p))`, where every summand is nonnegative. For primes
`p ∈ (16t/25, 4t/5]`, we have `2π t / p - 2π ∈ [π/2, 9π/8] ⊆ [π/2, 3π/2]`, so
`cos(2π t / p) ≤ 0` and `1 - cos(2π t / p) ≥ 1`. Using the exact geometric ratio `r = 5/4`,
Euler's divergence `∑ 1/p = ∞` implies `(16t/25, 4t/5]` frequently contains at least `π(t)/10`
primes, giving a lower bound `≫ π(t) * t` contradicting the `o(π(t) * t)` upper bound.
-/

open Filter Set MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_304378

private noncomputable def primesAt (x : ℝ) : Finset ℕ := Nat.primesLE ⌊x⌋₊

private noncomputable def primeCount (x : ℝ) : ℝ := (primesAt x).card

private lemma mem_primesAt {x : ℝ} {p : ℕ} : p ∈ primesAt x ↔ (p : ℝ) ≤ x ∧ p.Prime := by
  rw [primesAt, Nat.mem_primesLE]
  exact ⟨fun ⟨h, hp⟩ => ⟨(Nat.le_floor_iff' hp.ne_zero).mp h, hp⟩,
    fun ⟨h, hp⟩ => ⟨(Nat.le_floor_iff' hp.ne_zero).mpr h, hp⟩⟩

private lemma primesAt_mono : Monotone primesAt := fun _ _ h _ hp =>
  mem_primesAt.mpr ⟨(mem_primesAt.mp hp).1.trans h, (mem_primesAt.mp hp).2⟩

private lemma primeCount_mono : Monotone primeCount := fun _ _ h =>
  Nat.cast_le.mpr (Finset.card_le_card (primesAt_mono h))

private lemma primeCount_pos {x : ℝ} (hx : 2 ≤ x) : 0 < primeCount x :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨2, mem_primesAt.mpr ⟨by simpa using hx, Nat.prime_two⟩⟩)

private lemma card_prime_diff {s t : ℝ} (h : s ≤ t) :
    ((primesAt t \ primesAt s).card : ℝ) = primeCount t - primeCount s := by
  have hcard : ((primesAt t \ primesAt s).card : ℝ) + primeCount s = primeCount t := by
    unfold primeCount
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (primesAt_mono h)
  linarith

private lemma integral_cutoff_sin {p t : ℝ} (hp : 0 < p) (hpt : p ≤ t) :
    IntervalIntegrable (fun x => if p ≤ x then Real.sin (2 * Real.pi * x / p) else 0) volume 0 t ∧
    ∫ x in (0 : ℝ)..t, (if p ≤ x then Real.sin (2 * Real.pi * x / p) else 0) =
      (p / (2 * Real.pi)) * (1 - Real.cos (2 * Real.pi * t / p)) := by
  have hL_eq : EqOn (fun x => if p ≤ x then Real.sin (2 * Real.pi * x / p) else 0)
      (fun _ => (0 : ℝ)) (Ioo 0 p) := fun _ hx => if_neg hx.2.not_ge
  have hR_eq : EqOn (fun x => if p ≤ x then Real.sin (2 * Real.pi * x / p) else 0)
      (fun x => Real.sin (2 * Real.pi * x / p)) (uIcc p t) := fun _ hx =>
    if_pos (Set.uIcc_of_le hpt ▸ hx).1
  have hL_int : IntervalIntegrable (fun x => if p ≤ x then Real.sin (2 * Real.pi * x / p) else 0)
      volume 0 p :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo (by rw [Set.uIoo_of_le hp.le]; exact hL_eq.symm)
  have hc : Continuous (fun x => Real.sin (2 * Real.pi * x / p)) := by fun_prop
  have hR_int : IntervalIntegrable (fun x => if p ≤ x then Real.sin (2 * Real.pi * x / p) else 0)
      volume p t :=
    (hc.intervalIntegrable p t).congr fun _ hx => (hR_eq (Set.uIoc_subset_uIcc hx)).symm
  refine ⟨hL_int.trans hR_int, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hL_int hR_int,
    intervalIntegral.integral_congr_Ioo_of_le hp.le hL_eq, intervalIntegral.integral_zero,
    zero_add, intervalIntegral.integral_congr hR_eq]
  have hderiv : ∀ x ∈ uIcc p t,
      HasDerivAt (fun y => -(p / (2 * Real.pi)) * Real.cos (2 * Real.pi * y / p))
        (Real.sin (2 * Real.pi * x / p)) x := fun x _ => by
    refine ((((hasDerivAt_id' x).const_mul (2 * Real.pi)).div_const p).cos.const_mul
      (-(p / (2 * Real.pi)))).congr_deriv ?_
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hp.ne', hpi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable p t),
    mul_div_cancel_right₀ _ hp.ne', Real.cos_two_pi]
  ring

private lemma frequently_prime_block :
    ∃ᶠ t : ℝ in atTop, primeCount t / 10 ≤
      ((primesAt (4 * t / 5) \ primesAt (16 * t / 25)).card : ℝ) := by
  change ¬ (∀ᶠ t : ℝ in atTop, ¬ primeCount t / 10 ≤
    ((primesAt (4 * t / 5) \ primesAt (16 * t / 25)).card : ℝ))
  intro hbad
  let r : ℝ := 5 / 4
  have hr : (1 : ℝ) < r := by norm_num [r]
  have hr_tendsto : Tendsto (fun n : ℕ => r ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr_tendsto.eventually hbad)
  let d (n : ℕ) : ℝ := primeCount (r ^ n) / r ^ n
  have hd_nn (n : ℕ) : 0 ≤ d n := by unfold d primeCount; positivity
  have hd_le (n : ℕ) : d n ≤ 2 := by
    have hcard : primeCount (r ^ n) ≤ (⌊r ^ n⌋₊ : ℝ) + 1 := by
      unfold primeCount
      exact_mod_cast (Finset.card_le_card fun p hp =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_primesAt.mp hp).1))).trans_eq
          (Finset.card_range _)
    exact (div_le_iff₀ (by positivity)).mpr
      (by linarith [Nat.floor_le (show (0 : ℝ) ≤ r ^ n by positivity), one_le_pow₀ hr.le (n := n)])
  have hdiff_eq (n : ℕ) : r * d (n + 1) - d n =
      (primeCount (r ^ (n + 1)) - primeCount (r ^ n)) / r ^ n := by
    unfold d; rw [pow_succ]; field_simp [(show (0 : ℝ) < r ^ n by positivity).ne']
  have hstep (n : ℕ) (hn : N ≤ n) : r * d (n + 1) - d n ≤ (5 / 32 : ℝ) * d (n + 2) := by
    have ht := lt_of_not_ge (hN (n + 2) (by omega))
    have h1 : 4 * r ^ (n + 2) / 5 = r ^ (n + 1) := by rw [pow_succ]; dsimp [r]; ring
    have h2 : 16 * r ^ (n + 2) / 25 = r ^ n := by rw [pow_succ, pow_succ]; dsimp [r]; ring
    rw [h1, h2, card_prime_diff (pow_le_pow_right₀ hr.le (Nat.le_succ n))] at ht
    rw [hdiff_eq]
    calc (primeCount (r ^ (n + 1)) - primeCount (r ^ n)) / r ^ n
        ≤ (primeCount (r ^ (n + 2)) / 10) / r ^ n :=
          div_le_div_of_nonneg_right ht.le (by positivity)
      _ = (5 / 32 : ℝ) * d (n + 2) := by
          unfold d; rw [pow_succ, pow_succ]; dsimp [r]; ring
  have hrecip (m : ℕ) : ∑ p ∈ primesAt (r ^ m), (1 : ℝ) / p ≤
      ∑ i ∈ Finset.range m, (r * d (i + 1) - d i) := by
    induction m with
    | zero =>
      have hempty : primesAt 1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
        have h1 : (p : ℝ) ≤ 1 := (mem_primesAt.mp hp).1
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesAt.mp hp).2.two_le
        linarith
      simp [hempty]
    | succ m ih =>
      have hmono := pow_le_pow_right₀ hr.le (Nat.le_succ m)
      have hblk : ∑ p ∈ primesAt (r ^ (m + 1)) \ primesAt (r ^ m), (1 : ℝ) / p ≤
          r * d (m + 1) - d m := by
        rw [hdiff_eq, ← card_prime_diff hmono, ← mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity) (by
          by_contra! hlt
          exact (Finset.mem_sdiff.mp hp).2
            (mem_primesAt.mpr ⟨hlt.le, (mem_primesAt.mp (Finset.mem_sdiff.mp hp).1).2⟩))
      rw [Finset.sum_range_succ, ← Finset.sum_sdiff (primesAt_mono hmono)]
      exact (add_le_add hblk ih).trans_eq (add_comm _ _)
  have hshift (f : ℕ → ℝ) (k : ℕ) :
      ∑ i ∈ Finset.range k, f (i + 1) = (∑ i ∈ Finset.range k, f i) + f k - f 0 := by
    linarith [(Finset.sum_range_succ f k).symm.trans (Finset.sum_range_succ' f k)]
  have htail (k : ℕ) : ∑ i ∈ Finset.range k, (r * d (N + i + 1) - d (N + i)) ≤ 20 := by
    let b (i : ℕ) := d (N + i)
    have h1 : r * ∑ i ∈ Finset.range k, b (i + 1) - ∑ i ∈ Finset.range k, b i ≤
        (5 / 32 : ℝ) * ∑ i ∈ Finset.range k, b (i + 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ => hstep (N + i) (by omega)
    have hs1 := hshift b k
    have hs2 := hshift (fun i => b (i + 1)) k
    change ∑ i ∈ Finset.range k, b (i + 2) =
      (∑ i ∈ Finset.range k, b (i + 1)) + b (k + 1) - b 1 at hs2
    have hsum_eq : ∑ i ∈ Finset.range k, (r * d (N + i + 1) - d (N + i)) =
        r * ∑ i ∈ Finset.range k, b (i + 1) - ∑ i ∈ Finset.range k, b i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; rfl
    rw [hsum_eq]
    dsimp [r] at h1 ⊢
    linarith [hd_nn (N + k), hd_nn (N + 1), hd_le (N + (k + 1)), hd_le (N + 0), hd_le (N + k)]
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := (∑ i ∈ Finset.range N, (r * d (i + 1) - d i)) + 20)
    (fun _ => indicator_nonneg (fun _ _ => by positivity) _) fun n => ?_
  obtain ⟨m, hm⟩ := ((tendsto_atTop.mp hr_tendsto) (n : ℝ)).exists
  have hsub : (Finset.range n).filter Nat.Prime ⊆ primesAt (r ^ (N + m)) := fun p hp => by
    obtain ⟨hp', hpr⟩ := Finset.mem_filter.mp hp
    exact mem_primesAt.mpr ⟨(show (p : ℝ) ≤ n by exact_mod_cast (Finset.mem_range.mp hp').le).trans
      (hm.trans (pow_le_pow_right₀ hr.le (Nat.le_add_left m N))), hpr⟩
  simp only [indicator_apply, mem_ofPred_eq, ← Finset.sum_filter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    ((hrecip (N + m)).trans ?_)
  rw [Finset.sum_range_add]
  linarith [htail m]

private lemma cancellation_false : ¬ (type_of% @main) := by
  intro hcancel
  let ε : ℝ := 1 / (100 * Real.pi)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((tendsto_order.mp hcancel).2 ε hε)
  let A := max a 2
  have hA : 2 ≤ A := le_max_right _ _
  have hpc_top : Tendsto primeCount atTop atTop := by
    have heq : primeCount = fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) := funext fun x => by
      simp [primeCount, primesAt, Nat.primesLE_card_eq_primeCounting]
    rw [heq]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (Nat.tendsto_primeCounting.comp (tendsto_nat_floor_atTop (α := ℝ)))
  obtain ⟨t, hblock, htA, htcount⟩ :=
    (frequently_prime_block.and_eventually ((eventually_ge_atTop A).and
      ((tendsto_atTop.mp hpc_top) (primeCount A / ε)))).exists
  have ht : 0 < t := by linarith
  have hn : 0 < primeCount t := primeCount_pos (hA.trans htA)
  have hcount : primeCount A ≤ ε * primeCount t := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp htcount
  have him_bound (y : ℝ) (hy : y ≤ t) : (primeExponentialSum y).im ≤ 2 * ε * primeCount t := by
    refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans ?_)
    by_cases hAy : A ≤ y
    · have hb := (div_lt_iff₀ (primeCount_pos (hA.trans hAy))).mp (ha y ((le_max_left a 2).trans hAy))
      have hc := mul_le_mul_of_nonneg_left (primeCount_mono hy) hε.le
      linarith [mul_pos hε hn]
    · have hnorm : ‖primeExponentialSum y‖ ≤ primeCount y := (norm_sum_le _ _).trans_eq <| by
        simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, nsmul_eq_mul, mul_one,
          primeCount, primesAt]
      linarith [hnorm.trans (primeCount_mono (le_of_not_ge hAy)), mul_pos hε hn]
  let term (p : ℕ) (x : ℝ) : ℝ := if (p : ℝ) ≤ x then Real.sin (2 * Real.pi * x / p) else 0
  have hcut : ∀ p ∈ primesAt t, IntervalIntegrable (term p) volume 0 t ∧
      ∫ x in (0 : ℝ)..t, term p x =
        ((p : ℝ) / (2 * Real.pi)) * (1 - Real.cos (2 * Real.pi * t / p)) := fun p hp =>
    integral_cutoff_sin (by exact_mod_cast (mem_primesAt.mp hp).2.pos) (mem_primesAt.mp hp).1
  have him_eq : EqOn (fun x => (primeExponentialSum x).im) (fun x => ∑ p ∈ primesAt t, term p x)
      (uIcc 0 t) := fun x hx => by
    dsimp only
    have hsub := Finset.sum_subset (primesAt_mono (Set.uIcc_of_le ht.le ▸ hx).2)
      (f := fun p => term p x) fun p hp hnot =>
        if_neg fun hpx => hnot (mem_primesAt.mpr ⟨hpx, (mem_primesAt.mp hp).2⟩)
    rw [← hsub]
    simp only [primeExponentialSum, Complex.im_sum, Complex.exp_ofReal_mul_I_im]
    exact Finset.sum_congr rfl fun p hp => (if_pos (mem_primesAt.mp hp).1).symm
  have hupper : ∑ p ∈ primesAt t,
      ((p : ℝ) / (2 * Real.pi)) * (1 - Real.cos (2 * Real.pi * t / p)) ≤
      (2 * ε) * (primeCount t * t) := by
    have hsum_int : ∫ x in (0 : ℝ)..t, (primeExponentialSum x).im =
        ∑ p ∈ primesAt t, ((p : ℝ) / (2 * Real.pi)) * (1 - Real.cos (2 * Real.pi * t / p)) := by
      rw [intervalIntegral.integral_congr him_eq,
        intervalIntegral.integral_finsetSum fun p hp => (hcut p hp).1]
      exact Finset.sum_congr rfl fun p hp => (hcut p hp).2
    have hint_sum : IntervalIntegrable (fun x => ∑ p ∈ primesAt t, term p x) volume 0 t :=
      (IntervalIntegrable.sum (primesAt t) fun p hp => (hcut p hp).1).congr
        fun x _ => Finset.sum_apply x _ _
    rw [← hsum_int]
    calc ∫ x in (0 : ℝ)..t, (primeExponentialSum x).im
        ≤ ∫ _ in (0 : ℝ)..t, (2 * ε * primeCount t) :=
          intervalIntegral.integral_mono_on ht.le
            (hint_sum.congr fun x hx => (him_eq (Set.uIoc_subset_uIcc hx)).symm)
            intervalIntegrable_const fun x hx => him_bound x hx.2
      _ = (2 * ε) * (primeCount t * t) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  let blk := primesAt (4 * t / 5) \ primesAt (16 * t / 25)
  have hlower : (1 / (40 * Real.pi)) * (primeCount t * t) ≤
      ∑ p ∈ primesAt t, ((p : ℝ) / (2 * Real.pi)) * (1 - Real.cos (2 * Real.pi * t / p)) := by
    calc (1 / (40 * Real.pi)) * (primeCount t * t)
        = (primeCount t / 10) * (t / (4 * Real.pi)) := by ring
      _ ≤ (blk.card : ℝ) * (t / (4 * Real.pi)) := mul_le_mul_of_nonneg_right hblock (by positivity)
      _ = ∑ _p ∈ blk, t / (4 * Real.pi) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ blk, ((p : ℝ) / (2 * Real.pi)) * (1 - Real.cos (2 * Real.pi * t / p)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hhi, hpr⟩ := mem_primesAt.mp (Finset.mem_sdiff.mp hp).1
          have hlo : 16 * t / 25 < (p : ℝ) := by
            by_contra! hle
            exact (Finset.mem_sdiff.mp hp).2 (mem_primesAt.mpr ⟨hle, hpr⟩)
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
          have hcos : Real.cos (2 * Real.pi * t / p) ≤ 0 := by
            rw [← Real.cos_sub_two_pi]
            refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
            · rw [le_sub_iff_add_le, le_div_iff₀ hp_pos]; nlinarith [Real.pi_pos]
            · rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; nlinarith [Real.pi_pos]
          have h1 : t / (4 * Real.pi) ≤ (p : ℝ) / (2 * Real.pi) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
          nlinarith [show (0 : ℝ) ≤ (p : ℝ) / (2 * Real.pi) by positivity]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => primesAt_mono (by linarith) (Finset.mem_sdiff.mp hp).1)
          fun _ _ _ => mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  have hbad := (mul_le_mul_iff_of_pos_right (show 0 < primeCount t * t by positivity)).mp
    (hlower.trans hupper)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have : (1 / (40 * Real.pi) : ℝ) - 2 * ε = 1 / (200 * Real.pi) := by
    dsimp [ε]; field_simp; ring
  linarith [show (0 : ℝ) < 1 / (200 * Real.pi) by positivity]

end OMA.S_mo_304378

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304378.main) :=
  OMA.S_mo_304378.cancellation_false
