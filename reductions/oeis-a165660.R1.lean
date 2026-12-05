import OMAStatements.S_oeis_a165660

-- Credit: @BulletproofXXII

namespace OMA.R_oeis_a165660_R1

open Finset OMA.S_oeis_a165660

private def primes (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime

private def countPrimes (x : ℕ) : ℤ := (primes x).card

private def sumPrimes (x : ℕ) : ℤ := ∑ q ∈ primes x, (q : ℤ)

private def window (p K : ℕ) : ℤ :=
  let c := p / (K + 1)
  (p : ℤ) * (countPrimes p - countPrimes c) -
    ∑ k ∈ Icc 1 K, (sumPrimes (p / k) - sumPrimes c)

private theorem mem_primes {q x : ℕ} : q ∈ primes x ↔ q ≤ x ∧ q.Prime := by
  simp only [primes, mem_filter, mem_range, Nat.lt_succ_iff]

private theorem primes_mono : Monotone primes := by
  intro x y h q hq
  exact mem_primes.mpr ⟨(mem_primes.mp hq).1.trans h, (mem_primes.mp hq).2⟩

private theorem quotient_weight (p q K : ℕ) (hq : 0 < q) (hcut : p / (K + 1) < q) :
    ((p % q : ℕ) : ℤ) = (p : ℤ) - ∑ k ∈ Icc 1 K, if q ≤ p / k then (q : ℤ) else 0 := by
  have hK : p / q ≤ K := by
    by_contra! h
    have hmul := (Nat.le_div_iff_mul_le hq).mp (show K + 1 ≤ p / q by omega)
    have hle : q ≤ p / (K + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < K + 1)).mpr (by simpa [Nat.mul_comm] using hmul)
    exact (not_le_of_gt hcut) hle
  have hfilter : (Icc 1 K).filter (fun k => q ≤ p / k) = Icc 1 (p / q) := by
    ext k
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hk, _⟩, h⟩
      exact ⟨hk, (Nat.le_div_iff_mul_le hq).mpr (by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp h)⟩
    · rintro ⟨hk, h⟩
      exact ⟨⟨hk, h.trans hK⟩, (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq).mp h)⟩
  rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, Nat.card_Icc]
  simp only [Nat.add_sub_cancel_right]
  have h := (show ((p % q : ℕ) : ℤ) + (q : ℤ) * ((p / q : ℕ) : ℤ) = p by
    exact_mod_cast Nat.mod_add_div p q)
  rw [mul_comm (↑(p / q) : ℤ) (q : ℤ)]
  omega

private theorem prime_window_identity (p K : ℕ) :
    let c := p / (K + 1)
    (∑ q ∈ primes p \ primes c, ((p % q : ℕ) : ℤ)) = window p K := by
  classical
  let c := p / (K + 1)
  let Q := primes p \ primes c
  change (∑ q ∈ Q, ((p % q : ℕ) : ℤ)) = window p K
  have hc : c ≤ p := Nat.div_le_self _ _
  have hcard : (Q.card : ℤ) = countPrimes p - countPrimes c := by
    have h := card_sdiff_add_card_eq_card (primes_mono hc)
    change Q.card + (primes c).card = (primes p).card at h
    have hi : (Q.card : ℤ) + (primes c).card = (primes p).card := by exact_mod_cast h
    change (Q.card : ℤ) = ((primes p).card : ℤ) - (primes c).card
    omega
  have hpart (k : ℕ) (hk : k ∈ Icc 1 K) :
      (∑ q ∈ Q, if q ≤ p / k then (q : ℤ) else 0) =
        sumPrimes (p / k) - sumPrimes c := by
    have hle : c ≤ p / k := Nat.div_le_div_left (by
      have := (mem_Icc.mp hk).2
      omega) (by have := (mem_Icc.mp hk).1; omega)
    have hx : p / k ≤ p := Nat.div_le_self _ _
    have he : Q.filter (fun q => q ≤ p / k) = primes (p / k) \ primes c := by
      ext q
      simp only [Q, mem_filter, mem_sdiff, mem_primes]
      constructor
      · exact fun ⟨⟨⟨_, hp⟩, hn⟩, hq⟩ => ⟨⟨hq, hp⟩, hn⟩
      · exact fun ⟨⟨hq, hp⟩, hn⟩ => ⟨⟨⟨hq.trans hx, hp⟩, hn⟩, hq⟩
    rw [← sum_filter, he]
    have h := sum_sdiff (s₁ := primes c) (s₂ := primes (p / k)) (f := fun q => (q : ℤ)) (primes_mono hle)
    change (∑ x ∈ primes (p / k) \ primes c, (x : ℤ)) + sumPrimes c = sumPrimes (p / k) at h
    omega
  calc
    (∑ q ∈ Q, ((p % q : ℕ) : ℤ)) = ∑ q ∈ Q,
        ((p : ℤ) - ∑ k ∈ Icc 1 K, if q ≤ p / k then (q : ℤ) else 0) := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨hqp, hn⟩ := mem_sdiff.mp hq
      have hp := (mem_primes.mp hqp).2
      exact quotient_weight p q K hp.pos
        (lt_of_not_ge fun h => hn (mem_primes.mpr ⟨h, hp⟩))
    _ = window p K := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, mul_comm _ (p : ℤ), sum_comm]
      unfold window
      dsimp only
      congr 1
      exact sum_congr rfl hpart

private theorem prime_remainders_bounded (p K : ℕ) :
    let total := ∑ q ∈ primes p, ((p % q : ℕ) : ℤ)
    window p K ≤ total ∧ total ≤ window p K + sumPrimes (p / (K + 1)) := by
  let c := p / (K + 1)
  let tail := ∑ q ∈ primes c, ((p % q : ℕ) : ℤ)
  have tail_nonneg : 0 ≤ tail := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have tail_le : tail ≤ sumPrimes c := by
    apply sum_le_sum
    intro q hq
    exact_mod_cast (Nat.mod_lt p (mem_primes.mp hq).2.pos).le
  have heq := sum_sdiff (s₁ := primes c) (s₂ := primes p) (f := fun q => ((p % q : ℕ) : ℤ))
    (primes_mono (Nat.div_le_self p (K + 1)))
  have hi := prime_window_identity p K
  dsimp only at hi
  rw [hi] at heq
  change window p K ≤ (∑ q ∈ primes p, ((p % q : ℕ) : ℤ)) ∧
    (∑ q ∈ primes p, ((p % q : ℕ) : ℤ)) ≤ window p K + sumPrimes c
  change window p K + tail = (∑ q ∈ primes p, ((p % q : ℕ) : ℤ)) at heq
  omega

private theorem nth_primes_image (n : ℕ) :
    (range (n + 1)).image (Nat.nth Nat.Prime) = primes (Nat.nth Nat.Prime n) := by
  ext q
  simp only [mem_image, mem_range, Nat.lt_succ_iff, mem_primes]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.nth_monotone Nat.infinite_setOfPred_prime hi,
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
  · rintro ⟨hle, hq⟩
    have he := Nat.nth_count hq
    refine ⟨Nat.count Nat.Prime q, ?_, he⟩
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp (he.symm ▸ hle)

private theorem sequence_as_prime_sum (n : ℕ) :
    (S n : ℤ) = sumPrimes (Nat.nth Nat.Prime n) - (Nat.nth Nat.Prime n : ℤ) := by
  unfold sumPrimes
  rw [← nth_primes_image, sum_image (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn]
  rw [sum_range_succ, add_sub_cancel_right]
  unfold S
  push_cast
  rfl

private theorem sequence_as_remainders (n : ℕ) :
    (R n : ℤ) = ∑ q ∈ primes (Nat.nth Nat.Prime n), ((Nat.nth Nat.Prime n % q : ℕ) : ℤ) := by
  rw [← nth_primes_image, sum_image (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn]
  rw [sum_range_succ]
  simp only [Nat.mod_self, Nat.cast_zero, add_zero]
  unfold R
  push_cast
  rfl

private theorem remainder_pos (n : ℕ) (hn : 1 ≤ n) : 0 < R n := by
  let p := Nat.nth Nat.Prime n
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have h2 : 2 < p := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hmod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2.ne'
  have hl : ((p % 2 : ℕ) : ℤ) ≤ ∑ q ∈ primes p, ((p % q : ℕ) : ℤ) := by
    apply single_le_sum (f := fun q => ((p % q : ℕ) : ℤ)) (fun q _ => Int.natCast_nonneg _)
    exact mem_primes.mpr ⟨h2.le, Nat.prime_two⟩
  have hr := sequence_as_remainders n
  change (R n : ℤ) = ∑ q ∈ primes p, ((p % q : ℕ) : ℤ) at hr
  omega

/-- The first ten quotient layers already supply more than a third of the prime sum. -/
private def WindowLow : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → sumPrimes p - p < 3 * window p 10

/-- Even after adding the full small-prime tail, the bound is at most half the prime sum. -/
private def WindowHigh : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → 2 * (window p 10 + sumPrimes (p / 11)) ≤ sumPrimes p - p

private theorem ratio_of_window_bounds : WindowLow → WindowHigh → type_of% @OMA.S_oeis_a165660.main := by
  intro hLow hHigh n hn hn2
  have hPos : (0 : ℚ) < R n := by exact_mod_cast remainder_pos n hn
  by_cases h1 : n = 1
  · subst n
    norm_num [S, R]
  have hn3 : 3 ≤ n := by omega
  let p := Nat.nth Nat.Prime n
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hp7 : 7 ≤ p := by
    rw [← Nat.nth_prime_three_eq_seven]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime hn3
  have hs := sequence_as_prime_sum n
  have hr := sequence_as_remainders n
  have bounds := prime_remainders_bounded p 10
  change window p 10 ≤ (∑ q ∈ primes p, ((p % q : ℕ) : ℤ)) ∧
    (∑ q ∈ primes p, ((p % q : ℕ) : ℤ)) ≤ window p 10 + sumPrimes (p / 11) at bounds
  change (R n : ℤ) = ∑ q ∈ primes p, ((p % q : ℕ) : ℤ) at hr
  change (S n : ℤ) = sumPrimes p - p at hs
  constructor
  · apply (le_div_iff₀ hPos).mpr
    have cap := hHigh p hp hp7
    exact_mod_cast (show (2 : ℤ) * R n ≤ S n by omega)
  · apply (div_lt_iff₀ hPos).mpr
    have cap := hLow p hp hp7
    exact_mod_cast (show (S n : ℤ) < 3 * (R n : ℤ) by omega)

end OMA.R_oeis_a165660_R1


namespace PrimeRemainderTheta

open Finset MeasureTheory intervalIntegral Real

/-- Transfer relative Chebyshev bounds to a decreasing differentiable weight on an interval. -/
theorem abel_weight_bounds (f : ℝ → ℝ) {a b ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hfa : 0 ≤ f a) (hfb : f b = 0)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (deriv f t) t)
    (hcont : ContinuousOn (deriv f) (Set.Icc a b))
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0)
    (ht : ∀ t ∈ Set.Icc a b, (1 - ε) * t ≤ Chebyshev.theta t ∧
      Chebyshev.theta t ≤ (1 + ε) * t) :
    let W := ∑ q ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f q * log q
    let I := ∫ t in a..b, f t
    (1 - ε) * I - 2 * ε * (a * f a) ≤ W ∧
      W ≤ (1 + ε) * I + 2 * ε * (a * f a) := by
  let c : ℕ → ℝ := fun q => if q.Prime then log q else 0
  have hsum (x : ℝ) : (∑ k ∈ Icc 0 ⌊x⌋₊, c k) = Chebyshev.theta x := by
    simp only [Chebyshev.theta_eq_sum_Icc, sum_filter, c]
  have hderiv : IntegrableOn (deriv f) (Set.Icc a b) := hcont.integrableOn_Icc
  have hTheta : IntervalIntegrable (fun t => deriv f t * Chebyshev.theta t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simpa only [hsum] using integrableOn_mul_sum_Icc c ha hderiv (m := 0)
  have hMain : IntervalIntegrable (fun t => deriv f t * t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hcont.mul continuous_id.continuousOn).integrableOn_Icc
  have hI : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (show ContinuousOn f (Set.Icc a b) from fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt).integrableOn_Icc
  have hD : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hderiv
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab (fun t ht => (hd t ht).differentiableAt) hderiv
  simp only [hsum, hfb, zero_mul, zero_sub, ← integral_of_le hab] at hAbel
  have hc : (∑ q ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f q * log q) =
      ∑ q ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f q * c q := by
    rw [sum_filter]
    exact sum_congr rfl fun q _ => by by_cases h : q.Prime <;> simp [c, h]
  rw [← hc] at hAbel
  have hparts := integral_deriv_mul_eq_sub
    (u := f) (v := fun t : ℝ => t) (u' := deriv f) (v' := fun _ : ℝ => 1)
    (fun t ht => hd t (by simpa only [Set.uIcc_of_le hab] using ht))
    (fun t _ => hasDerivAt_id t) hD intervalIntegrable_const
  simp only [hfb, zero_mul, zero_sub, mul_one] at hparts
  rw [integral_add hMain hI] at hparts
  have left := integral_mono_on hab hTheta (hMain.const_mul (1 - ε))
    (fun t ht' => by
      have hi := mul_le_mul_of_nonpos_left (ht t ht').1 (hdec t ht')
      simpa only [mul_left_comm] using hi)
  have right := integral_mono_on hab (hMain.const_mul (1 + ε)) hTheta
    (fun t ht' => by
      have hi := mul_le_mul_of_nonpos_left (ht t ht').2 (hdec t ht')
      simpa only [mul_left_comm] using hi)
  rw [intervalIntegral.integral_const_mul] at left right
  have lower := mul_le_mul_of_nonneg_left (ht a ⟨le_rfl, hab⟩).1 hfa
  have upper := mul_le_mul_of_nonneg_left (ht a ⟨le_rfl, hab⟩).2 hfa
  have hLeft := congrArg ((1 - ε) * ·) hparts
  have hRight := congrArg ((1 + ε) * ·) hparts
  dsimp only
  rw [hAbel]
  constructor <;> nlinarith only [left, right, lower, upper, hLeft, hRight]

end PrimeRemainderTheta

namespace PrimeRemainderTheta

open Finset MeasureTheory intervalIntegral Real

private noncomputable def bucketWeight (p k : ℝ) : ℝ :=
  ∑ q ∈ (Ioc ⌊p / (k + 1)⌋₊ ⌊p / k⌋₊).filter Nat.Prime, (p - k * q)

/-- Bound a single quotient interval by its continuous weight and the Chebyshev error. -/
theorem bucket_bounds (p k a ε : ℝ) (ha : 1 < a) (hk : 1 ≤ k)
    (hal : a ≤ p / (k + 1)) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hθ : ∀ t ≥ a, (1 - ε) * t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1 + ε) * t) :
    let J := p ^ 2 / (2 * k * (k + 1) ^ 2)
    let E := 2 * ε * (p / (k + 1)) ^ 2 / log a
    (1 - ε) * (J / log p) - E ≤ bucketWeight p k ∧
      bucketWeight p k ≤ (1 + ε) * (J / log a) + E := by
  let l := p / (k + 1)
  let u := p / k
  let g := fun t : ℝ => p - k * t
  let f := fun t : ℝ => g t / log t
  let D := fun t : ℝ => ((-k) * log t - g t * t⁻¹) / (log t)^2
  let J := p ^ 2 / (2 * k * (k + 1) ^ 2)
  let E := 2 * ε * l ^ 2 / log a
  have k0 : 0 < k := by linarith
  have p0 : 0 < p := by
    have h := (le_div_iff₀ (show 0 < k + 1 by positivity)).mp hal
    exact (mul_pos (by linarith : 0 < a) (by positivity : 0 < k + 1)).trans_le h
  have hlu : l ≤ u := div_le_div_of_nonneg_left p0.le k0 (by linarith)
  have hup : u ≤ p := div_le_self p0.le hk
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have haPos : 0 < log a := log_pos ha
  have huEq : k * u = p := by simp [u, mul_div_cancel₀ _ k0.ne']
  have hlEq : g l = l := by
    dsimp [g, l]
    field_simp
    ring
  have gp (t : ℝ) (ht : t ∈ Set.Icc l u) : 0 ≤ g t := by
    have h := mul_le_mul_of_nonneg_left ht.2 k0.le
    change 0 ≤ p - k*t
    linarith
  have tp (t : ℝ) (ht : t ∈ Set.Icc l u) : 1 < t := ha.trans_le (hal.trans ht.1)
  have logP (t : ℝ) (ht : t ∈ Set.Icc l u) : 0 < log t := log_pos (tp t ht)
  have hd (t : ℝ) (ht : t ∈ Set.Icc l u) : HasDerivAt f (D t) t := by
    have hnum : HasDerivAt g (-k) t := by
      have hg : g = (fun _ : ℝ => p) - (fun y : ℝ => k * y) := by rfl
      rw [hg]
      simpa only [id_eq, mul_one, zero_sub] using
        (hasDerivAt_const t p).sub ((hasDerivAt_id t).const_mul k)
    exact hnum.div (hasDerivAt_log (by linarith [tp t ht])) (logP t ht).ne'
  have hcont : ContinuousOn (deriv f) (Set.Icc l u) := by
    apply ContinuousOn.congr (f := D)
    · intro t ht
      apply ContinuousAt.continuousWithinAt
      have ht0 : t ≠ 0 := by linarith [tp t ht]
      have hlog : log t ≠ 0 := (logP t ht).ne'
      have hlogSq : log t ^ 2 ≠ 0 := pow_ne_zero _ hlog
      have hlogC := continuousAt_log ht0
      dsimp [D, g]
      fun_prop
    · exact fun t ht => (hd t ht).deriv
  have hdec (t : ℝ) (ht : t ∈ Set.Icc l u) : deriv f t ≤ 0 := by
    rw [(hd t ht).deriv]
    dsimp [D]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have h₁ := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr k0.le) (logP t ht).le
    have ht0 : 0 ≤ t := by linarith [tp t ht]
    have h₂ := mul_nonneg (gp t ht) (inv_nonneg.mpr ht0)
    linarith
  have hfl : 0 ≤ f l := div_nonneg (gp l ⟨le_rfl, hlu⟩) (logP l ⟨le_rfl, hlu⟩).le
  have hfu : f u = 0 := by simp [f, g, huEq]
  have hAbel := abel_weight_bounds f hl0 hlu hfl hfu
    (fun t ht => by rw [(hd t ht).deriv]; exact hd t ht) hcont hdec
    (fun t ht => hθ t (hal.trans ht.1))
  dsimp only at hAbel
  have hW :
      (∑ q ∈ (Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime, f q * log q) = bucketWeight p k := by
    unfold bucketWeight
    apply sum_congr rfl
    intro q hq
    have qp := (mem_filter.mp hq).2
    have hqlog : log (q : ℝ) ≠ 0 := (log_pos (by exact_mod_cast qp.one_lt)).ne'
    exact div_mul_cancel₀ _ hqlog
  rw [hW] at hAbel
  have hG : IntervalIntegrable g volume l u :=
    (show Continuous g from by dsimp [g]; fun_prop).intervalIntegrable _ _
  have hF : IntervalIntegrable f volume l u := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlu]
    exact (show ContinuousOn f (Set.Icc l u) from fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt).integrableOn_Icc
  have hIntegral : (∫ t in l..u, g t) = J := by
    unfold g
    have hlin : IntervalIntegrable (fun t : ℝ => k * t) volume l u :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const hlin,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    dsimp [l, u, J]
    field_simp
    ring
  have low := integral_mono_on hlu (hG.div_const (log p)) hF
    (fun t ht => div_le_div_of_nonneg_left (gp t ht) (logP t ht)
      (log_le_log (by linarith [tp t ht]) (ht.2.trans hup)))
  have high := integral_mono_on hlu hF (hG.div_const (log a))
    (fun t ht => div_le_div_of_nonneg_left (gp t ht) haPos
      (log_le_log (by linarith) (hal.trans ht.1)))
  rw [intervalIntegral.integral_div, hIntegral] at low high
  have hErr : l * f l ≤ l^2 / log a := by
    have hlog := log_le_log (by linarith : 0 < a) hal
    have he : l * f l = l^2 / log l := by dsimp [f]; rw [hlEq, pow_two]; ring
    rw [he]
    exact div_le_div_of_nonneg_left (sq_nonneg _) haPos hlog
  change (1 - ε) * (J / log p) - E ≤ bucketWeight p k ∧
    bucketWeight p k ≤ (1 + ε) * (J / log a) + E
  have h1 := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr hε')
  have h2 := mul_le_mul_of_nonneg_left high (by linarith : 0 ≤ 1 + ε)
  have h3 := mul_le_mul_of_nonneg_left hErr (by positivity : 0 ≤ 2 * ε)
  have he : 2 * ε * (l ^ 2 / log a) = E := by dsimp [E]; ring
  rw [he] at h3
  exact ⟨by linarith only [hAbel.1, h1, h3], by linarith only [hAbel.2, h2, h3]⟩

end PrimeRemainderTheta

namespace OMA.R_oeis_a165660_R1

open Finset PrimeRemainderTheta Real

private theorem buckets_sum_window (p K : ℕ) :
    (∑ k ∈ Icc 1 K, bucketWeight p k) = (window p K : ℝ) := by
  let c := p / (K + 1)
  let Q := primes p \ primes c
  have hq {q : ℕ} : q ∈ Q ↔ c < q ∧ q ≤ p ∧ q.Prime := by
    simp only [Q, mem_sdiff, mem_primes]
    constructor
    · rintro ⟨⟨hle, hp⟩, hn⟩
      exact ⟨lt_of_not_ge fun h => hn ⟨h, hp⟩, hle, hp⟩
    · exact fun ⟨hgt, hle, hp⟩ => ⟨⟨hle, hp⟩, fun h => (not_le_of_gt hgt) h.1⟩
  have maps (q : ℕ) (hqQ : q ∈ Q) : p / q ∈ Icc 1 K := by
    obtain ⟨hc, hle, hqp⟩ := hq.mp hqQ
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hqp.pos).mpr (by simpa using hle), ?_⟩
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < K+1)).mp hc
    have := (Nat.div_lt_iff_lt_mul hqp.pos).mpr (by simpa [Nat.mul_comm] using hlt)
    omega
  have fiber (k : ℕ) (hk : k ∈ Icc 1 K) :
      Q.filter (fun q => p / q = k) = (Ioc (p / (k+1)) (p / k)).filter Nat.Prime := by
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    have hc : c ≤ p / (k+1) := Nat.div_le_div_left (by have := (mem_Icc.mp hk).2; omega) (by omega)
    ext q
    simp only [mem_filter, mem_Ioc, hq]
    have ih (hqp : q.Prime) :
        p / q = k ↔ p / (k + 1) < q ∧ q ≤ p / k := by
      have low : k ≤ p / q ↔ q ≤ p / k := by
        rw [Nat.le_div_iff_mul_le hqp.pos, Nat.le_div_iff_mul_le hk0, Nat.mul_comm k q]
      have high : p / q < k + 1 ↔ p / (k + 1) < q := by
        rw [Nat.div_lt_iff_lt_mul hqp.pos, Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1), Nat.mul_comm k.succ q]
      omega
    constructor
    · rintro ⟨⟨_, _, hp⟩, he⟩
      exact ⟨(ih hp).mp he, hp⟩
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      exact ⟨⟨hc.trans_lt hlo, hhi.trans (Nat.div_le_self _ _), hp⟩, (ih hp).mpr ⟨hlo, hhi⟩⟩
  have hCast : ((window p K : ℤ) : ℝ) = ∑ q ∈ Q, ((p % q : ℕ) : ℝ) := by
    have h := prime_window_identity p K
    change (∑ q ∈ Q, ((p % q : ℕ) : ℤ)) = window p K at h
    simpa only [Int.cast_sum, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) h.symm
  rw [hCast, ← sum_fiberwise_of_maps_to maps (fun q => ((p % q : ℕ) : ℝ))]
  apply sum_congr rfl
  intro k hk
  unfold bucketWeight
  simp only [← Nat.cast_add_one, Nat.floor_div_eq_div]
  rw [← fiber k hk]
  apply sum_congr rfl
  intro q hqQ
  have he := (mem_filter.mp hqQ).2
  have hh := (show ((p % q : ℕ) : ℝ) + q * ((p / q : ℕ) : ℝ) = p by
    exact_mod_cast Nat.mod_add_div p q)
  rw [he] at hh
  linarith

private noncomputable def primeSumReal (x : ℝ) : ℝ := (sumPrimes ⌊x⌋₊ : ℝ)

private theorem large_window_bounds (p : ℕ) (hp : 40_000_000 ≤ p)
    (thetaBounds : ∀ t ≥ (40_000_000 : ℝ) / 11,
      (1 - 1/1000) * t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1 + 1/1000) * t)
    (sumBounds : ∀ x ≥ (40_000_000 : ℝ) / 11,
      x^2 / (2 * log x) ≤ primeSumReal x ∧
      primeSumReal x ≤ (1 + 3/(5 * log x)) * (x^2 / (2 * log x))) :
    sumPrimes p - p < 3 * window p 10 ∧
      2 * (window p 10 + sumPrimes (p / 11)) ≤ sumPrimes p - p := by
  let x : ℝ := p
  let a := x / 11
  let L := log x
  let Lₐ := log a
  let M := x ^ 2 / (2 * L)
  let scaleFactor := L / Lₐ
  let c (k : ℕ) : ℝ := 1 / ((k : ℝ) * ((k : ℝ) + 1)^2)
  let d (k : ℕ) : ℝ := 1 / (((k : ℝ) + 1)^2)
  have hx : (40_000_000 : ℝ) ≤ x := by
    change (40_000_000 : ℝ) ≤ (p : ℝ)
    exact_mod_cast hp
  have hx0 : 0 < x := by linarith
  have a_min : (40_000_000 : ℝ) / 11 ≤ a := div_le_div_of_nonneg_right hx (by norm_num)
  have a_pos : 1 < a := by linarith
  have ex15 : exp 15 < (40_000_000 : ℝ) / 11 := by
    calc
      exp 15 = exp 1 ^ 15 := by rw [← exp_nat_mul]; norm_num
      _ < (68/25 : ℝ) ^ 15 := by
        gcongr
        exact exp_one_lt_d9.trans (by norm_num)
      _ < _ := by norm_num
  have hl_a : 15 < Lₐ := (lt_log_iff_exp_lt (by linarith : 0 < a)).mpr (ex15.trans_le a_min)
  have log11_lo : (2 : ℝ) < log 11 := by
    apply (lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 11)).mpr
    calc
      exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
      _ < (3 : ℝ)^2 := by gcongr; exact exp_one_lt_three
      _ < _ := by norm_num
  have log11_hi : log 11 < (5 : ℝ) / 2 := by
    apply (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 11)).mpr
    exact lt_of_lt_of_le (show (11:ℝ) < ∑ j ∈ range 6, (5/2:ℝ)^j / j.factorial by
        norm_num [sum_range_succ, Nat.factorial])
      (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5/2) 6)
  have log_add : L = Lₐ + log 11 := by
    dsimp [L, Lₐ, a]
    rw [log_div hx0.ne' (by norm_num)]
    ring
  have L0 : 17 < L := by linarith
  have aL0 : 0 < Lₐ := by linarith
  have M0 : 0 < M := div_pos (sq_pos_of_pos hx0) (by linarith)
  have ratioBound : scaleFactor < (7:ℝ)/6 := (div_lt_iff₀ aL0).mpr (by linarith)
  have ratioNonneg : 0 ≤ scaleFactor := div_nonneg (by linarith) aL0.le
  have bound (k : ℕ) (hk : k ∈ Icc 1 10) :
      M * ((1 - 1/1000) * c k - 4/1000 * scaleFactor * d k) ≤ bucketWeight p k ∧
        bucketWeight p k ≤ M * scaleFactor * ((1 + 1/1000) * c k + 4/1000 * d k) := by
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    have k_bound : (k : ℝ) + 1 ≤ 11 := by
      have h : (k : ℝ) ≤ 10 := by exact_mod_cast (mem_Icc.mp hk).2
      linarith
    have ak : a ≤ x / ((k : ℝ) + 1) := div_le_div_of_nonneg_left hx0.le (by positivity) k_bound
    have bw := bucket_bounds x (k : ℝ) a (1/1000) a_pos k1 ak (by norm_num) (by norm_num)
      (fun t ht => thetaBounds t (a_min.trans ht))
    dsimp only at bw
    have e₁ : M * c k = x ^ 2 / (2 * (k : ℝ) * ((k : ℝ) + 1) ^ 2) / L := by
      dsimp [M, c]
      field_simp [ne_of_gt (show 0 < L by linarith)]
    have e₂ : M * scaleFactor * c k = x ^ 2 / (2 * (k : ℝ) * ((k : ℝ) + 1) ^ 2) / Lₐ := by
      dsimp [M, scaleFactor, c]
      field_simp [ne_of_gt (show 0 < L by linarith)]
    have e₃ : M * scaleFactor * (4 / 1000 * d k) = 2 * (1/1000) * (x / ((k : ℝ) + 1))^2 / Lₐ := by
      dsimp [M, scaleFactor, d]
      field_simp [ne_of_gt (show 0 < L by linarith)]
      ring
    change _ ≤ bucketWeight x (k : ℝ) ∧ bucketWeight x (k : ℝ) ≤ _
    rw [mul_sub, mul_add]
    rw [show M * ((1 - 1/1000) * c k) = (1 - 1/1000) * (M * c k) by ring]
    rw [show M * (4/1000 * scaleFactor * d k) = M * scaleFactor * (4/1000 * d k) by ring]
    rw [show M * scaleFactor * ((1 + 1/1000) * c k) = (1 + 1/1000) * (M * scaleFactor * c k) by ring]
    rw [e₁, e₂, e₃]
    exact bw
  let C := ∑ k ∈ Icc 1 10, c k
  let B := ∑ k ∈ Icc 1 10, d k
  have hset : Icc (1:ℕ) 10 = {1,2,3,4,5,6,7,8,9,10} := by decide
  have sumC : C = 53950591 / 153679680 := by
    norm_num [C, c, hset, sum_insert]
  have sumB : B = 85758209 / 153679680 := by
    norm_num [B, d, hset, sum_insert]
  have sumUpper := sum_le_sum (fun k hk => (bound k hk).2)
  have sumLower := sum_le_sum (fun k hk => (bound k hk).1)
  rw [buckets_sum_window] at sumUpper sumLower
  have eUpper :
      (∑ k ∈ Icc 1 10, M * scaleFactor * ((1 + 1/1000) * c k + 4/1000 * d k)) =
        M * scaleFactor * ((1 + 1/1000) * C + 4/1000 * B) := by
    dsimp only [C, B]
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  have eLower :
      (∑ k ∈ Icc 1 10, M * ((1 - 1/1000) * c k - 4/1000 * scaleFactor * d k)) =
        M * ((1 - 1/1000) * C - 4/1000 * scaleFactor * B) := by
    dsimp only [C, B]
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [eUpper, sumC, sumB] at sumUpper
  rw [eLower, sumC, sumB] at sumLower
  have wLow : M * (87/250) < (window p 10 : ℝ) :=
    (mul_lt_mul_of_pos_left (by nlinarith only [ratioBound]) M0).trans_le sumLower
  have wHi : (window p 10 : ℝ) ≤ M * ((7/6) * ((1 + 1/1000)*53950591/153679680 +
      4/1000*85758209/153679680)) := by
    apply sumUpper.trans
    rw [mul_assoc M scaleFactor]
    apply mul_le_mul_of_nonneg_left _ M0.le
    nlinarith only [ratioBound]
  have hpParse : primeSumReal x = (sumPrimes p : ℝ) := by simp [primeSumReal, x]
  have haParse : primeSumReal a = (sumPrimes (p / 11) : ℝ) := by
    simp only [primeSumReal, a, x]
    rw [show (11:ℝ) = ↑(11:ℕ) by norm_num, Nat.floor_div_eq_div]
  have hs := sumBounds x (by linarith)
  have ht := (sumBounds a a_min).2
  rw [hpParse] at hs
  rw [haParse] at ht
  have more : 3 / (5 * L) ≤ (3/85 : ℝ) :=
    (div_le_iff₀ (by linarith : 0 < 5 * L)).mpr (by linarith)
  have hsUpper : (sumPrimes p : ℝ) - p ≤ M * (88/85) := by
    have h := mul_le_mul_of_nonneg_right (show 1 + 3/(5*L) ≤ 88/85 by linarith) M0.le
    have hs2 := hs.2
    change _ ≤ (1 + 3/(5*L))*M at hs2
    linarith [hx0.le, h]
  have logp : L ≤ 2 * (√x - 1) := by
    have h := log_le_sub_one_of_pos (sqrt_pos.2 hx0)
    rw [log_sqrt hx0.le] at h
    simpa [L] using (show log x ≤ 2 * (√x - 1) by linarith)
  have sqrt_big : (400 : ℝ) < √x := by
    have h := sq_sqrt hx0.le
    by_contra! h'
    nlinarith [mul_nonneg (by linarith : 0 ≤ (400:ℝ) + √x) (sub_nonneg.mpr h')]
  have psmall : x < M / 100 := by
    have ratio : 2 * L < x / 100 := by
      have h := mul_lt_mul_of_pos_right sqrt_big (sqrt_pos.2 hx0)
      rw [← pow_two, sq_sqrt hx0.le] at h
      linarith
    dsimp [M]
    rw [lt_div_iff₀ (by norm_num : 0 < (100:ℝ)), lt_div_iff₀ (by linarith : 0 < 2 * L)]
    nlinarith only [mul_lt_mul_of_pos_right ratio (show 0 < 100*x by positivity)]
  have hsLower : M * (99/100) < (sumPrimes p : ℝ) - p := by
    have h : M ≤ (sumPrimes p : ℝ) := hs.1
    change x < M / 100 at psmall
    change _ < (sumPrimes p : ℝ) - x
    linarith
  have lg : 1 + 3 / (5 * Lₐ) ≤ (26/25 : ℝ) := by
    have h : 3 / (5 * Lₐ) ≤ (1/25 : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < 5 * Lₐ)).mpr (by linarith)
    linarith
  have atail : a^2 / (2*Lₐ) = M * scaleFactor / 121 := by
    dsimp [a, M, scaleFactor]
    field_simp [ne_of_gt (show 0 < L by linarith)]
    ring
  have tail : (sumPrimes (p / 11) : ℝ) ≤ M * ((26/25)*(7/6)/121) := by
    apply ht.trans
    rw [atail]
    calc
      _ ≤ (26/25) * (M * scaleFactor / 121) := mul_le_mul_of_nonneg_right lg (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left ratioBound.le M0.le
        linarith
  constructor
  · exact_mod_cast (show (sumPrimes p : ℝ) - p < 3 * (window p 10 : ℝ) by
      linarith only [hsUpper, wLow, M0])
  · exact_mod_cast (show 2 * ((window p 10 : ℝ) + (sumPrimes (p / 11) : ℝ)) ≤ (sumPrimes p : ℝ) - p by
      linarith only [wHi, tail, hsLower, M0])

end OMA.R_oeis_a165660_R1

namespace OMA.R_oeis_a165660_R1

/-- Check the first ten quotient layers through the explicit cutoff. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 40_000_000 →
    sumPrimes p - p < 3 * window p 10 ∧
      2 * (window p 10 + sumPrimes (p / 11)) ≤ sumPrimes p - p

/-- The relative Chebyshev estimate supplied by Dusart's Theorem 5.2. -/
def H2 : Prop :=
  ∀ t ≥ (40_000_000 : ℝ) / 11,
    (1 - 1/1000) * t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1 + 1/1000) * t

/-- The summatory prime estimates supplied by Massias and Robin's Theorem D. -/
def H3 : Prop :=
  ∀ x ≥ (40_000_000 : ℝ) / 11,
      x^2 / (2 * Real.log x) ≤ primeSumReal x ∧
      primeSumReal x ≤ (1 + 3/(5 * Real.log x)) * (x^2 / (2 * Real.log x))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a165660.main := by
  intro hFinite hTheta hSum
  have h (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
      sumPrimes p - p < 3 * window p 10 ∧
        2 * (window p 10 + sumPrimes (p / 11)) ≤ sumPrimes p - p := by
    by_cases hcut : p ≤ 40_000_000
    · exact hFinite p hp h7 hcut
    · exact large_window_bounds p (by omega) hTheta hSum
  exact ratio_of_window_bounds (fun p hp h7 => (h p hp h7).1)
    (fun p hp h7 => (h p hp h7).2)

end OMA.R_oeis_a165660_R1
