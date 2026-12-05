import OMAStatements.S_oeis_a005528

/-!
# Størmer density from an LCM bound and smooth values of a quadratic

Let P(k) be the largest prime factor of k² + 1 and L(N) the least common
multiple of these values for 1 ≤ k ≤ N. Distinct Størmer indices have distinct
largest primes, so their product divides L(N). Summing log(N/k) bounds the
cost of replacing log(2k) by log(2N) in the logarithmically weighted count.

For a Størmer index the exponent w = log P(k) / log(2k) lies in [1,2].
Integrating its threshold indicators over (1,2) recovers w − 1. Upper
bounds on the proportion of N^t-smooth quadratic values for each 1 < t < 2
supply lower bounds for those indicators. The integral of log(2/t) is
1 − log 2, giving the matching upper bound for the unweighted count.

H1 is a consequence of Javier Cilleruelo, "The least common multiple of
a quadratic sequence", https://arxiv.org/abs/1001.3438.
H2 follows under Hypothesis UH from Greg Martin, "An asymptotic formula
for the number of smooth values of a polynomial", Theorem 1.1,
https://arxiv.org/abs/math/9909180, with u = 1/t and ρ(2u) = 1 − log(2u).
The interior exponents give 1/2 < u < 1.

Graham Everest and Glyn Harman formulated the density conjecture in
https://arxiv.org/abs/math/0701234. Desk contributors @umarsxlim and
@drdedge identified the primitive-prime argument and the passage from a
counting density to the one-based enumeration, respectively.
-/

namespace OMA.R_oeis_a005528_R2

open OMA.S_oeis_a005528 Filter Set MeasureTheory
open scoped BigOperators Topology

noncomputable section

open scoped Classical

/-- The upper bound in Cilleruelo's quadratic least-common-multiple theorem. -/
def H1 : Prop :=
  let L (N : ℕ) : ℕ := (Finset.Icc 1 N).lcm (fun k => k ^ 2 + 1)
  ∀ b : ℝ, 1 < b → ∀ᶠ N : ℕ in atTop,
    Real.log (L N) ≤ b * ((N : ℝ) * Real.log N)

/-- Upper bounds on the proportion of smooth values at each fixed interior exponent. -/
def H2 : Prop :=
  let P (k : ℕ) : ℕ := (k ^ 2 + 1).primeFactors.sup id
  ∀ t : ℝ, 1 < t → t < 2 → ∀ b : ℝ, 1 - (Real.log 2 - Real.log t) < b →
    ∀ᶠ N : ℕ in atTop,
      (((Finset.Icc 1 N).filter (fun k => (P k : ℝ) ≤ (N : ℝ) ^ t)).card : ℝ) / N < b

section

private theorem log_base_pos {k : ℕ} (hk : 0 < k) : 0 < Real.log (2 * (k : ℝ)) := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply Real.log_pos
  linarith

private theorem largest_pos {k : ℕ} (hk : 0 < k) : 0 < (k ^ 2 + 1).primeFactors.sup id := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show k ^ 2 + 1 ≠ 1 by nlinarith)
  exact hp.pos.trans_le (Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hd, by positivity⟩))

private theorem term_iff_weight {k : ℕ} (hk : 0 < k) : IsTerm k ↔ 1 ≤ Real.log ((k ^ 2 + 1).primeFactors.sup id : ℕ) / Real.log (2 * (k : ℝ)) := by
  have hbase : 0 < (2 * (k : ℝ)) := by positivity
  rw [le_div_iff₀ (log_base_pos hk), one_mul,
    Real.log_le_log_iff hbase (by exact_mod_cast largest_pos hk)]
  have hcast : 2 * (k : ℝ) ≤ (((k ^ 2 + 1).primeFactors.sup id : ℕ) : ℝ) ↔ 2 * k ≤ (k ^ 2 + 1).primeFactors.sup id := by norm_cast
  rw [hcast, Finset.le_sup_iff (show (⊥ : ℕ) < 2*k by change 0 < 2*k; positivity)]
  constructor
  · rintro ⟨_, p, hp, hd, hb⟩
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by positivity⟩, hb⟩
  · rintro ⟨p, hp, hb⟩
    exact ⟨hk, p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hb⟩

private theorem weight_le_two {k : ℕ} (hk : 0 < k) : Real.log ((k ^ 2 + 1).primeFactors.sup id : ℕ) / Real.log (2 * (k : ℝ)) ≤ 2 := by
  have hP : (k ^ 2 + 1).primeFactors.sup id ≤ k^2+1 := Finset.sup_le fun p hp =>
    Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_primeFactors hp)
  have hsmall : (k ^ 2 + 1).primeFactors.sup id ≤ (2*k)^2 := hP.trans (by nlinarith [Nat.one_le_iff_ne_zero.mpr hk.ne'])
  have hr : (((k ^ 2 + 1).primeFactors.sup id : ℕ) : ℝ) ≤ (2*(k : ℝ))^2 := by exact_mod_cast hsmall
  have hlog := Real.log_le_log (by exact_mod_cast largest_pos hk) hr
  rw [Real.log_pow] at hlog
  exact (div_le_iff₀ (log_base_pos hk)).mpr (by simpa using hlog)

private theorem largest_mem {k : ℕ} (hk : 0 < k) : (k ^ 2 + 1).primeFactors.sup id ∈ (k^2+1).primeFactors := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show k^2+1 ≠ 1 by nlinarith)
  have hne : (k^2+1).primeFactors.Nonempty := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by positivity⟩⟩
  obtain ⟨q, hq, h⟩ := Finset.sup_mem_of_nonempty (f := id) hne
  change q = (k ^ 2 + 1).primeFactors.sup id at h
  exact h ▸ hq

private theorem distinct_largest {i j : ℕ} (hi : IsTerm i) (hj : IsTerm j) (hlt : i < j) :
    (i ^ 2 + 1).primeFactors.sup id ≠ (j ^ 2 + 1).primeFactors.sup id := by
  intro hEq
  have hpi := Nat.dvd_of_mem_primeFactors (largest_mem hi.1)
  rw [hEq] at hpi
  have hpj := Nat.dvd_of_mem_primeFactors (largest_mem hj.1)
  have hp := Nat.prime_of_mem_primeFactors (largest_mem hj.1)
  obtain ⟨p, hprime, hd, hb⟩ := hj.2
  have hlarge : 2*j ≤ (j ^ 2 + 1).primeFactors.sup id := hb.trans (Finset.le_sup (f := id)
    (Nat.mem_primeFactors.mpr ⟨hprime, hd, by positivity⟩))
  have hid : j^2+1 = (i^2+1) + (j-i)*(j+i) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    rw [Nat.add_sub_cancel_left]
    ring
  have hmul := (Nat.dvd_add_right hpi).mp ((congrArg (fun n => (j ^ 2 + 1).primeFactors.sup id ∣ n) hid).mp hpj)
  rcases hp.dvd_mul.mp hmul with h | h
  · have := Nat.le_of_dvd (show 0 < j-i by omega) h
    omega
  · have := Nat.le_of_dvd (show 0 < j+i by omega) h
    omega

/-- The distinct largest primes at Størmer indices contribute at most log L(N). -/
theorem log_sum_le_lcm (N : ℕ) :
    (∑ k ∈ (Finset.Icc 1 N).filter IsTerm, Real.log ((k ^ 2 + 1).primeFactors.sup id : ℕ)) ≤
      Real.log ((Finset.Icc 1 N).lcm (fun k => k ^ 2 + 1) : ℕ) := by
  let stormerIndices (N : ℕ) := (Finset.Icc 1 N).filter IsTerm
  let largest (k : ℕ) := (k ^ 2 + 1).primeFactors.sup id
  let quadraticLcm (N : ℕ) := (Finset.Icc 1 N).lcm (fun k => k ^ 2 + 1)
  change ∑ k ∈ stormerIndices N, Real.log (largest k) ≤ Real.log (quadraticLcm N)
  have terms_subset (N : ℕ) : stormerIndices N ⊆ Finset.Icc 1 N := by
    classical
    exact Finset.filter_subset _ _
  classical
  have hterm {k} (hk : k ∈ stormerIndices N) : IsTerm k := (Finset.mem_filter.mp hk).2
  have hprod : ∏ k ∈ stormerIndices N, largest k ∣ quadraticLcm N := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i hi j hj hij
      apply Nat.coprime_iff_isRelPrime.mp
      apply (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (largest_mem (hterm hi).1))
        (Nat.prime_of_mem_primeFactors (largest_mem (hterm hj).1))).mpr
      rcases lt_or_gt_of_ne hij with h | h
      · exact distinct_largest (hterm hi) (hterm hj) h
      · exact (distinct_largest (hterm hj) (hterm hi) h).symm
    · intro k hk
      exact (Nat.dvd_of_mem_primeFactors (largest_mem (hterm hk).1)).trans
        (Finset.dvd_lcm (f := fun x => x^2+1) (terms_subset N hk))
  have hpos : 0 < quadraticLcm N :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ _ => by positivity)
  rw [← Real.log_prod (fun k hk => Nat.cast_ne_zero.mpr (largest_pos (hterm hk).1).ne'),
    ← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun k hk => largest_pos (hterm hk).1)
  · exact_mod_cast Nat.le_of_dvd hpos hprod

/-- Passing from the global logarithmic scale to log(2k) costs at most 2N. -/
theorem weighted_sum_le_log_lcm (N : ℕ) (hN : 0 < N) :
    let w (k : ℕ) := Real.log ((k ^ 2 + 1).primeFactors.sup id : ℕ) / Real.log (2 * (k : ℝ))
    (∑ k ∈ (Finset.Icc 1 N).filter IsTerm, w k) * Real.log (2 * (N : ℝ)) ≤
      Real.log ((Finset.Icc 1 N).lcm (fun k => k ^ 2 + 1) : ℕ) + 2 * N := by
  let stormerIndices (N : ℕ) := (Finset.Icc 1 N).filter IsTerm
  let largest (k : ℕ) := (k ^ 2 + 1).primeFactors.sup id
  let quadraticLcm (N : ℕ) := (Finset.Icc 1 N).lcm (fun k => k ^ 2 + 1)
  let localExponent (k : ℕ) := Real.log (largest k) / Real.log (2 * (k : ℝ))
  change (∑ k ∈ stormerIndices N, localExponent k) * Real.log (2*(N:ℝ)) ≤
    Real.log (quadraticLcm N) + 2*N
  have terms_subset (N : ℕ) : stormerIndices N ⊆ Finset.Icc 1 N := by
    classical
    exact Finset.filter_subset _ _
  have log_scale_loss {N : ℕ} (hN : 0 < N) :
      ∑ k ∈ stormerIndices N, (Real.log N - Real.log k) ≤ (N:ℝ) := by
    have hsum : ∑ k ∈ Finset.Icc 1 N, Real.log (k:ℝ) = Real.log (N.factorial : ℝ) := by
      rw [← Real.log_prod (fun k hk => Nat.cast_ne_zero.mpr (by
        have := (Finset.mem_Icc.mp hk).1
        omega)), ← Nat.cast_prod, ← Finset.Ico_add_one_right_eq_Icc,
        Finset.prod_Ico_id_eq_factorial]
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (Real.log N - Real.log k) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (terms_subset N)
        intro k hk _
        obtain ⟨hk0, hle⟩ := Finset.mem_Icc.mp hk
        exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hle))
      _ ≤ (N:ℝ) := by
        rw [Finset.sum_sub_distrib, hsum]
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
        have hpi := Real.log_nonneg (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three])
        linarith [Stirling.le_log_factorial_stirling hN.ne']
  classical
  have hterm {k} (hk : k ∈ stormerIndices N) : IsTerm k := (Finset.mem_filter.mp hk).2
  calc
    _ = ∑ k ∈ stormerIndices N, localExponent k * Real.log (2*(N:ℝ)) := Finset.sum_mul ..
    _ ≤ ∑ k ∈ stormerIndices N, (Real.log (largest k) + 2 * (Real.log N - Real.log k)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk0 := (hterm hk).1
      have hle := (Finset.mem_Icc.mp (terms_subset N hk)).2
      have hd := sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hle) :
        Real.log (k:ℝ) ≤ Real.log (N:ℝ))
      have hw : localExponent k * Real.log (2*(k:ℝ)) = Real.log (largest k) :=
        div_mul_cancel₀ _ (log_base_pos hk0).ne'
      rw [Real.log_mul two_ne_zero (by exact_mod_cast hk0.ne')] at hw
      rw [Real.log_mul two_ne_zero (by exact_mod_cast hN.ne')]
      nlinarith only [hw, mul_nonneg (sub_nonneg.mpr (weight_le_two hk0)) hd]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (log_sum_le_lcm N) (mul_le_mul_of_nonneg_left (log_scale_loss hN) (by norm_num))

/-- Finite layer-cake identity for any weights in [1,2]. -/
theorem weightedDensity_eq_density_add_integral (S : Finset ℕ) (w : ℕ → ℝ) (N : ℕ)
    (hw : ∀ k ∈ S, w k ∈ Icc 1 2) :
    (∑ k ∈ S, w k) / N = (S.card : ℝ) / N +
      ∫ t in Ioo (1 : ℝ) 2, (∑ k ∈ S, (Iio (w k)).indicator (1 : ℝ → ℝ) t) / N := by
  have integral_slice {w : ℝ} (h1 : 1 ≤ w) (h2 : w ≤ 2) :
      (∫ t, (Iio w).indicator (1 : ℝ → ℝ) t ∂(volume.restrict (Ioo (1 : ℝ) 2))) = w-1 := by
    rw [integral_indicator_one measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio,
      Iio_inter_Ioo, min_eq_left h2, Real.volume_real_Ioo_of_le h1]
  classical
  rw [integral_div, integral_finsetSum]
  · simp_rw [← add_div]
    congr 1
    have hs : (∑ k ∈ S, ∫ t, (Iio (w k)).indicator (1 : ℝ → ℝ) t ∂(volume.restrict (Ioo (1 : ℝ) 2))) =
        ∑ k ∈ S, (w k - 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact integral_slice (hw k hk).1 (hw k hk).2
    rw [hs, Finset.sum_sub_distrib]
    simp
  · intro k _
    exact (integrable_const (μ := volume.restrict (Ioo (1 : ℝ) 2)) (1:ℝ)).indicator measurableSet_Iio

/-- The LCM bound and the smooth-value upper bounds imply the counting form of the conjecture. -/
theorem tendsto_stormerDensity (h1 : H1) (h2 : H2) :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter IsTerm).card : ℝ) / N)
      atTop (𝓝 (Real.log 2)) := by
  let stormerIndices (N : ℕ) := (Finset.Icc 1 N).filter IsTerm
  let largest (k : ℕ) := (k ^ 2 + 1).primeFactors.sup id
  let localExponent (k : ℕ) := Real.log (largest k) / Real.log (2 * (k : ℝ))
  let quadraticLcm (N : ℕ) := (Finset.Icc 1 N).lcm (fun k => k ^ 2 + 1)
  let smoothProportion (N : ℕ) (t : ℝ) :=
    (((Finset.Icc 1 N).filter (fun k => (largest k : ℝ) ≤ (N : ℝ)^t)).card : ℝ) / N
  let fixedTail (N : ℕ) (t : ℝ) :=
    (((Finset.Icc 1 N).filter (fun k => (N : ℝ)^t < (largest k : ℝ))).card : ℝ) / N
  let weightedDensity (N : ℕ) := (∑ k ∈ stormerIndices N, localExponent k) / N
  let stormerDensity (N : ℕ) := ((stormerIndices N).card : ℝ) / N
  let localTail (N : ℕ) (t : ℝ) :=
    (∑ k ∈ stormerIndices N, (Iio (localExponent k)).indicator (1 : ℝ → ℝ) t) / N
  let profile (t : ℝ) := Real.log 2 - Real.log t
  let capped (N : ℕ) (t : ℝ) := min (profile t) (localTail N t)
  change Tendsto stormerDensity atTop (𝓝 (Real.log 2))
  have moment_upper (h1 : H1) (b : ℝ) (hb : 1 < b) :
      ∀ᶠ N : ℕ in atTop, weightedDensity N < b := by
    let c := (1+b)/2
    have hc : 1 < c := by dsimp [c]; linarith
    have hcb : 0 < b-c := by dsimp [c]; linarith
    have hg : Tendsto (fun N : ℕ => Real.log (2*(N:ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
    filter_upwards [h1 c hc, (hg.const_div_atTop 2).eventually_lt_const hcb,
      eventually_ge_atTop (1:ℕ)] with N hL hsmall hN
    have hNr : (0:ℝ) < N := by exact_mod_cast hN
    have hlog := log_base_pos hN
    have hscale : Real.log (N:ℝ) ≤ Real.log (2*(N:ℝ)) := Real.log_le_log hNr (by linarith)
    have hL' : Real.log (quadraticLcm N) ≤ c * ((N:ℝ) * Real.log (2*(N:ℝ))) :=
      hL.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale hNr.le) (by linarith))
    have hbudget := (weighted_sum_le_log_lcm N hN).trans (add_le_add hL' (le_refl (2*(N:ℝ))))
    have hupper : weightedDensity N ≤ c + 2 / Real.log (2*(N:ℝ)) := by
      dsimp only [weightedDensity]
      rw [div_le_iff₀ hNr]
      apply (le_of_mul_le_mul_right (a := Real.log (2*(N:ℝ))) ?_ hlog)
      calc
        _ ≤ c*((N:ℝ)*Real.log (2*(N:ℝ))) + 2*N := hbudget
        _ = _ := by linear_combination -(N:ℝ) * (div_mul_cancel₀ (2:ℝ) hlog.ne')
    change 2 / Real.log (2*(N:ℝ)) < b-c at hsmall
    linarith
  have tail_eq_card (N : ℕ) (t : ℝ) :
      localTail N t = (((stormerIndices N).filter (fun k => t < localExponent k)).card : ℝ) / N := by
    simp [localTail, Set.indicator_apply, Finset.sum_boole]
  have fixed_le_tail {s t : ℝ} (ht : 1 < t) {N : ℕ} (hN : 0 < N)
      (hgap : t * Real.log (2*(N:ℝ)) ≤ s * Real.log N) : fixedTail N s ≤ localTail N t := by
    classical
    dsimp only [fixedTail]
    rw [tail_eq_card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card (show
      (Finset.Icc 1 N).filter (fun k => (N : ℝ)^s < (largest k : ℝ)) ⊆
        (stormerIndices N).filter (fun k => t < localExponent k) from by
      intro k hk
      obtain ⟨hI, hbig⟩ := Finset.mem_filter.mp hk
      obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hI
      have hkN : (2*(k : ℝ)) ≤ 2*N := by exact_mod_cast Nat.mul_le_mul_left 2 hle
      have hk0 : 0 < 2*(k : ℝ) := by positivity
      have hN0 : (0:ℝ) < N := by exact_mod_cast hN
      have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hN0 s) hbig
      rw [Real.log_rpow hN0] at hlog
      have hw : t < localExponent k := (lt_div_iff₀ (log_base_pos hpos)).mpr
        ((mul_le_mul_of_nonneg_left (Real.log_le_log hk0 hkN) (by linarith : 0 ≤ t)).trans_lt (hgap.trans_lt hlog))
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hI, (term_iff_weight hpos).mpr (ht.trans hw).le⟩, hw⟩)
  have fixed_add_smooth {N : ℕ} (hN : 0 < N) (t : ℝ) :
      fixedTail N t + smoothProportion N t = 1 := by
    dsimp only [fixedTail, smoothProportion]
    rw [← add_div, ← Nat.cast_add]
    have h := (Finset.Icc 1 N).card_filter_add_card_filter_not (fun k => (N:ℝ)^t < (largest k : ℝ))
    simp only [not_lt, Nat.card_Icc, Nat.add_sub_cancel] at h
    rw [h, div_self (by exact_mod_cast hN.ne')]
  have tail_lower (h2 : H2) {t c : ℝ} (ht : 1 < t) (ht2 : t < 2)
      (hc : c < profile t) : ∀ᶠ N : ℕ in atTop, c < localTail N t := by
    have ht0 := zero_lt_one.trans ht
    have hExp : t < Real.exp (Real.log 2 - c) := by
      apply (Real.log_lt_log_iff ht0 (Real.exp_pos _)).mp
      rw [Real.log_exp]
      dsimp [profile] at hc
      linarith
    obtain ⟨s, hts, hs⟩ := exists_between (lt_min ht2 hExp)
    have hs2 := hs.trans_le (min_le_left _ _)
    have hslog := Real.log_lt_log (ht0.trans hts) (hs.trans_le (min_le_right _ _))
    rw [Real.log_exp] at hslog
    have hd : 0 < s - t := sub_pos.mpr hts
    have hg := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (t * Real.log 2 / (s-t))
    filter_upwards [h2 s (ht.trans hts) hs2 (1-c) (by linarith), hg,
      eventually_ge_atTop (1:ℕ)] with N hsmooth hlog hN
    change smoothProportion N s < 1-c at hsmooth
    have hlarge : c < fixedTail N s := by linarith [fixed_add_smooth hN s]
    apply hlarge.trans_le (fixed_le_tail ht hN ?_)
    rw [Real.log_mul two_ne_zero (by exact_mod_cast (Nat.ne_of_gt hN))]
    change t * Real.log 2 / (s-t) ≤ Real.log N at hlog
    have := (div_le_iff₀ hd).mp hlog
    nlinarith
  have tail_le_density (N : ℕ) (t : ℝ) : localTail N t ≤ stormerDensity N := by
    rw [tail_eq_card]
    dsimp only [stormerDensity]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (Nat.cast_nonneg _)
  have tail_nonneg (N : ℕ) (t : ℝ) : 0 ≤ localTail N t := by
    rw [tail_eq_card]
    positivity
  have profile_integral :
      (∫ t, profile t ∂(volume.restrict (Ioo (1 : ℝ) 2))) = 1 - Real.log 2 := by
    change (∫ t in Ioo (1:ℝ) 2, Real.log 2 - Real.log t) = _
    rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Real.continuousOn_log.mono (by norm_num [Set.uIcc_of_le])).intervalIntegrable,
      intervalIntegral.integral_const, integral_log]
    simp
    ring
  have profile_bounds {t : ℝ} (ht : t ∈ Ioo (1:ℝ) 2) :
      0 ≤ profile t ∧ profile t ≤ 1 := by
    have ht0 : 0 < t := lt_trans zero_lt_one ht.1
    dsimp [profile]
    constructor
    · exact sub_nonneg.mpr (Real.log_le_log ht0 ht.2.le)
    · have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith [Real.log_nonneg ht.1.le]
  have tail_measurable (N : ℕ) : Measurable (localTail N) := by
    unfold localTail
    apply Measurable.div_const
    exact Finset.measurable_fun_sum _ fun k _ => measurable_one.indicator measurableSet_Iio
  have capped_measurable (N : ℕ) : Measurable (capped N) :=
    (measurable_const.sub Real.measurable_log).min (tail_measurable N)
  have capped_bound (N : ℕ) : ∀ᵐ t ∂(volume.restrict (Ioo (1 : ℝ) 2)), ‖capped N t‖ ≤ 1 := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact ae_of_all _ fun t ht => by
      obtain ⟨h0, h1⟩ := profile_bounds ht
      dsimp only [capped]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min h0 (tail_nonneg N t))]
      exact (min_le_left _ _).trans h1
  have integral_capped_tendsto (h2 : H2) :
      Tendsto (fun N => ∫ t, capped N t ∂(volume.restrict (Ioo (1 : ℝ) 2))) atTop (𝓝 (1 - Real.log 2)) := by
    rw [← profile_integral]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun N => (capped_measurable N).aestronglyMeasurable) (integrable_const _) capped_bound
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    apply ae_of_all
    intro t ht
    apply tendsto_order.mpr
    constructor
    · intro c hc
      filter_upwards [tail_lower h2 ht.1 ht.2 hc] with N hN
      exact lt_min hc hN
    · intro c hc
      exact Eventually.of_forall fun _ => (min_le_left _ _).trans_lt hc
  have integral_capped_le (N : ℕ) :
      (∫ t, capped N t ∂(volume.restrict (Ioo (1 : ℝ) 2))) ≤ ∫ t, localTail N t ∂(volume.restrict (Ioo (1 : ℝ) 2)) := by
    apply integral_mono
    · exact (integrable_const (μ := volume.restrict (Ioo (1 : ℝ) 2)) (1:ℝ)).mono'
        (capped_measurable N).aestronglyMeasurable (capped_bound N)
    · apply (integrable_const (μ := volume.restrict (Ioo (1 : ℝ) 2)) (stormerDensity N)).mono'
        (tail_measurable N).aestronglyMeasurable
      exact ae_of_all _ fun t => by simpa [Real.norm_eq_abs, abs_of_nonneg (tail_nonneg N t)] using tail_le_density N t
    · exact fun t => min_le_right _ _
  have hmoment (N : ℕ) : weightedDensity N = stormerDensity N +
      ∫ t in Ioo (1 : ℝ) 2, localTail N t := by
    apply weightedDensity_eq_density_add_integral (stormerIndices N) localExponent
    intro k hk
    have hterm : IsTerm k := (Finset.mem_filter.mp hk).2
    exact ⟨(term_iff_weight hterm.1).mp hterm, weight_le_two hterm.1⟩
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have hlt : 1 < min (2:ℝ) (Real.exp (Real.log 2 - c)) := lt_min (by norm_num)
      (Real.one_lt_exp_iff.mpr (by linarith))
    obtain ⟨t, htl, htr⟩ := exists_between hlt
    have ht2 := htr.trans_le (min_le_left _ _)
    have htExp := htr.trans_le (min_le_right _ _)
    have hlog := Real.log_lt_log (zero_lt_one.trans htl) htExp
    rw [Real.log_exp] at hlog
    filter_upwards [tail_lower h2 htl ht2 (c := c) (by dsimp [profile]; linarith)] with N hN
    exact hN.trans_le (tail_le_density N t)
  · intro b hb
    let ε := (b - Real.log 2) / 3
    have he : 0 < ε := by dsimp [ε]; linarith
    have hi := (integral_capped_tendsto h2).eventually_const_lt
      (show 1 - Real.log 2 - ε < 1 - Real.log 2 by linarith)
    filter_upwards [moment_upper h1 (1+ε) (by linarith), hi] with N hN hI
    have hbalance := hmoment N
    have hle := integral_capped_le N
    dsimp [ε] at hN hI
    linarith

private theorem nth_of_density {p : ℕ → Prop} [DecidablePred p] {d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun N : ℕ => (Nat.count p (N+1) : ℝ) / N) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (Nat.nth p (n-1) : ℝ) / n) atTop (𝓝 (1/d)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinf : (Set.ofPred p).Infinite := by
    intro hf
    have hsmall := (hnat.const_div_atTop (hf.toFinset.card : ℝ)).eventually_lt_const
      (show 0 < d / 2 by positivity)
    obtain ⟨N, hbig, hcap⟩ := ((h.eventually_const_lt (show d/2 < d by linarith)).and hsmall).exists
    exact (not_lt_of_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.count_le_card hf (N+1)))
      (Nat.cast_nonneg _))) (hcap.trans hbig)
  let A (n : ℕ) := Nat.nth p (n-1)
  have hA : Tendsto A atTop atTop :=
    (Nat.nth_strictMono hinf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  have hR : Tendsto (fun n : ℕ => (n:ℝ) / A n) atTop (𝓝 d) := by
    apply (h.comp hA).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    dsimp only [Function.comp_apply]
    rw [show Nat.count p (A n + 1) = n-1+1 from Nat.count_nth_succ_of_infinite hinf _,
      Nat.sub_add_cancel hn]
  simpa [one_div] using hR.inv₀ hd.ne'

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005528.main := by
  classical
  intro h1 h2
  apply nth_of_density (Real.log_pos (by norm_num))
  have heq (N : ℕ) : (((Finset.Icc 1 N).filter IsTerm).card : ℝ) / N = (Nat.count IsTerm (N+1) : ℝ) / N := by
    rw [Nat.count_eq_card_filter_range]
    have hs : (Finset.Icc 1 N).filter IsTerm = (Finset.range (N+1)).filter IsTerm := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2⟩⟩
    rw [hs]
  exact (tendsto_stormerDensity h1 h2).congr heq

end

end OMA.R_oeis_a005528_R2
