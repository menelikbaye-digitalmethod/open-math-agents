import OMAStatements.S_oeis_a133205

namespace SemiprimeSummatory

open Filter Finset OMA.S_oeis_a133205

private def intervalPrimes (t : ℕ) : Finset ℕ := (64 * t).primesLE \ t.primesLE

private theorem prime_lower :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) / 4) / Real.log n ≤ n.primeCounting := by
  have hlogR : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / 8 : ℝ) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by norm_num)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    have H := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using H
  have hlog := hnat.eventually hlogR
  filter_upwards [hlog, eventually_ge_atTop (2 : ℕ)] with n hn h2
  have hN : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hN
  have hn0' : 0 ≤ (n : ℝ) + 1 := by positivity
  have hn' : Real.log ((n : ℝ) + 1) ≤ (n + 1) / 8 := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs, abs_of_nonneg hn0', div_eq_mul_inv, mul_comm] using hn
  have hhalf := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
  norm_num at hhalf
  have hp := Chebyshev.pi_ge n
  apply le_trans _ hp
  apply (div_le_div_iff_of_pos_right hl).mpr
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private theorem prime_upper :
    ∀ᶠ n : ℕ in atTop, (n.primeCounting : ℝ) ≤ 3 * n / Real.log n := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : 0 < (1 : ℝ)))
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with n hn h2
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hl4 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
  have hle : Real.log 4 + 1 ≤ 3 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num at hl4 ⊢
    linarith
  simp only [Nat.floor_natCast] at hn
  exact hn.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)) hl)

private theorem interval_lower :
    ∀ᶠ t : ℕ in atTop, (t : ℝ) / Real.log ((64 * t : ℕ) : ℝ) ≤ (intervalPrimes t).card := by
  have hmul : Tendsto (fun t : ℕ => 64 * t) atTop atTop :=
    tendsto_atTop_mono (fun t => by change t ≤ 64 * t; omega) tendsto_id
  filter_upwards [hmul.eventually prime_lower, prime_upper, eventually_ge_atTop (64 : ℕ)]
    with t hl hu ht
  let n := 64 * t
  have hn : (n : ℝ) = 64 * (t : ℝ) := by simp [n]
  have htl : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hnl : 0 < Real.log (n : ℝ) := Real.log_pos (by
    have : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
    rw [hn]
    linarith)
  have hlog : Real.log (n : ℝ) ≤ 2 * Real.log t := by
    rw [hn, Real.log_mul (by norm_num) (by positivity)]
    have H := Real.log_le_log (by norm_num : (0 : ℝ) < 64) (show (64 : ℝ) ≤ t by exact_mod_cast ht)
    linarith
  have hu' : (t.primeCounting : ℝ) ≤ 6 * (t : ℝ) / Real.log n := by
    apply hu.trans
    apply (div_le_div_iff₀ htl hnl).2
    have hmul' := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 3 * t by positivity)
    nlinarith
  have hsub : t.primesLE ⊆ n.primesLE := by
    intro p hp
    obtain ⟨hp0, hp1⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp0.trans (by dsimp [n]; omega), hp1⟩
  have hc : ((intervalPrimes t).card : ℝ) = (n.primeCounting : ℝ) - t.primeCounting := by
    unfold intervalPrimes
    change (((n.primesLE \ t.primesLE).card : ℕ) : ℝ) = _
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    simp [Nat.primesLE_card_eq_primeCounting]
  change (t : ℝ) / Real.log n ≤ _
  change ((n : ℝ) / 4) / Real.log n ≤ _ at hl
  rw [hc]
  have hl' : 16 * ((t : ℝ) / Real.log n) ≤ n.primeCounting := by
    convert hl using 1
    rw [hn]
    ring
  have hh' : 6 * (t : ℝ) / Real.log n = 6 * ((t : ℝ) / Real.log n) := by ring
  rw [hh'] at hu'
  have hpos : 0 ≤ (t : ℝ) / Real.log n := by positivity
  linarith

private theorem prime_pair_a {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    a (p * q) = (p * (p + 1) / 2) * (q * (q + 1) / 2) := by
  rw [a, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization]
  simp [hne, Ne.symm hne, Finsupp.single_apply]

private theorem triangular_lower (p : ℕ) (hp : 1 ≤ p) :
    p ^ 2 ≤ 3 * (p * (p + 1) / 2) := by
  have h := Nat.mod_add_div (p * (p + 1)) 2
  have hm := Nat.mod_lt (p * (p + 1)) (show 0 < 2 by decide)
  nlinarith

private theorem member_interval {q t : ℕ} (h : q ∈ intervalPrimes t) :
    q.Prime ∧ t < q ∧ q ≤ 64 * t := by
  obtain ⟨hm, hn⟩ := mem_sdiff.mp h
  obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hm
  exact ⟨hp, lt_of_not_ge (fun hle' => hn (Nat.mem_primesLE.mpr ⟨hle',hp⟩)), hle⟩

private theorem reciprocal_lower (C : ℝ) :
    ∃ M : ℕ, C ≤ ∑ p ∈ (range M).filter Nat.Prime, (1 : ℝ) / p := by
  let f (n : ℕ) : ℝ := Set.indicator {p : ℕ | p.Prime} (fun n => 1 / (n : ℝ)) n
  have hpos (n : ℕ) : 0 ≤ f n := Set.indicator_nonneg (fun _ _ => by positivity) _
  have H := (not_summable_iff_tendsto_nat_atTop_of_nonneg hpos).mp
    (show ¬ Summable f from not_summable_one_div_on_primes)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp H C)
  exact ⟨M, by simpa [f, Set.indicator, sum_filter] using hM M le_rfl⟩

/-- Each small prime is paired with primes between N/(64p) and N/p.
The two groups of primes are disjoint, so each product counts once.
The denominator 2359296 is 9 * 64^3. -/
private theorem sum_lower {M N : ℕ} (hN : 1 < N) (t : ℕ → ℕ)
    (hid : ∀ p ∈ (range M).filter Nat.Prime, 64 * p * t p = N)
    (ht : ∀ p ∈ (range M).filter Nat.Prime, M ≤ t p ∧ 1 < t p ∧
      (t p : ℝ) / Real.log ((64 * t p : ℕ) : ℝ) ≤ (intervalPrimes (t p)).card) :
    ((N : ℝ)^3 / Real.log N) / 2359296 *
        (∑ p ∈ (range M).filter Nat.Prime, (1 : ℝ) / p) ≤
      ∑ k ∈ Icc 1 N, (a k : ℝ) := by
  let s := (range M).filter Nat.Prime
  let Pairs := s.sigma (fun p => intervalPrimes (t p))
  let prod (z : Σ _ : ℕ, ℕ) := z.1 * z.2
  have hparts (z : Σ _ : ℕ, ℕ) (hz : z ∈ Pairs) :
      z.1.Prime ∧ z.2.Prime ∧ z.1 < M ∧ M < z.2 ∧ t z.1 < z.2 ∧ z.2 ≤ 64 * t z.1 := by
    obtain ⟨hs,hq⟩ := mem_sigma.mp hz
    obtain ⟨hlt,hp⟩ := mem_filter.mp hs
    obtain ⟨hq, htq, hqhi⟩ := member_interval hq
    exact ⟨hp,hq,mem_range.mp hlt,(ht z.1 hs).1.trans_lt htq,htq,hqhi⟩
  have hinj : Set.InjOn prod (↑Pairs : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy he
    obtain ⟨px,qx⟩ := x
    obtain ⟨py,qy⟩ := y
    obtain ⟨hpx,hqx,hpxM,_,_,_⟩ := hparts ⟨px,qx⟩ hx
    obtain ⟨hpy,hqy,_,hMqy,_,_⟩ := hparts ⟨py,qy⟩ hy
    change px * qx = py * qy at he
    have hd : px ∣ py * qy := he ▸ Nat.dvd_mul_right px qx
    have hpp : px = py := by
      rcases hpx.dvd_mul.mp hd with h | h
      · exact ((hpy.dvd_iff_eq hpx.ne_one).mp h).symm
      · have hbad := (hqy.dvd_iff_eq hpx.ne_one).mp h
        omega
    subst py
    have hf := Nat.eq_of_mul_eq_mul_left hpx.pos he
    subst qy
    rfl
  have hsub : Pairs.image prod ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    obtain ⟨hp,hq,_,_,_,hhi⟩ := hparts z hz
    have hsz := hid z.1 (mem_sigma.mp hz).1
    apply mem_Icc.mpr
    refine ⟨Nat.mul_pos hp.pos hq.pos, ?_⟩
    rw [← hsz]
    change z.1 * z.2 ≤ _
    convert Nat.mul_le_mul_left z.1 hhi using 1
    ac_rfl
  let w := (N : ℝ)^2 / (9 * 64^2)
  let d := (N : ℝ) / 64 / Real.log N
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hval (p : ℕ) (hp : p ∈ s) (q : ℕ) (hq : q ∈ intervalPrimes (t p)) :
      w ≤ (a (p*q) : ℝ) := by
    obtain ⟨hp',hq',hM,hMq,hlo,_⟩ := hparts ⟨p,q⟩ (mem_sigma.mpr ⟨hp,hq⟩)
    have hmul : N ≤ 64 * (p*q) := by
      rw [← hid p hp, mul_assoc]
      exact Nat.mul_le_mul_left _ (by simpa [mul_assoc] using (Nat.mul_le_mul_left p hlo.le))
    have htri : (p*q)^2 ≤ 9 * a (p*q) := by
      rw [mul_pow, prime_pair_a hp' hq' (by omega)]
      calc
        _ ≤ (3 * (p * (p + 1) / 2)) * (3 * (q * (q + 1) / 2)) :=
          Nat.mul_le_mul (triangular_lower p hp'.one_le) (triangular_lower q hq'.one_le)
        _ = _ := by ring
    apply (div_le_iff₀ (by norm_num : 0 < (9 * 64^2 : ℝ))).2
    have hbound : N^2 ≤ (9 * 64^2) * a (p*q) := calc
      _ ≤ (64*(p*q))^2 := Nat.pow_le_pow_left hmul 2
      _ = 64^2 * (p*q)^2 := mul_pow _ _ _
      _ ≤ _ := by rw [show 9 * 64^2 * a (p*q) = 64^2 * (9 * a (p*q)) by ring]; gcongr
    exact_mod_cast (show N^2 ≤ a (p*q) * (9 * 64^2) by simpa only [mul_comm] using hbound)
  have hcard (p : ℕ) (hp : p ∈ s) :
      d * (1 / (p : ℝ)) ≤ (intervalPrimes (t p)).card := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
    have htp : (1 : ℝ) < t p := by exact_mod_cast (ht p hp).2.1
    have hprod : 64 * (p : ℝ) * (t p : ℝ) = N := by exact_mod_cast hid p hp
    have hlogpos : 0 < Real.log ((64 * t p : ℕ) : ℝ) := by
      apply Real.log_pos
      push_cast
      linarith
    have hlogle : Real.log ((64*t p : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
      have hp' : 1 ≤ p := (mem_filter.mp hp).2.one_le
      apply Real.log_le_log (by push_cast; positivity)
      exact_mod_cast (show 64 * t p ≤ N by
        rw [← hid p hp, mul_assoc]
        simpa [mul_assoc] using Nat.mul_le_mul_left 64 (Nat.mul_le_mul_right (t p) hp'))
    calc
      _ = (t p : ℝ) / Real.log N := by
        dsimp [d]
        rw [← hprod]
        field_simp
      _ ≤ (t p : ℝ) / Real.log ((64 * t p : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogpos hlogle
      _ ≤ _ := (ht p hp).2.2
  calc
    _ = w * (d * (∑ p ∈ s, (1 : ℝ) / p)) := by
      dsimp [w, d, s]
      ring
    _ = ∑ p ∈ s, w * (d * (1 / (p : ℝ))) := by simp only [mul_sum]
    _ ≤ ∑ p ∈ s, ∑ q ∈ intervalPrimes (t p), (a (p*q) : ℝ) := by
      apply sum_le_sum
      intro p hp
      calc
        _ ≤ w * (intervalPrimes (t p)).card := mul_le_mul_of_nonneg_left (hcard p hp) hw
        _ = ∑ _q ∈ intervalPrimes (t p), w := by simp [mul_comm]
        _ ≤ _ := sum_le_sum (fun q hq => hval p hp q hq)
    _ = ∑ z ∈ Pairs, (a (prod z) : ℝ) := by rw [sum_sigma']
    _ = ∑ k ∈ Pairs.image prod, (a k : ℝ) := (sum_image (f := fun k => (a k : ℝ)) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem disproof :
    ¬ Asymptotics.IsBigO atTop
      (fun n : ℕ => ∑ k ∈ Icc 1 n, (a k : ℝ))
      (fun n : ℕ => (n : ℝ)^3 / Real.log n) := by
  intro h
  obtain ⟨C, hC, hCb⟩ := h.exists_pos
  obtain ⟨U, hU⟩ := eventually_atTop.mp hCb.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp interval_lower
  obtain ⟨M, hM⟩ := reciprocal_lower (2359296 * (C + 1))
  let s := (range M).filter Nat.Prime
  let L := ∏ p ∈ s, p
  have hL : 0 < L := prod_pos (fun p hp => (mem_filter.mp hp).2.pos)
  let r := max (max U T) (max M 2)
  let N := 64 * L * r
  let t (p : ℕ) := (L / p) * r
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hNr : r ≤ N := by
    dsimp [N]
    have : 1 ≤ 64 * L := Nat.succ_le_of_lt (Nat.mul_pos (by decide) hL)
    simpa using Nat.mul_le_mul_right r this
  have hN : 1 < N := by omega
  have hid (p : ℕ) (hp : p ∈ s) : 64 * p * t p = N := by
    have hpd : p ∣ L := dvd_prod_of_mem _ hp
    have he := Nat.mul_div_cancel' hpd
    dsimp [t, N]
    calc
      _ = 64 * (p * (L / p)) * r := by ac_rfl
      _ = _ := by rw [he]
  have ht (p : ℕ) (hp : p ∈ s) : r ≤ t p := by
    have hpd : p ∣ L := dvd_prod_of_mem _ hp
    have hp0 := (mem_filter.mp hp).2.pos
    have h1 : 1 ≤ L / p := Nat.div_pos (Nat.le_of_dvd hL hpd) hp0
    dsimp [t]
    simpa using Nat.mul_le_mul_right r h1
  have hbound := sum_lower hN t hid (fun p hp => by
    have hp' := ht p hp
    exact ⟨by dsimp [r] at hp'; omega, by omega, hT _ (by dsimp [r] at hp'; omega)⟩)
  have hfac : 0 < (N : ℝ)^3 / Real.log (N : ℝ) :=
    div_pos (by positivity) (Real.log_pos (by exact_mod_cast hN))
  have hmul := mul_le_mul_of_nonneg_left hM
    (show 0 ≤ ((N : ℝ)^3 / Real.log (N : ℝ)) / 2359296 by positivity)
  have hlower :
      (C + 1) * ((N : ℝ)^3 / Real.log (N : ℝ)) ≤ ∑ k ∈ Icc 1 N, (a k : ℝ) := by
    calc
      _ = ((N : ℝ)^3 / Real.log (N : ℝ)) / 2359296 * (2359296 * (C + 1)) := by ring
      _ ≤ _ := hmul.trans hbound
  have hNbound := hU N (by dsimp [r] at hNr; omega)
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ∑ k ∈ Icc 1 N, (a k : ℝ) by positivity),
    abs_of_pos hfac] at hNbound
  linarith

end SemiprimeSummatory

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a133205.main) := SemiprimeSummatory.disproof
