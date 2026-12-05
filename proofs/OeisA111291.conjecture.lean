import FormalConjectures.OEIS.«111291»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! Shorter proof of Colton's asymptotic lower bound for refactorable numbers. -/

open Nat Finset Filter Topology OeisA111291

theorem OMA.solution : type_of% @OeisA111291.conjecture := by
  classical
  have ht : Tendsto (fun k => ∑ p ∈ range k, Set.indicator {p : ℕ | p.Prime} (fun p : ℕ => (1 : ℝ) / p) p) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _).mp
      not_summable_one_div_on_primes
  obtain ⟨B, hB⟩ := ((tendsto_atTop.mp ht) 513).exists
  have hsum : (513 : ℝ) ≤ ∑ p ∈ B.primesBelow, 1 / (p : ℝ) := by
    simpa [Nat.primesBelow_eq_filter_range, sum_filter, Set.indicator_apply] using hB
  let s := B.primesBelow.erase 2
  have hs : ∀ p ∈ s, p.Prime ∧ 2 < p ∧ p ≤ B := fun p hp => by
    obtain ⟨hne, hm⟩ := mem_erase.mp hp
    obtain ⟨hlt, hpr⟩ := mem_primesBelow.mp hm
    exact ⟨hpr, lt_of_le_of_ne hpr.two_le hne.symm, hlt.le⟩
  have hw : (512 : ℝ) ≤ ∑ p ∈ s, 1 / (p : ℝ) := by
    dsimp only [s]
    by_cases h2 : 2 ∈ B.primesBelow
    · rw [← sum_erase_add _ _ h2] at hsum; norm_num at hsum; simp only [one_div]; linarith
    · rw [erase_eq_of_notMem h2]; linarith
  have hfixed (p : ℕ) (hp : 0 < p) : ∀ᶠ x : ℝ in atTop,
      x / (1024 * p * Real.log x) ≤ ((primeCounting (⌊x⌋₊ / (128 * p)) - primeCounting B : ℕ) : ℝ) := by
    set D : ℝ := 128 * p; set b : ℝ := (primeCounting B : ℝ)
    have hD : 2 ≤ D := by dsimp [D]; exact_mod_cast (show 2 ≤ 128 * p by omega)
    have hD0 : 0 < D := by linarith
    have hC0 : 0 < 8 * D * (b + 1) := by positivity
    have hlim : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsm : ∀ᶠ x : ℝ in atTop, Real.log x / x < 1 / (8 * D * (b + 1)) :=
      hlim.eventually (eventually_lt_nhds (one_div_pos.mpr hC0))
    filter_upwards [eventually_ge_atTop (2 * D), hsm] with x hx hsmx
    set y := x / D
    have hy : 2 ≤ y := (le_div_iff₀ hD0).mpr hx
    have hyx : y + 2 ≤ x := by nlinarith [div_mul_cancel₀ x hD0.ne']
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
    have herr : (b + 1) * Real.log x ≤ y / 8 := by
      have := (div_lt_div_iff₀ (by linarith : 0 < x) hC0).mp hsmx
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), le_div_iff₀ hD0]; linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnum : y / 8 + b * Real.log x ≤ (y - 1) * Real.log 2 - Real.log (y + 2) := by
      have := Real.log_le_log (by linarith : 0 < y + 2) hyx
      nlinarith
    have hcnt : x / (1024 * p * Real.log x) + b ≤ (primeCounting (⌊x⌋₊ / (128 * p)) : ℝ) := calc
      _ = (y / 8 + b * Real.log x) / Real.log x := by
          rw [add_div, mul_div_cancel_right₀ _ hlogx.ne']; dsimp [y, D]; ring
      _ ≤ ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log x := div_le_div_of_nonneg_right hnum hlogx.le
      _ ≤ ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y :=
          div_le_div_of_nonneg_left (by linarith [mul_nonneg (show 0 ≤ b by positivity) hlogx.le])
            hlogy (Real.log_le_log (by linarith) (by linarith))
      _ ≤ _ := by
          have hf : ⌊y⌋₊ = ⌊x⌋₊ / (128 * p) := by
            simpa [y, D, Nat.cast_mul, Nat.cast_ofNat] using Nat.floor_div_natCast x (128 * p)
          simpa [hf] using Chebyshev.pi_ge' (show 1 < y by linarith)
    have hle : primeCounting B ≤ primeCounting (⌊x⌋₊ / (128 * p)) :=
      Nat.cast_le.mp ((le_add_of_nonneg_left (div_nonneg (by linarith) (by positivity))).trans hcnt)
    rw [Nat.cast_sub hle]; linarith
  filter_upwards [(eventually_all_finset s).2 fun p hp => hfixed p (hs p hp).1.pos,
    eventually_ge_atTop (2 : ℝ)] with x hxe hx
  rw [countRefactorable, dif_pos (by linarith : x ≥ 1), Int.toNat_natCast]
  have hcnt : (∑ p ∈ s, (primeCounting (⌊x⌋₊ / (128 * p)) - primeCounting B)) ≤ countRefactorableNat ⌊x⌋₊ := by
    let ch (p : ℕ) := primesLE (⌊x⌋₊ / (128 * p)) \ primesLE B
    have hch {p q : ℕ} (hq : q ∈ ch p) : q.Prime ∧ B < q ∧ q ≤ ⌊x⌋₊ / (128 * p) := by
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hq
      obtain ⟨hle, hqp⟩ := mem_primesLE.mp h1
      exact ⟨hqp, lt_of_not_ge fun h => h2 (mem_primesLE.mpr ⟨h, hqp⟩), hle⟩
    refine (sum_le_sum fun p _ => ?_).trans <| (card_sigma s ch).symm.le.trans <|
      card_le_card_of_injOn (fun z : Sigma fun _ : ℕ => ℕ => 128 * z.1 * z.2) ?_ ?_
    · rw [← primesLE_card_eq_primeCounting, ← primesLE_card_eq_primeCounting, card_sdiff]
      exact Nat.sub_le_sub_left (card_le_card inter_subset_left) _
    · rintro ⟨p, q⟩ hz
      obtain ⟨hps, hqs⟩ := mem_sigma.mp hz
      obtain ⟨hp, hp2, hpB⟩ := hs p hps
      obtain ⟨hq, hBq, hqn⟩ := hch hqs
      have hpq : p < q := hpB.trans_lt hBq
      have hc1 : (128 : ℕ).Coprime p := ((coprime_primes prime_two hp).mpr (by omega)).pow_left 7
      have hc2 : (128 : ℕ).Coprime q := ((coprime_primes prime_two hq).mpr (by omega)).pow_left 7
      have href : (128 * p * q).IsRefactorable := by
        refine ⟨Nat.succ_le_of_lt (by have := hp.pos; have := hq.pos; positivity), ?_⟩
        rw [Coprime.card_divisors_mul (hc2.mul_left ((coprime_primes hp hq).mpr hpq.ne)),
          Coprime.card_divisors_mul hc1, hp.divisors, hq.divisors,
          card_pair hp.ne_one.symm, card_pair hq.ne_one.symm, show (128 : ℕ).divisors.card = 8 by decide]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 8 * 2 * 2 ∣ 128) p) q
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨href.1, ?_⟩, href⟩
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by have := hp.pos; positivity)).mp hqn
    · rintro ⟨p, q⟩ hz ⟨p', q'⟩ hz' h
      obtain ⟨hps, _⟩ := mem_sigma.mp hz; obtain ⟨hps', hqs'⟩ := mem_sigma.mp hz'
      obtain ⟨hp, _, hpB⟩ := hs p hps; obtain ⟨hp', _, _⟩ := hs p' hps'; obtain ⟨hq', hBq', _⟩ := hch hqs'
      have heq : p * q = p' * q' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 128) (by simpa [Nat.mul_assoc] using h)
      have hp_eq : p = p' := by
        rcases hp.dvd_mul.mp (heq ▸ dvd_mul_right p q) with h1 | h2
        · exact (prime_dvd_prime_iff_eq hp hp').mp h1
        · have := (prime_dvd_prime_iff_eq hp hq').mp h2; omega
      subst hp_eq
      exact Sigma.ext rfl (heq_of_eq (Nat.eq_of_mul_eq_mul_left hp.pos heq))
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  calc x / (2 * Real.log x) = x / (1024 * Real.log x) * 512 := by ring
    _ ≤ x / (1024 * Real.log x) * ∑ p ∈ s, 1 / (p : ℝ) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = ∑ p ∈ s, x / (1024 * p * Real.log x) := by rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ p ∈ s, ((primeCounting (⌊x⌋₊ / (128 * p)) - primeCounting B : ℕ) : ℝ) := sum_le_sum hxe
    _ ≤ _ := by exact_mod_cast hcnt
