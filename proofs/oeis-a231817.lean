import OMAStatements.S_oeis_a231817

/-! A zero digit in `n` kills the digit product because `n` is one of its own
divisors. Deleting the last digit leaves at most nine choices at each step
for the exceptional integers. -/

open Finset Filter OMA.S_oeis_a231817

private def zeroFree (k : ℕ) : Finset ℕ :=
  (range (10 ^ k)).filter (fun n => 0 ∉ Nat.digits 10 n)

private theorem count_zeroFree (k : ℕ) : (zeroFree k).card + 1 ≤ 2 * 9 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hmap : ((zeroFree (k + 1)).erase 0).card ≤
        ((zeroFree k) ×ˢ Ico 1 10).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n / 10, n % 10))
      · intro n hn
        obtain ⟨hn0, hn⟩ := mem_erase.mp hn
        obtain ⟨hnlt, hd⟩ := mem_filter.mp hn
        have hnlt' : n < 10 ^ k * 10 := by simpa [pow_succ] using hnlt
        rw [Nat.digits_eq_cons_digits_div (by decide) hn0] at hd
        simp only [List.mem_cons, not_or] at hd
        apply mem_product.mpr
        constructor
        · exact mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide)).mpr hnlt'), hd.2⟩
        · exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (Ne.symm hd.1), Nat.mod_lt _ (by decide)⟩
      · intro n hn m hm h
        have hq := congrArg Prod.fst h
        have hr := congrArg Prod.snd h
        dsimp at hq hr
        omega
    have hmem : 0 ∈ zeroFree (k + 1) := by simp [zeroFree]
    rw [card_erase_of_mem hmem, card_product, Nat.card_Ico] at hmap
    simp only [pow_succ]
    omega

private theorem count_exceptions (N : ℕ) :
    exceptions N ≤ 18 * 9 ^ Nat.log 10 N := by
  classical
  let k := Nat.log 10 N
  have hcard : exceptions N ≤ (zeroFree (k + 1)).card := by
    apply card_le_card
    intro n hn
    obtain ⟨hn, hex⟩ := mem_filter.mp hn
    obtain ⟨hnpos, hnle⟩ := mem_Icc.mp hn
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (hnle.trans_lt (Nat.lt_pow_succ_log_self (by decide) N)), ?_⟩
    intro hd
    apply hex
    refine ⟨0, ?_⟩
    exact Finset.prod_eq_zero (Nat.mem_divisors_self n (by omega)) (List.prod_eq_zero hd)
  have hc := count_zeroFree (k + 1)
  rw [pow_succ] at hc
  change exceptions N ≤ 18 * 9 ^ k
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a231817.main := by
  have hlog : Tendsto (Nat.log 10) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (10 ^ k)] with N hN
    exact Nat.le_log_of_pow_le (by decide) hN
  have hpow : Tendsto (fun N : ℕ => (9 / 10 : ℝ) ^ Nat.log 10 N) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hlog
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _
    (show Tendsto (fun N : ℕ => 18 * (9 / 10 : ℝ) ^ Nat.log 10 N) atTop (nhds 0) by
      simpa using hpow.const_mul 18)
  filter_upwards [eventually_ge_atTop 1] with N hN
  let k := Nat.log 10 N
  have hnum : (exceptions N : ℝ) ≤ 18 * (9 : ℝ) ^ k := by
    exact_mod_cast count_exceptions N
  have hden : (10 : ℝ) ^ k ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 10 (by omega : N ≠ 0)
  calc
    (exceptions N : ℝ) / N ≤ (18 * (9 : ℝ) ^ k) / (10 : ℝ) ^ k :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 18 * (9 / 10 : ℝ) ^ k := by rw [div_pow]; ring
