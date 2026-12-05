import OMAStatements.S_oeis_a358268

/-!
# Odd non-Mersenne bases for A358268

The least witness is odd because removing a factor of two preserves the
weights of the base and its power. For any integer x ≥ 0, the integer with
binWeight x many consecutive low bits equal to one is at most x. This gives
2 ^ binWeight x ≤ x + 1 and excludes every Mersenne base for exponents ≥ 2.
-/

-- Credit: @pRizz

namespace OMA.R_oeis_a358268_R2

open OMA.S_oeis_a358268 Filter

private theorem weight_digits_step {x : ℕ} (hx : 0 < x) :
    binWeight x = x % 2 + binWeight (x / 2) := by
  unfold binWeight
  rw [Nat.digits_def' (by decide : 1 < (2 : ℕ)) hx, List.sum_cons]

/-- The least number with a given binary weight has all its one bits at the bottom. -/
theorem pow_weight_le_succ (x : ℕ) : 2 ^ binWeight x ≤ x + 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx, binWeight]
    have hxpos := Nat.pos_of_ne_zero hx
    have hdiv := ih _ (Nat.div_lt_self hxpos (by decide : 1 < 2))
    rw [weight_digits_step hxpos]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h | h
    · simp only [h, zero_add]
      exact hdiv.trans (by omega)
    · rw [h, pow_add, pow_one]
      omega

theorem weight_mersenne (e : ℕ) : binWeight (2 ^ e - 1) = e := by
  induction e with
  | zero => simp [binWeight]
  | succ e ih =>
    have hpos : 0 < (2 : ℕ) ^ e := by positivity
    have heq : 2 ^ e.succ - 1 = 2 * (2 ^ e - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [heq, weight_digits_step (by omega)]
    have hmod : (2 * ((2 : ℕ) ^ e - 1) + 1) % 2 = 1 := by omega
    have hdiv : (2 * ((2 : ℕ) ^ e - 1) + 1) / 2 = 2 ^ e - 1 := by omega
    rw [hmod, hdiv, ih]
    omega

theorem mersenne_not_witness {e n : ℕ} (he : 0 < e) (hn : 2 ≤ n) :
    binWeight ((2 ^ e - 1) ^ n) ≠ n * binWeight (2 ^ e - 1) := by
  let k := 2 ^ e - 1
  have hk : 0 < k := by
    have : 1 < (2 : ℕ) ^ e := one_lt_pow₀ (by decide) (by omega)
    omega
  have hk1 : k + 1 = 2 ^ e := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  intro h
  change binWeight (k ^ n) = n * binWeight k at h
  have hweight : binWeight k = e := weight_mersenne e
  have hle := pow_weight_le_succ (k ^ n)
  rw [h, hweight, mul_comm n e, pow_mul, ← hk1] at hle
  have hlt : k ^ n + 1 < (k + 1) ^ n := by
    cases n with
    | zero => omega
    | succ m =>
      have hm : m ≠ 0 := by omega
      have hpow : k ^ m + 1 ≤ (k + 1) ^ m := by
        simpa using (pow_add_pow_le (n := m) (Nat.zero_le k) (Nat.zero_le 1) hm)
      rw [pow_succ, pow_succ]
      calc
        k ^ m * k + 1 < (k ^ m + 1) * (k + 1) := by
          nlinarith [pow_pos hk m]
        _ ≤ _ := Nat.mul_le_mul_right _ hpow
  exact (not_lt_of_ge hle) hlt

private theorem weight_shift {k : ℕ} (hk : 0 < k) (e : ℕ) :
    binWeight (2 ^ e * k) = binWeight k := by
  simp [binWeight, Nat.digits_base_pow_mul (by decide : 1 < (2 : ℕ)) hk]

private theorem least_witness_odd {n : ℕ}
    (hw : 0 < a n ∧ binWeight ((a n) ^ n) = n * binWeight (a n)) : Odd (a n) := by
  by_contra hn
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn)
  have hkpos : 0 < k := by omega
  have hvalid := hw.2
  have htwo : binWeight (2 * k) = binWeight k := by simpa using weight_shift hkpos 1
  rw [hk, mul_pow, weight_shift (pow_pos hkpos n) n, htwo] at hvalid
  have hle : a n ≤ k := Nat.sInf_le ⟨hkpos, hvalid⟩
  omega

/-- The minimum is defined by a nonempty witness set for every sufficiently large exponent. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 0 < k ∧ binWeight (k ^ n) = n * binWeight k

/-- Every fixed odd non-Mersenne base eventually ceases to be a witness. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → (∀ e : ℕ, k + 1 ≠ 2 ^ e) →
    ∀ᶠ n : ℕ in atTop, binWeight (k ^ n) ≠ n * binWeight k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358268.main := by
  intro h1 h2
  apply tendsto_atTop.2
  intro B
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range B,
      Odd k → (∀ e : ℕ, k + 1 ≠ 2 ^ e) → binWeight (k ^ n) ≠ n * binWeight k := by
    apply (eventually_all_finset _).2
    intro k _
    by_cases hk : Odd k ∧ ∀ e : ℕ, k + 1 ≠ 2 ^ e
    · filter_upwards [h2 k hk.1 hk.2] with n hn
      exact fun _ _ => hn
    · exact Eventually.of_forall fun _ ho hm => (hk ⟨ho, hm⟩).elim
  filter_upwards [h1, hsmall, eventually_ge_atTop (2 : ℕ)] with n hn hs hn2
  have hw : 0 < a n ∧ binWeight ((a n) ^ n) = n * binWeight (a n) := Nat.sInf_mem hn
  have hodd := least_witness_odd hw
  have hmersenne (e : ℕ) : a n + 1 ≠ 2 ^ e := by
    intro he
    have he' : 0 < e := by
      by_contra h
      have : e = 0 := by omega
      simp [this] at he
      omega
    have hbase : a n = 2 ^ e - 1 := by omega
    exact mersenne_not_witness he' hn2 (hbase ▸ hw.2)
  by_contra! hB
  exact hs (a n) (Finset.mem_range.mpr hB) hodd hmersenne hw.2

theorem necessary_conditions (h : Filter.Tendsto a atTop atTop) : H1 ∧ H2 := by
  constructor
  · filter_upwards [h.eventually_ge_atTop 1] with n hn
    by_contra hnone
    have hempty : {k : ℕ | 0 < k ∧ binWeight (k ^ n) = n * binWeight k} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun k hk => hnone ⟨k, hk⟩
    simp [a, hempty] at hn
  · intro k hk _
    have hkpos : 0 < k := by
      obtain ⟨j, hj⟩ := hk
      omega
    filter_upwards [h.eventually_ge_atTop (k + 1)] with n hn
    intro hw
    have hle : a n ≤ k := Nat.sInf_le ⟨hkpos, hw⟩
    omega

end OMA.R_oeis_a358268_R2
