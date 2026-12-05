import OMAReductions.R_oeis_a305931_R1
-- Credit: @LordMike

namespace R1R

/-- Search the low `f` base-`B` digits of `r` (current position `j`) for the digit `d`;
a zero digit must sit at a position at most `lim`. -/
noncomputable def hasD (B d lim : ℕ) (f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false)
    (fun _ ih j r => cond (Nat.beq (Nat.mod r B) d && (!Nat.beq d 0 || Nat.ble j lim)) true
      (ih (Nat.succ j) (Nat.div r B))) f

theorem hasD_spec (B d lim : ℕ) : ∀ f j r, hasD B d lim f j r = true →
    ∃ i, i < f ∧ r / B ^ i % B = d ∧ (d = 0 → j + i ≤ lim) := by
  intro f
  induction f with
  | zero => intro j r h; exact absurd h (by simp [hasD])
  | succ f ih =>
    intro j r h
    have h' : (Nat.beq (Nat.mod r B) d && (!Nat.beq d 0 || Nat.ble j lim)) = true ∨
        hasD B d lim f (Nat.succ j) (Nat.div r B) = true := by
      revert h
      show cond _ true (hasD B d lim f (Nat.succ j) (Nat.div r B)) = true → _
      cases (Nat.beq (Nat.mod r B) d && (!Nat.beq d 0 || Nat.ble j lim)) <;> simp
    rcases h' with h1 | h1
    · simp only [Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Bool.not_eq_true',
        Nat.ble_eq] at h1
      obtain ⟨h1, h2⟩ := h1
      refine ⟨0, by omega, by simpa using (show r % B = d from h1), fun hd => ?_⟩
      rcases h2 with h2 | h2
      · simp [hd] at h2
      · omega
    · obtain ⟨i, hi, h2, h3⟩ := ih (Nat.succ j) (Nat.div r B) h1
      refine ⟨i + 1, by omega, ?_, fun hd => by have := h3 hd; omega⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact h2

/-- Check the digits `d0, d0 + 1, ..., d0 + c - 1` in the window `r`. -/
noncomputable def hasAll (B lim K r : ℕ) (c : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ ih d => hasD B d lim K 0 r && ih (Nat.succ d)) c

theorem hasAll_spec (B lim K r : ℕ) : ∀ c d0, hasAll B lim K r c d0 = true →
    ∀ d, d0 ≤ d → d < d0 + c → hasD B d lim K 0 r = true := by
  intro c
  induction c with
  | zero => intro d0 _ d h1 h2; omega
  | succ c ih =>
    intro d0 h d h1 h2
    have h' : hasD B d0 lim K 0 r = true ∧ hasAll B lim K r c (Nat.succ d0) = true := by
      change (hasD B d0 lim K 0 r && hasAll B lim K r c (Nat.succ d0)) = true at h
      simpa only [Bool.and_eq_true] using h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · exact h3 ▸ h'.1
    · exact ih (Nat.succ d0) h'.2 d h3 (by omega)

theorem win (B K m i : ℕ) (hi : i < K) : m % B ^ K / B ^ i % B = m / B ^ i % B := by
  have h : B ^ K = B ^ i * B ^ (K - i) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self B (by omega)

theorem mem_of_hasD (B d lim K m : ℕ) (hB : 2 ≤ B) (hlim : ∀ i, i ≤ lim → B ^ i ≤ m)
    (h : hasD B d lim K 0 (m % B ^ K) = true) : d ∈ Nat.digits B m := by
  obtain ⟨i, hi, h1, h2⟩ := hasD_spec B d lim K 0 _ h
  rw [win B K m i hi] at h1
  have hle : B ^ i ≤ m := by
    by_cases hd : d = 0
    · exact hlim i (by have := h2 hd; omega)
    · by_contra hc
      have : m / B ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [this] at h1
      exact hd (by simpa using h1.symm)
  have hlen : i < (Nat.digits B m).length := (Nat.lt_digits_length_iff (by omega) m).2 hle
  have hget := Nat.getD_digits m i hB
  rw [h1, List.getD_eq_getElem _ _ hlen] at hget
  rw [← hget]
  exact List.getElem_mem hlen

/-- Walk `k, k + 1, ..., k + n - 1` with `r = b ^ k mod M`, checking `c` digits from `d0` at each
`k`, a zero digit at a position at most `c1 * k / c2`. -/
noncomputable def run (b B c d0 c1 c2 K M : ℕ) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ ih k r => hasAll B (Nat.div (Nat.mul c1 k) c2) K r c d0 &&
      ih (Nat.succ k) (Nat.mod (Nat.mul b r) M)) n

theorem run_spec (b B c d0 c1 c2 K M : ℕ) (hM : M = B ^ K) : ∀ n k,
    run b B c d0 c1 c2 K M n k (b ^ k % M) = true →
    ∀ t, t < n → hasAll B (c1 * (k + t) / c2) K (b ^ (k + t) % B ^ K) c d0 = true := by
  intro n
  induction n with
  | zero => intro k _ t ht; omega
  | succ n ih =>
    intro k h t ht
    have h' : hasAll B (Nat.div (Nat.mul c1 k) c2) K (b ^ k % M) c d0 = true ∧
        run b B c d0 c1 c2 K M n (Nat.succ k) (Nat.mod (Nat.mul b (b ^ k % M)) M) = true := by
      change (hasAll B (Nat.div (Nat.mul c1 k) c2) K (b ^ k % M) c d0 &&
        run b B c d0 c1 c2 K M n (Nat.succ k) (Nat.mod (Nat.mul b (b ^ k % M)) M)) = true at h
      simpa only [Bool.and_eq_true] using h
    rcases t with _ | t
    · rw [Nat.add_zero, ← hM]
      exact h'.1
    · have h2 : Nat.mod (Nat.mul b (b ^ k % M)) M = b ^ (Nat.succ k) % M := by
        show b * (b ^ k % M) % M = b ^ (k + 1) % M
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ, mul_comm]
      rw [h2] at h'
      have := ih (Nat.succ k) h'.2 t (by omega)
      rwa [show Nat.succ k + t = k + (t + 1) by omega] at this

/-- The digit facts for every exponent in `[k, k + n)` from one kernel run. -/
theorem digits_of_run (b B c d0 c1 c2 K n k : ℕ) (hB : 2 ≤ B)
    (hlim : ∀ e i, i ≤ c1 * e / c2 → B ^ i ≤ b ^ e)
    (h : run b B c d0 c1 c2 K (B ^ K) n k (b ^ k % B ^ K) = true) :
    ∀ e, k ≤ e → e < k + n → ∀ d, d0 ≤ d → d < d0 + c → d ∈ Nat.digits B (b ^ e) := by
  intro e he1 he2 d hd1 hd2
  have h1 := run_spec b B c d0 c1 c2 K (B ^ K) rfl n k h (e - k) (by omega)
  rw [show k + (e - k) = e by omega] at h1
  exact mem_of_hasD B d _ K _ hB (hlim e) (hasAll_spec B _ K _ c d0 h1 d hd1 hd2)

end R1R

/-- The kernel run: the digit 0 occurs among the last 200 decimal digits of 3^e for 68 < e ≤ 50000. -/
theorem chk : R1R.run 3 10 1 0 10 21 200 (10 ^ 200) 49932 69 (3 ^ 69 % 10 ^ 200) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a305931_R1.H1 := by
  unfold OMA.R_oeis_a305931_R1.H1
  exact fun k hv1 hv2 => R1R.digits_of_run 3 10 1 0 10 21 200 49932 69 (by norm_num)
    (fun e i hi => by
      have h1 : 21 * i ≤ 10 * e := by
        have := (Nat.le_div_iff_mul_le (by norm_num)).1 hi; omega
      have h2 : (10 ^ i) ^ 10 ≤ (3 ^ e) ^ 10 := calc
        (10 ^ i) ^ 10 = (10 ^ 10) ^ i := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (3 ^ 21) ^ i := Nat.pow_le_pow_left (by norm_num) i
        _ = 3 ^ (21 * i) := by rw [pow_mul]
        _ ≤ 3 ^ (10 * e) := Nat.pow_le_pow_right (by norm_num) h1
        _ = (3 ^ e) ^ 10 := by rw [← pow_mul, mul_comm]
      exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h2)
    chk
    k (by omega) (by omega) 0 le_rfl (by norm_num)
