import OMAReductions.R_oeis_a236674_R1


namespace R1R


theorem win (B K m i : ℕ) (hi : i < K) : m % B ^ K / B ^ i % B = m / B ^ i % B := by
  have h : B ^ K = B ^ i * B ^ (K - i) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self B (by omega)

end R1R

namespace R1R


noncomputable def scan (B lim : ℕ) (f : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ s => Nat.beq s 1023)
    (fun _ ih j r s => cond (Nat.beq s 1023) true
      (ih (Nat.succ j) (Nat.div r B)
        (cond (!Nat.beq (Nat.mod r B) 0 || Nat.ble j lim) (Nat.lor s (Nat.pow 2 (Nat.mod r B))) s))) f

theorem full_bit (d : ℕ) (hd : d < 10) : Nat.testBit 1023 d = true := by
  interval_cases d <;> decide

theorem scan_spec (B lim : ℕ) : ∀ f j r s, scan B lim f j r s = true → ∀ d, d < 10 →
    Nat.testBit s d = true ∨ ∃ i, i < f ∧ r / B ^ i % B = d ∧ (d = 0 → j + i ≤ lim) := by
  intro f
  induction f with
  | zero =>
    intro j r s h d hd
    left
    have hs : s = 1023 := by simpa using (show Nat.beq s 1023 = true from h)
    subst hs; exact full_bit d hd
  | succ f ih =>
    intro j r s h d hd
    by_cases hs : s = 1023
    · left; subst hs; exact full_bit d hd
    · have hb : Nat.beq s 1023 = false := by
        cases hc : Nat.beq s 1023
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hc) hs
      have h' : scan B lim f (Nat.succ j) (Nat.div r B)
          (cond (!Nat.beq (Nat.mod r B) 0 || Nat.ble j lim)
            (Nat.lor s (Nat.pow 2 (Nat.mod r B))) s) = true := by
        have h0 := h
        change cond (Nat.beq s 1023) true _ = true at h0
        rw [hb] at h0
        exact h0
      rcases ih _ _ _ h' d hd with h2 | ⟨i, hi, h3, h4⟩
      · cases hc : (!Nat.beq (Nat.mod r B) 0 || Nat.ble j lim)
        · rw [hc] at h2; left; exact h2
        · rw [hc] at h2
          have h5 : Nat.testBit (s ||| 2 ^ (r % B)) d = true := h2
          rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h5
          rcases h5 with h5 | h5
          · left; exact h5
          · right
            have h6 : r % B = d := by simpa using h5
            refine ⟨0, by omega, by simpa using h6, fun hd0 => ?_⟩
            simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at hc
            rcases hc with hc | hc
            · have : Nat.beq (Nat.mod r B) 0 = true := by
                rw [Nat.beq_eq]; exact (show r % B = 0 by omega)
              rw [this] at hc; exact absurd hc (by decide)
            · omega
      · right
        refine ⟨i + 1, by omega, ?_, fun hd0 => by have := h4 hd0; omega⟩
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact h3

theorem mem_of_scan (B lim K m : ℕ) (hB : 2 ≤ B) (hlim : ∀ i, i ≤ lim → B ^ i ≤ m)
    (h : scan B lim K 0 (m % B ^ K) 0 = true) (d : ℕ) (hd : d < 10) : d ∈ Nat.digits B m := by
  rcases scan_spec B lim K 0 _ 0 h d hd with h1 | ⟨i, hi, h1, h2⟩
  · simp at h1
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


noncomputable def runA (b B c1 c2 K M : ℕ) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ ih k r => scan B (Nat.div (Nat.mul c1 k) c2) K 0 r 0 &&
      ih (Nat.succ k) (Nat.mod (Nat.mul b r) M)) n

theorem runA_spec (b B c1 c2 K M : ℕ) (hM : M = B ^ K) : ∀ n k,
    runA b B c1 c2 K M n k (b ^ k % M) = true →
    ∀ t, t < n → scan B (c1 * (k + t) / c2) K 0 (b ^ (k + t) % B ^ K) 0 = true := by
  intro n
  induction n with
  | zero => intro k _ t ht; omega
  | succ n ih =>
    intro k h t ht
    have h' : scan B (Nat.div (Nat.mul c1 k) c2) K 0 (b ^ k % M) 0 = true ∧
        runA b B c1 c2 K M n (Nat.succ k) (Nat.mod (Nat.mul b (b ^ k % M)) M) = true := by
      change (scan B (Nat.div (Nat.mul c1 k) c2) K 0 (b ^ k % M) 0 &&
        runA b B c1 c2 K M n (Nat.succ k) (Nat.mod (Nat.mul b (b ^ k % M)) M)) = true at h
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

theorem all_digits_of_runA (b B c1 c2 K n k : ℕ) (hB : 2 ≤ B)
    (hlim : ∀ e i, i ≤ c1 * e / c2 → B ^ i ≤ b ^ e)
    (h : runA b B c1 c2 K (B ^ K) n k (b ^ k % B ^ K) = true) :
    ∀ e, k ≤ e → e < k + n → ∀ d, d < 10 → d ∈ Nat.digits B (b ^ e) := by
  intro e he1 he2 d hd
  have h1 := runA_spec b B c1 c2 K (B ^ K) rfl n k h (e - k) (by omega)
  rw [show k + (e - k) = e by omega] at h1
  exact mem_of_scan B _ K _ hB (hlim e) h1 d hd

end R1R


theorem chk : R1R.runA 3 10 10 21 200 (10 ^ 200) 10000 107 (3 ^ 107 % 10 ^ 200) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a236674_R1.H1 := by
  unfold OMA.R_oeis_a236674_R1.H1
  refine ⟨by norm_num, ?_⟩
  exact by
    intro n hv1 hv2
    unfold OMA.S_oeis_a236674.AllDigits
    intro d hd
    exact R1R.all_digits_of_runA 3 10 10 21 200 10000 107 (by norm_num)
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
      n (by omega) (by omega) d hd
