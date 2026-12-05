import OMAReductions.R_oeis_a243956_R1

-- Step oeis-a243956.R1.H1: the finite range of reduction oeis-a243956.R1
-- (every 701 < n ≤ 1701 is i + j with i, j > 0 and 6i ± 1, 6j ± 1 all prime).
-- Credit: @azmiozgen
-- Proof: for each n a witness is found by a bounded search, with primality decided by trial
-- division (a structural Bool function with a soundness lemma); the range is checked in
-- kernel-evaluated chunks.

namespace OMA.P_a243956

/-- Ascending trial division with fuel: no divisor `d` with `m ≤ d` and `d * d ≤ n`. -/
def trial (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | m, f + 1 => decide (n < m * m) || (n % m != 0 && trial n (m + 1) f)

lemma trial_spec (n : ℕ) : ∀ f m, trial n m f = true → n < (m + f) * (m + f) →
    ∀ d, m ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro m _ hlt d hd hdd
    have : m * m ≤ d * d := Nat.mul_le_mul hd hd
    simp only [Nat.add_zero] at hlt
    omega
  | succ f ih =>
    intro m h hlt d hd hdd
    simp only [trial, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : m * m ≤ d * d := Nat.mul_le_mul hd hd
      omega
    · rcases Nat.eq_or_lt_of_le hd with rfl | hlt'
      · intro hdvd
        exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (m + 1) h2 (by rw [show m + 1 + f = m + (f + 1) by omega]; exact hlt) d hlt' hdd

/-- Boolean primality test by trial division, for `n < 1602 ^ 2`. -/
def isP (n : ℕ) : Bool := decide (2 ≤ n) && decide (n < 1602 * 1602) && trial n 2 1600

lemma isP_prime {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hlt⟩, ht⟩ := h
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h2, fun m hm hms => trial_spec n 1600 2 ht (by norm_num; exact hlt) m hm
    (Nat.le_sqrt.1 hms)⟩

/-- Search for a witness `t` with fuel. -/
def srch (w : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => false
  | t, f + 1 => w t || srch w (t + 1) f

lemma srch_spec {w : ℕ → Bool} : ∀ f t, srch w t f = true → ∃ t', w t' = true := by
  intro f
  induction f with
  | zero => intro t h; simp [srch] at h
  | succ f ih =>
    intro t h
    simp only [srch, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨t, h⟩
    · exact ih (t + 1) h

/-- Check `ok` on `lo, ..., lo + n - 1`. -/
def loop (ok : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => ok (lo + k) && loop ok lo k

lemma loop_spec {ok : ℕ → Bool} {lo n : ℕ} (h : loop ok lo n = true) :
    ∀ x, lo ≤ x → x < lo + n → ok x = true := by
  induction n with
  | zero => intro x h1 h2; omega
  | succ k ih =>
    simp only [loop, Bool.and_eq_true] at h
    intro x h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show x < lo + k + 1 by omega) with h3 | h3
    · exact ih h.2 x h1 h3
    · rw [show x = lo + k by omega]; exact h.1

/-- `w n t`: `t` is a witness for `n`. -/
def w (n t : ℕ) : Bool :=
  decide (0 < t) && decide (t < n) && isP (6 * t - 1) && isP (6 * t + 1) &&
    isP (6 * (n - t) - 1) && isP (6 * (n - t) + 1)

/-- A witness for `n` exists within the search bound. -/
def ok (n : ℕ) : Bool := srch (w n) 1 900

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunks : loop ok 702 100 = true ∧ loop ok 802 100 = true ∧ loop ok 902 100 = true ∧ loop ok 1002 100 = true ∧ loop ok 1102 100 = true ∧ loop ok 1202 100 = true ∧ loop ok 1302 100 = true ∧ loop ok 1402 100 = true ∧ loop ok 1502 100 = true ∧ loop ok 1602 100 = true := by decide +kernel










lemma ok_all : ∀ n, 702 ≤ n → n ≤ 1701 → ok n = true := by
  intro n hlo hhi
  by_cases c0 : n < 802
  · exact loop_spec chunks.1 n (by omega) (by omega)
  by_cases c1 : n < 902
  · exact loop_spec chunks.2.1 n (by omega) (by omega)
  by_cases c2 : n < 1002
  · exact loop_spec chunks.2.2.1 n (by omega) (by omega)
  by_cases c3 : n < 1102
  · exact loop_spec chunks.2.2.2.1 n (by omega) (by omega)
  by_cases c4 : n < 1202
  · exact loop_spec chunks.2.2.2.2.1 n (by omega) (by omega)
  by_cases c5 : n < 1302
  · exact loop_spec chunks.2.2.2.2.2.1 n (by omega) (by omega)
  by_cases c6 : n < 1402
  · exact loop_spec chunks.2.2.2.2.2.2.1 n (by omega) (by omega)
  by_cases c7 : n < 1502
  · exact loop_spec chunks.2.2.2.2.2.2.2.1 n (by omega) (by omega)
  by_cases c8 : n < 1602
  · exact loop_spec chunks.2.2.2.2.2.2.2.2.1 n (by omega) (by omega)
  exact loop_spec chunks.2.2.2.2.2.2.2.2.2 n (by omega) (by omega)

end OMA.P_a243956

open OMA.P_a243956 in
theorem OMA.solution : OMA.R_oeis_a243956_R1.H1 := by
  intro n h1 h2
  obtain ⟨t, ht⟩ := srch_spec _ _ (ok_all n (by omega) h2)
  simp only [w, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨t, n - t, ht.1.1.1.1.1, by omega, by omega, isP_prime ht.1.1.1.2, isP_prime ht.1.1.2,
    isP_prime ht.1.2, isP_prime ht.2⟩
