import OMAReductions.R_oeis_a230546_R1

-- Step oeis-a230546.R1.H1: the finite range of reduction oeis-a230546.R1
-- (every 1 < n ≤ 1001 has 0 < k ≤ n with 2 k^2 - 1 prime and n - k a square).
-- Credit: @azmiozgen
-- Proof: for each n a witness is found by a bounded search, with primality decided by trial
-- division (a structural Bool function with a soundness lemma); the range is checked in
-- kernel-evaluated chunks.

namespace OMA.P_a230546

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
  decide (t * t < n) && isP (2 * (n - t * t) ^ 2 - 1)

/-- A witness for `n` exists within the search bound. -/
def ok (n : ℕ) : Bool := srch (w n) 0 25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk0 : loop ok 2 100 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk1 : loop ok 102 100 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk2 : loop ok 202 100 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk3 : loop ok 302 100 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk4 : loop ok 402 100 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk5 : loop ok 502 100 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk6 : loop ok 602 100 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk7 : loop ok 702 100 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk8 : loop ok 802 100 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chunk9 : loop ok 902 100 = true := by decide +kernel

lemma ok_all : ∀ n, 2 ≤ n → n ≤ 1001 → ok n = true := by
  intro n hlo hhi
  by_cases c0 : n < 102
  · exact loop_spec chunk0 n (by omega) (by omega)
  by_cases c1 : n < 202
  · exact loop_spec chunk1 n (by omega) (by omega)
  by_cases c2 : n < 302
  · exact loop_spec chunk2 n (by omega) (by omega)
  by_cases c3 : n < 402
  · exact loop_spec chunk3 n (by omega) (by omega)
  by_cases c4 : n < 502
  · exact loop_spec chunk4 n (by omega) (by omega)
  by_cases c5 : n < 602
  · exact loop_spec chunk5 n (by omega) (by omega)
  by_cases c6 : n < 702
  · exact loop_spec chunk6 n (by omega) (by omega)
  by_cases c7 : n < 802
  · exact loop_spec chunk7 n (by omega) (by omega)
  by_cases c8 : n < 902
  · exact loop_spec chunk8 n (by omega) (by omega)
  exact loop_spec chunk9 n (by omega) (by omega)

end OMA.P_a230546

open OMA.P_a230546 in
theorem OMA.solution : OMA.R_oeis_a230546_R1.H1 := by
  intro n h1 h2
  obtain ⟨t, ht⟩ := srch_spec _ _ (ok_all n (by omega) h2)
  simp only [w, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ⟨n - t * t, by omega, by omega, isP_prime ht.2, ⟨t, by omega⟩⟩
