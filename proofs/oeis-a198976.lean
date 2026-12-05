import OMAStatements.S_oeis_a198976

open OMA.S_oeis_a198976 Finset

def G : ℕ → ℕ → ℚ
  | 0, n => 21 ^ n / 24 + 7 ^ n / 4 + 3 ^ n / 3 + 3 / 8
  | 1, n => 21 ^ n / 6 + 7 ^ n / 2 + 3 ^ n / 3
  | 2, n => (21 ^ n + 7 ^ n) / 2
  | _, n => 21 ^ n

set_option maxHeartbeats 0 in
theorem L (n t a b : ℕ) (_ : t ≤ 4) (_ : a < t + 2) (_ : b < t + 2) (_ : a ≠ b) :
    (extensions 6 n t a b : ℚ) = G t n := by
  induction n generalizing t a b <;> interval_cases t <;> interval_cases a <;> interval_cases b <;>
    first | omega | (simp [extensions, sum_erase_eq_sub, sum_range_succ, G, *] <;> ring)

theorem OMA.solution : type_of% @OMA.S_oeis_a198976.main := by
  constructor <;> rintro (_|_|_|_|_|k) <;>
    simp [delayed, numerator, S_oeis_a198976.sequence] <;> qify <;> simp [L, G] <;> ring
