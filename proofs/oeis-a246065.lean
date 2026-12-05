import OMAStatements.S_oeis_a246065

/-!
Sun conjecture (i) for A246065. The sequence satisfies the order-two recurrence
(n+2)^2 (8n+5) a(n+2) = (80n^3+234n^2+214n+63) a(n+1) - 9 (n+1)^2 (8n+13) a(n),
derived from a Zeilberger order-three telescoper with an explicit WZ certificate.
The ratio r(n) = a(n+1)/a(n) is trapped between 9(n-1)/(n+1) and 9n/(n+2), which lies
inside the region where the recurrence map increases r, giving monotonicity and the
limit 9. The root quotient inequality reduces to
a(n+2)^(n(n+1)) a(n)^((n+1)(n+2)) < a(n+1)^(2n(n+2)), checked exactly for n <= 8 and
derived from the ratio bounds together with exp estimates for n >= 9.
-/

open OMA.S_oeis_a246065

private def s2wz_F (n k : ℕ) : ℚ :=
  ((n.choose k : ℚ)) ^ 2 * (Nat.centralBinom k : ℚ) / (2 * (k : ℚ) - 1)

private def s2wz_y (n k : ℕ) : ℚ :=
  4 * ((n : ℚ) + 3) + (2 * (n : ℚ) + 3) * (4 * (n : ℚ) + 13) * (k : ℚ) -
    2 * (5 * (n : ℚ) + 11) * (k : ℚ) ^ 2 + 3 * (k : ℚ) ^ 3

private def s2wz_G (n k : ℕ) : ℚ :=
  ((n + 3).choose k : ℚ) ^ 2 * (Nat.centralBinom k : ℚ) / (2 * (k : ℚ) - 1) * (k : ℚ) ^ 3 *
    s2wz_y n k / (((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2)

private lemma s2wz_two_mul_sub_one_ne_zero (k : ℕ) : 2 * (k : ℚ) - 1 ≠ 0 := by
  cases k with
  | zero => norm_num
  | succ k =>
    push_cast
    have : (0 : ℚ) < 2 * (k : ℚ) + 1 := by positivity
    linarith

private lemma s2wz_a_eq_sum (m N : ℕ) (hm : m ≤ N) :
    a m = ∑ k ∈ Finset.range (N + 1), s2wz_F m k := by
  unfold a
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  simp [Nat.choose_eq_zero_of_lt hk]

private lemma s2wz_choose_pred1 (n k : ℕ) (hk : k ≤ n + 3) :
    ((n + 2).choose k : ℚ) =
      ((n + 3).choose k : ℚ) * ((n : ℚ) + 3 - k) / ((n : ℚ) + 3) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_succ_eq (n + 2) k)
  rw [Nat.cast_mul, Nat.cast_mul, show n + 2 + 1 = n + 3 by omega, Nat.cast_sub hk] at h
  push_cast at h
  rw [eq_div_iff (by positivity)]
  linarith

private lemma s2wz_choose_pred2 (n k : ℕ) (hk : k ≤ n + 3) :
    ((n + 1).choose k : ℚ) =
      ((n + 3).choose k : ℚ) * ((n : ℚ) + 3 - k) * ((n : ℚ) + 2 - k) /
        (((n : ℚ) + 3) * ((n : ℚ) + 2)) := by
  by_cases hk2 : k ≤ n + 2
  · have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_succ_eq (n + 1) k)
    rw [Nat.cast_mul, Nat.cast_mul, show n + 1 + 1 = n + 2 by omega, Nat.cast_sub hk2] at h
    push_cast at h
    have hc1 := s2wz_choose_pred1 n k hk
    rw [eq_div_iff (by positivity)] at hc1
    rw [eq_div_iff (by positivity)]
    calc
      ((n + 1).choose k : ℚ) * (((n : ℚ) + 3) * ((n : ℚ) + 2))
          = ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) * ((n : ℚ) + 3) := by ring
      _ = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 3) := by rw [h]
      _ = ((n + 2).choose k : ℚ) * ((n : ℚ) + 3) * ((n : ℚ) + 2 - k) := by ring
      _ = ((n + 3).choose k : ℚ) * ((n : ℚ) + 3 - k) * ((n : ℚ) + 2 - k) := by rw [hc1]
  · have hk_eq : k = n + 3 := by omega
    subst hk_eq
    simp only [Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 3), Nat.cast_zero]
    push_cast
    ring

private lemma s2wz_choose_pred3 (n k : ℕ) (hk : k ≤ n + 3) :
    (n.choose k : ℚ) =
      ((n + 3).choose k : ℚ) * ((n : ℚ) + 3 - k) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
        (((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1)) := by
  by_cases hk1 : k ≤ n + 1
  · have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_succ_eq n k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1] at h
    push_cast at h
    have hc2 := s2wz_choose_pred2 n k hk
    rw [eq_div_iff (by positivity)] at hc2
    rw [eq_div_iff (by positivity)]
    calc
      (n.choose k : ℚ) * (((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1))
          = (n.choose k : ℚ) * ((n : ℚ) + 1) * (((n : ℚ) + 3) * ((n : ℚ) + 2)) := by ring
      _ = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) * (((n : ℚ) + 3) * ((n : ℚ) + 2)) := by
            rw [h]
      _ = ((n + 1).choose k : ℚ) * (((n : ℚ) + 3) * ((n : ℚ) + 2)) * ((n : ℚ) + 1 - k) := by ring
      _ = ((n + 3).choose k : ℚ) * ((n : ℚ) + 3 - k) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) := by
            rw [hc2]
  · have hk_cases : k = n + 2 ∨ k = n + 3 := by omega
    rcases hk_cases with rfl | rfl
    · simp only [Nat.choose_eq_zero_of_lt (by omega : n < n + 2), Nat.cast_zero]
      push_cast
      ring
    · simp only [Nat.choose_eq_zero_of_lt (by omega : n < n + 3), Nat.cast_zero]
      push_cast
      ring

private lemma s2wz_choose_succ (n k : ℕ) (hk : k ≤ n + 3) :
    ((n + 3).choose (k + 1) : ℚ) =
      ((n + 3).choose k : ℚ) * ((n : ℚ) + 3 - k) / ((k : ℚ) + 1) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq (n + 3) k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at h
  push_cast at h
  rw [eq_div_iff (by positivity)]
  linarith

private lemma s2wz_centralBinom_succ (k : ℕ) :
    ((k + 1).centralBinom : ℚ) =
      (k.centralBinom : ℚ) * (2 * (2 * (k : ℚ) + 1)) / ((k : ℚ) + 1) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.succ_mul_centralBinom_succ k)
  push_cast at h
  rw [eq_div_iff (by positivity)]
  linarith

private lemma s2wz_F_mul (m k : ℕ) :
    s2wz_F m k * (2 * (k : ℚ) - 1) = ((m.choose k : ℚ)) ^ 2 * (Nat.centralBinom k : ℚ) := by
  unfold s2wz_F
  exact div_mul_cancel₀ _ (s2wz_two_mul_sub_one_ne_zero k)

private lemma s2wz_G_mul (n k : ℕ) :
    s2wz_G n k * (2 * (k : ℚ) - 1) =
      ((n + 3).choose k : ℚ) ^ 2 * (Nat.centralBinom k : ℚ) * (k : ℚ) ^ 3 * s2wz_y n k /
        (((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2) := by
  unfold s2wz_G
  have h2k : 2 * (k : ℚ) - 1 ≠ 0 := s2wz_two_mul_sub_one_ne_zero k
  have hd : ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 ≠ 0 := by positivity
  field_simp

private lemma s2wz_G_succ (n k : ℕ) (hk : k ≤ n + 3) :
    s2wz_G n (k + 1) =
      ((n + 3).choose k : ℚ) ^ 2 * ((n : ℚ) + 3 - k) ^ 2 * (Nat.centralBinom k : ℚ) * 2 *
        s2wz_y n (k + 1) / (((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2) := by
  unfold s2wz_G
  rw [s2wz_choose_succ n k hk, s2wz_centralBinom_succ k]
  push_cast
  have h2k1 : 2 * ((k : ℚ) + 1) - 1 = 2 * (k : ℚ) + 1 := by ring
  rw [h2k1]
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have h2k1_ne : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℚ) + 3 ≠ 0 := by positivity
  field_simp

private lemma s2wz_wz_pointwise (n k : ℕ) (hk : k ≤ n + 3) :
    9 * ((n : ℚ) + 1) ^ 2 * s2wz_F n k
      - (19 * (n : ℚ) ^ 2 + 58 * (n : ℚ) + 63) * s2wz_F (n + 1) k
      + (11 * (n : ℚ) ^ 2 + 46 * (n : ℚ) + 47) * s2wz_F (n + 2) k
      - ((n : ℚ) + 3) ^ 2 * s2wz_F (n + 3) k
    = s2wz_G n (k + 1) - s2wz_G n k := by
  apply mul_right_cancel₀ (s2wz_two_mul_sub_one_ne_zero k)
  simp only [sub_mul, add_mul, mul_assoc, s2wz_F_mul]
  rw [s2wz_G_mul n k, s2wz_G_succ n k hk]
  simp only [s2wz_y]
  rw [s2wz_choose_pred3 n k hk, s2wz_choose_pred2 n k hk, s2wz_choose_pred1 n k hk]
  push_cast
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℚ) + 3 ≠ 0 := by positivity
  field_simp
  ring

private def s2wz_L3 (n : ℕ) : ℚ :=
  9 * ((n : ℚ) + 1) ^ 2 * a n
    - (19 * (n : ℚ) ^ 2 + 58 * (n : ℚ) + 63) * a (n + 1)
    + (11 * (n : ℚ) ^ 2 + 46 * (n : ℚ) + 47) * a (n + 2)
    - ((n : ℚ) + 3) ^ 2 * a (n + 3)

private lemma s2wz_L3_eq_zero (n : ℕ) : s2wz_L3 n = 0 := by
  unfold s2wz_L3
  rw [s2wz_a_eq_sum n (n + 3) (by omega),
    s2wz_a_eq_sum (n + 1) (n + 3) (by omega),
    s2wz_a_eq_sum (n + 2) (n + 3) (by omega),
    s2wz_a_eq_sum (n + 3) (n + 3) (by omega)]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ x ∈ Finset.range (n + 4),
        (9 * ((n : ℚ) + 1) ^ 2 * s2wz_F n x
          - (19 * (n : ℚ) ^ 2 + 58 * (n : ℚ) + 63) * s2wz_F (n + 1) x
          + (11 * (n : ℚ) ^ 2 + 46 * (n : ℚ) + 47) * s2wz_F (n + 2) x
          - ((n : ℚ) + 3) ^ 2 * s2wz_F (n + 3) x)
      = ∑ x ∈ Finset.range (n + 4), (s2wz_G n (x + 1) - s2wz_G n x) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    exact s2wz_wz_pointwise n k (by omega)
  rw [hsum, Finset.sum_range_sub (s2wz_G n) (n + 4)]
  have hG0 : s2wz_G n 0 = 0 := by simp [s2wz_G]
  have hGend : s2wz_G n (n + 4) = 0 := by simp [s2wz_G]
  rw [hG0, hGend, sub_zero]

private def s2wz_e (n : ℕ) : ℚ :=
  ((n : ℚ) + 2) ^ 2 * (8 * (n : ℚ) + 5) * a (n + 2)
    - (80 * (n : ℚ) ^ 3 + 234 * (n : ℚ) ^ 2 + 214 * (n : ℚ) + 63) * a (n + 1)
    + 9 * ((n : ℚ) + 1) ^ 2 * (8 * (n : ℚ) + 13) * a n

private lemma s2wz_e_step (n : ℕ) :
    s2wz_e n - s2wz_e (n + 1) = (8 * (n : ℚ) + 13) * s2wz_L3 n := by
  unfold s2wz_e s2wz_L3
  push_cast
  ring

private lemma s2wz_a0 : a 0 = -1 := by
  simp [a, Nat.centralBinom, Nat.choose]

private lemma s2wz_a1 : a 1 = 1 := by
  simp [a, Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
  norm_num

private lemma s2wz_a2 : a 2 = 9 := by
  simp [a, Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
  norm_num

private lemma s2wz_e_eq_zero (n : ℕ) : s2wz_e n = 0 := by
  induction n with
  | zero =>
    unfold s2wz_e
    rw [s2wz_a0, s2wz_a1, s2wz_a2]
    norm_num
  | succ n ih =>
    have hstep := s2wz_e_step n
    rw [s2wz_L3_eq_zero n, mul_zero] at hstep
    linarith

theorem a_rec2 (n : ℕ) : ((n:ℚ)+2)^2*(8*n+5) * a (n+2) = (80*(n:ℚ)^3+234*n^2+214*n+63) * a (n+1) - 9*((n:ℚ)+1)^2*(8*n+13) * a n := by
  have he := s2wz_e_eq_zero n
  unfold s2wz_e at he
  linarith
open OMA.S_oeis_a246065 Filter Topology

namespace S2Main

theorem a_zero : a 0 = -1 := by norm_num [a]

theorem a_one : a 1 = 1 := by norm_num [a, Finset.sum_range_succ, Nat.centralBinom]

theorem a_two : a 2 = 9 := by
  norm_num [a, Finset.sum_range_succ, Nat.centralBinom, Nat.choose]

theorem a_ss (n : ℕ) : a (n+2) = ((80*(n:ℚ)^3+234*n^2+214*n+63) * a (n+1) -
    9*((n:ℚ)+1)^2*(8*n+13) * a n) / (((n:ℚ)+2)^2*(8*n+5)) := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact a_rec2 n

theorem a_three : a 3 = 39 := by rw [a_ss 1, a_two, a_one]; norm_num
theorem a_four : a 4 = 177 := by rw [a_ss 2, a_three, a_two]; norm_num
theorem a_five : a 5 = 927 := by rw [a_ss 3, a_four, a_three]; norm_num
theorem a_six : a 6 = 5463 := by rw [a_ss 4, a_five, a_four]; norm_num
theorem a_seven : a 7 = 34857 := by rw [a_ss 5, a_six, a_five]; norm_num
theorem a_eight : a 8 = 234657 := by rw [a_ss 6, a_seven, a_six]; norm_num
theorem a_nine : a 9 = 1641471 := by rw [a_ss 7, a_eight, a_seven]; norm_num
theorem a_ten : a 10 = 11820135 := by rw [a_ss 8, a_nine, a_eight]; norm_num

/-- Lower ratio bound four and upper ratio bound `9n/(n+2)`, from `n = 2` on. -/
theorem bounds (m : ℕ) : 0 < a (m+2) ∧ 4 * a (m+2) < a (m+3) ∧
    ((m:ℚ)+4) * a (m+3) < 9 * ((m:ℚ)+2) * a (m+2) := by
  induction m with
  | zero => norm_num [a_two, a_three]
  | succ m ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hr := a_rec2 (m+2)
    push_cast at hr ⊢
    have hx : 0 < a (m+3) := by linarith
    have hP2 : (0:ℚ) < ((m:ℚ)+2+2)^2*(8*((m:ℚ)+2)+5) := by positivity
    have hP0 : (0:ℚ) < 9*((m:ℚ)+2+1)^2*(8*((m:ℚ)+2)+13) := by positivity
    refine ⟨hx, ?_, ?_⟩
    · have key : 4*(((m:ℚ)+2+2)^2*(8*((m:ℚ)+2)+5))*(a (m+1+3) - 4*a (m+1+2)) =
          (120*(m:ℚ)^3+803*m^2+1490*m+543) * a (m+3) +
            (9*((m:ℚ)+2+1)^2*(8*((m:ℚ)+2)+13)) * (a (m+3) - 4 * a (m+2)) := by
        have e1 : m+1+3 = m+2+2 := by omega
        have e2 : m+1+2 = m+2+1 := by omega
        rw [e1, e2]; linear_combination 4*hr
      have hpos : 0 < 4*(((m:ℚ)+2+2)^2*(8*((m:ℚ)+2)+5))*(a (m+1+3) - 4*a (m+1+2)) := by
        rw [key]
        have := mul_pos hP0 (show 0 < a (m+3) - 4 * a (m+2) by linarith)
        have := mul_pos (show (0:ℚ) < 120*(m:ℚ)^3+803*m^2+1490*m+543 by positivity) hx
        linarith
      have := pos_of_mul_pos_right hpos (by positivity)
      linarith
    · have key : 9*((m:ℚ)+2)*(((m:ℚ)+2+2)^2*(8*((m:ℚ)+2)+5)) *
          (9*((m:ℚ)+1+2)*a (m+1+2) - ((m:ℚ)+1+4)*a (m+1+3)) =
          (1008*((m:ℚ)+2)^3+2700*((m:ℚ)+2)^2+2340*((m:ℚ)+2)+702) * a (m+3) +
            ((m:ℚ)+2+3)*(9*((m:ℚ)+2+1)^2*(8*((m:ℚ)+2)+13)) *
              (9*((m:ℚ)+2)*a (m+2) - ((m:ℚ)+4)*a (m+3)) := by
        have e1 : m+1+3 = m+2+2 := by omega
        have e2 : m+1+2 = m+2+1 := by omega
        rw [e1, e2]; linear_combination (-9*((m:ℚ)+2)*((m:ℚ)+2+3))*hr
      have hpos : 0 < 9*((m:ℚ)+2)*(((m:ℚ)+2+2)^2*(8*((m:ℚ)+2)+5)) *
          (9*((m:ℚ)+1+2)*a (m+1+2) - ((m:ℚ)+1+4)*a (m+1+3)) := by
        rw [key]
        have := mul_pos (mul_pos (show (0:ℚ) < (m:ℚ)+2+3 by positivity) hP0)
          (show 0 < 9*((m:ℚ)+2)*a (m+2) - ((m:ℚ)+4)*a (m+3) by linarith)
        have := mul_pos (show (0:ℚ) < 1008*((m:ℚ)+2)^3+2700*((m:ℚ)+2)^2+2340*((m:ℚ)+2)+702
          by positivity) hx
        linarith
      have := pos_of_mul_pos_right hpos (by positivity)
      linarith

/-- Lower ratio bound `9(n-1)/(n+1)` from `n = 9` on. -/
theorem ell (m : ℕ) : 9*((m:ℚ)+8) * a (m+9) ≤ ((m:ℚ)+10) * a (m+10) := by
  induction m with
  | zero => norm_num [a_nine, a_ten]
  | succ m ih =>
    have hr := a_rec2 (m+9)
    push_cast at hr ⊢
    have hx : 0 < a (m+10) := (bounds (m+8)).1
    have hP2 : (0:ℚ) < ((m:ℚ)+9+2)^2*(8*((m:ℚ)+9)+5) := by positivity
    have hP0 : (0:ℚ) < 9*((m:ℚ)+9+1)^2*(8*((m:ℚ)+9)+13) := by positivity
    have key : 9*((m:ℚ)+8)*(((m:ℚ)+9+2)^2*(8*((m:ℚ)+9)+5)) *
        (((m:ℚ)+1+10)*a (m+1+10) - 9*((m:ℚ)+1+8)*a (m+1+9)) =
        (144*(m:ℚ)^3+3204*m^2+20052*m+24552) * a (m+10) +
          ((m:ℚ)+9+2)*(9*((m:ℚ)+9+1)^2*(8*((m:ℚ)+9)+13)) *
            (((m:ℚ)+10)*a (m+10) - 9*((m:ℚ)+8)*a (m+9)) := by
      have e1 : m+1+10 = m+9+2 := by omega
      have e2 : m+1+9 = m+9+1 := by omega
      have e3 : m+10 = m+9+1 := by omega
      rw [e1, e2, e3]; linear_combination (9*((m:ℚ)+8)*((m:ℚ)+9+2))*hr
    have hnn : 0 ≤ 9*((m:ℚ)+8)*(((m:ℚ)+9+2)^2*(8*((m:ℚ)+9)+5)) *
        (((m:ℚ)+1+10)*a (m+1+10) - 9*((m:ℚ)+1+8)*a (m+1+9)) := by
      rw [key]
      have := mul_nonneg (mul_nonneg (show (0:ℚ) ≤ (m:ℚ)+9+2 by positivity) hP0.le)
        (show 0 ≤ ((m:ℚ)+10)*a (m+10) - 9*((m:ℚ)+8)*a (m+9) by linarith)
      have := mul_pos (show (0:ℚ) < 144*(m:ℚ)^3+3204*m^2+20052*m+24552 by positivity) hx
      linarith
    have := (mul_nonneg_iff_of_pos_left (show (0:ℚ) <
      9*((m:ℚ)+8)*(((m:ℚ)+9+2)^2*(8*((m:ℚ)+9)+5)) by positivity)).mp hnn
    linarith

end S2Main

namespace S2Main

theorem aub (m : ℕ) : ((m:ℚ)+2)*((m:ℚ)+3) * a (m+2) ≤ 6 * 9^(m+1) := by
  induction m with
  | zero => norm_num [a_two]
  | succ m ih =>
    have h := (bounds m).2.2
    have e : m+1+2 = m+3 := by omega
    rw [e]
    push_cast
    have h3 : ((m:ℚ)+3) * (((m:ℚ)+4) * a (m+3)) < ((m:ℚ)+3) * (9 * ((m:ℚ)+2) * a (m+2)) :=
      mul_lt_mul_of_pos_left h (by positivity)
    calc ((m:ℚ)+1+2)*((m:ℚ)+1+3) * a (m+3) = ((m:ℚ)+3) * (((m:ℚ)+4) * a (m+3)) := by ring
      _ ≤ ((m:ℚ)+3) * (9 * ((m:ℚ)+2) * a (m+2)) := h3.le
      _ = 9 * (((m:ℚ)+2)*((m:ℚ)+3) * a (m+2)) := by ring
      _ ≤ 9 * (6 * 9^(m+1)) := by linarith
      _ = 6 * 9^(m+1+1) := by ring

theorem ratio_mono_q (m : ℕ) : a (m+3) * a (m+3) < a (m+4) * a (m+2) := by
  obtain ⟨h0, h1, h2⟩ := bounds m
  have hr := a_rec2 (m+2)
  push_cast at hr
  have e1 : m+2+2 = m+4 := by omega
  have e2 : m+2+1 = m+3 := by omega
  rw [e1, e2] at hr
  have hP2 : (0:ℚ) < ((m:ℚ)+2+2)^2*(8*((m:ℚ)+2)+5) := by positivity
  have key : ((m:ℚ)+2+2)^2*(8*((m:ℚ)+2)+5) * (a (m+4) * a (m+2) - a (m+3) * a (m+3)) *
      (((m:ℚ)+4)*(5*(m:ℚ)+2)) =
      a (m+2) * (((m:ℚ)+4)*(120*(m:ℚ)^3+803*m^2+1490*m+543) *
          (9*((m:ℚ)+2)*a (m+2) - ((m:ℚ)+4)*a (m+3)) +
        (288*(m:ℚ)^3+2142*m^2+4554*m+2376) * (a (m+3) - 4 * a (m+2))) +
      ((m:ℚ)+2+2)^2*(8*((m:ℚ)+2)+5) * (a (m+3) - 4 * a (m+2)) *
        (9*((m:ℚ)+2)*a (m+2) - ((m:ℚ)+4)*a (m+3)) * (5*(m:ℚ)+2) := by
    linear_combination (a (m+2) * (((m:ℚ)+4)*(5*(m:ℚ)+2))) * hr
  have d1 : 0 < a (m+3) - 4 * a (m+2) := by linarith
  have d2 : 0 < 9*((m:ℚ)+2)*a (m+2) - ((m:ℚ)+4)*a (m+3) := by linarith
  have hpos : 0 < ((m:ℚ)+2+2)^2*(8*((m:ℚ)+2)+5) * (a (m+4) * a (m+2) - a (m+3) * a (m+3)) *
      (((m:ℚ)+4)*(5*(m:ℚ)+2)) := by
    rw [key]
    have t1 := mul_pos (mul_pos (show (0:ℚ) < ((m:ℚ)+4)*(120*(m:ℚ)^3+803*m^2+1490*m+543)
      by positivity) d2) h0
    have t2 := mul_pos (mul_pos (show (0:ℚ) < 288*(m:ℚ)^3+2142*m^2+4554*m+2376 by positivity)
      d1) h0
    have t3 := mul_pos (mul_pos (mul_pos hP2 d1) d2) (show (0:ℚ) < 5*(m:ℚ)+2 by positivity)
    nlinarith
  have h4 := pos_of_mul_pos_left hpos (by positivity)
  have h5 := pos_of_mul_pos_right h4 hP2.le
  linarith

end S2Main

namespace S2Main

theorem I_small (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    a (n+2) ^ (n*(n+1)) * a n ^ ((n+1)*(n+2)) < a (n+1) ^ (2*n*(n+2)) := by
  interval_cases n <;>
    norm_num [a_one, a_two, a_three, a_four, a_five, a_six, a_seven, a_eight, a_nine, a_ten]

theorem exp_nine_lt : Real.exp 9 < 18225 := by
  have h : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  calc Real.exp 1 ^ 9 < (2.7182818286:ℝ) ^ 9 := by gcongr
    _ < 18225 := by norm_num

noncomputable def Xb (m : ℕ) : ℝ := 6 * 9^(m+8) / (((m:ℝ)+9)*((m:ℝ)+10))
noncomputable def Yb (m : ℕ) : ℝ := 9*((m:ℝ)+10)/((m:ℝ)+12)
noncomputable def Zb (m : ℕ) : ℝ := 9*((m:ℝ)+8)/((m:ℝ)+10)
noncomputable def wb (m : ℕ) : ℝ := ((m:ℝ)+10)^2/(((m:ℝ)+8)*((m:ℝ)+12))
noncomputable def vb (m : ℕ) : ℝ := ((m:ℝ)+8)/((m:ℝ)+10)

theorem w_pow_le (m : ℕ) : wb m ^ ((m+9)*(m+10)) ≤ Real.exp 4 := by
  have hw : wb m = 4/(((m:ℝ)+8)*((m:ℝ)+12)) + 1 := by
    unfold wb; field_simp; ring
  have h1 : wb m ≤ Real.exp (4/(((m:ℝ)+8)*((m:ℝ)+12))) := by
    rw [hw]; exact Real.add_one_le_exp _
  have h0 : 0 ≤ wb m := by unfold wb; positivity
  calc wb m ^ ((m+9)*(m+10))
      ≤ (Real.exp (4/(((m:ℝ)+8)*((m:ℝ)+12))))^((m+9)*(m+10)) :=
        pow_le_pow_left₀ h0 h1 _
    _ = Real.exp ((((m+9)*(m+10) : ℕ):ℝ) * (4/(((m:ℝ)+8)*((m:ℝ)+12)))) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp 4 := by
        apply Real.exp_le_exp.mpr
        push_cast
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

theorem v_pow_ge (m : ℕ) : Real.exp (-5) ≤ vb m ^ (2*(m+9)) := by
  have hv : 0 < vb m := by unfold vb; positivity
  have h1 : Real.exp (-(2/((m:ℝ)+8))) ≤ vb m := by
    rw [Real.exp_neg]
    have h2 : ((m:ℝ)+10)/((m:ℝ)+8) ≤ Real.exp (2/((m:ℝ)+8)) := by
      have : ((m:ℝ)+10)/((m:ℝ)+8) = 2/((m:ℝ)+8) + 1 := by field_simp; ring
      rw [this]; exact Real.add_one_le_exp _
    rw [inv_le_comm₀ (Real.exp_pos _) hv]
    calc (vb m)⁻¹ = ((m:ℝ)+10)/((m:ℝ)+8) := by unfold vb; rw [inv_div]
      _ ≤ _ := h2
  calc Real.exp (-5) ≤ Real.exp (((2*(m+9) : ℕ):ℝ) * (-(2/((m:ℝ)+8)))) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have e : (2*((m:ℝ)+9)) * (-(2/((m:ℝ)+8))) = -(4*((m:ℝ)+9)/((m:ℝ)+8)) := by ring
        rw [e, neg_le_neg_iff, div_le_iff₀ (by positivity)]
        linarith
    _ = (Real.exp (-(2/((m:ℝ)+8))))^(2*(m+9)) := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 _

theorem J_core (m : ℕ) : Xb m ^ 2 * wb m ^ ((m+9)*(m+10)) < Zb m ^ (2*(m+9)) := by
  have hX2 : Xb m ^ 2 = 4/(9*((m:ℝ)+9)^2*((m:ℝ)+10)^2) * 9^(2*(m+9)) := by
    unfold Xb; field_simp; ring
  have hZv : Zb m = 9 * vb m := by unfold Zb vb; ring
  rw [hX2, hZv, mul_pow]
  have e4 := w_pow_le m
  have e5 := v_pow_ge m
  have e9 := exp_nine_lt
  have hexp : Real.exp 4 * Real.exp 5 = Real.exp 9 := by
    rw [← Real.exp_add]; norm_num
  have hexp2 : Real.exp (-5) * Real.exp 5 = 1 := by
    rw [← Real.exp_add]; norm_num
  have hp9 : (0:ℝ) < 9^(2*(m+9)) := by positivity
  have hm : (8100:ℝ) ≤ ((m:ℝ)+9)^2*((m:ℝ)+10)^2 := by
    have : (90:ℝ) ≤ ((m:ℝ)+9)*((m:ℝ)+10) := by nlinarith
    nlinarith
  have hden : (0:ℝ) < 9*((m:ℝ)+9)^2*((m:ℝ)+10)^2 := by positivity
  have h5pos := Real.exp_pos 5
  have key : 4 * wb m ^ ((m+9)*(m+10)) <
      9*((m:ℝ)+9)^2*((m:ℝ)+10)^2 * vb m ^ (2*(m+9)) := by
    have k1 : 4 * wb m ^ ((m+9)*(m+10)) ≤ 4 * Real.exp 4 := by linarith
    have k2 : 9*((m:ℝ)+9)^2*((m:ℝ)+10)^2 * Real.exp (-5) ≤
        9*((m:ℝ)+9)^2*((m:ℝ)+10)^2 * vb m ^ (2*(m+9)) :=
      mul_le_mul_of_nonneg_left e5 hden.le
    have k3 : 4 * Real.exp 4 < 9*((m:ℝ)+9)^2*((m:ℝ)+10)^2 * Real.exp (-5) := by
      have : 4 * Real.exp 4 * Real.exp 5 < 9*((m:ℝ)+9)^2*((m:ℝ)+10)^2 * Real.exp (-5) *
          Real.exp 5 := by
        rw [mul_assoc, hexp, mul_assoc, hexp2]
        nlinarith
      exact lt_of_mul_lt_mul_right this h5pos.le
    linarith
  calc 4/(9*((m:ℝ)+9)^2*((m:ℝ)+10)^2) * 9^(2*(m+9)) * wb m ^ ((m+9)*(m+10))
      = 9^(2*(m+9)) * (4 * wb m ^ ((m+9)*(m+10)) / (9*((m:ℝ)+9)^2*((m:ℝ)+10)^2)) := by ring
    _ < 9^(2*(m+9)) * vb m ^ (2*(m+9)) := by
      apply mul_lt_mul_of_pos_left _ hp9
      rw [div_lt_iff₀ hden]; linarith

theorem J_ineq (m : ℕ) :
    Xb m ^ 2 * Yb m ^ ((m+9)*(m+10)) < Zb m ^ ((m+9)*(m+10) + 2*(m+9)) := by
  have hY : Yb m = Zb m * wb m := by unfold Yb Zb wb; field_simp
  have hZ : 0 < Zb m := by unfold Zb; positivity
  calc Xb m ^ 2 * Yb m ^ ((m+9)*(m+10))
      = (Xb m ^ 2 * wb m ^ ((m+9)*(m+10))) * Zb m ^ ((m+9)*(m+10)) := by
        rw [hY, mul_pow]; ring
    _ < Zb m ^ (2*(m+9)) * Zb m ^ ((m+9)*(m+10)) :=
        mul_lt_mul_of_pos_right (J_core m) (pow_pos hZ _)
    _ = Zb m ^ ((m+9)*(m+10) + 2*(m+9)) := by rw [pow_add]; ring

end S2Main

namespace S2Main

theorem a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n; rw [a_one]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact (bounds m).1

theorem a_ge (m : ℕ) : 9 ≤ a (m+2) := by
  induction m with
  | zero => rw [a_two]
  | succ m ih =>
    have h := (bounds m)
    have e : m+1+2 = m+3 := by omega
    rw [e]; linarith [h.1, h.2.1]

theorem a_le (m : ℕ) : a (m+2) ≤ 9^(m+2) := by
  have h := aub m
  have h0 := (bounds m).1
  have h6 : (6:ℚ) ≤ ((m:ℚ)+2)*((m:ℚ)+3) := by nlinarith
  have : 6 * a (m+2) ≤ 6 * 9^(m+1) := by nlinarith
  have : a (m+2) ≤ 9^(m+1) := by linarith
  calc a (m+2) ≤ 9^(m+1) := this
    _ ≤ 9^(m+2) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem I_big (m : ℕ) : (a (m+11):ℝ)^((m+9)*(m+10)) * (a (m+9):ℝ)^((m+10)*(m+11)) <
    (a (m+10):ℝ)^(2*(m+9)*(m+11)) := by
  have hA : (0:ℝ) < a (m+9) := by exact_mod_cast (bounds (m+7)).1
  have hB : (0:ℝ) < a (m+10) := by exact_mod_cast (bounds (m+8)).1
  have hC : (0:ℝ) < a (m+11) := by exact_mod_cast (bounds (m+9)).1
  have hAX : (a (m+9):ℝ) ≤ Xb m := by
    unfold Xb
    rw [le_div_iff₀ (by positivity)]
    have h := aub (m+7)
    push_cast at h
    have e : m+7+2 = m+9 := by omega
    rw [e] at h
    have h' : (((m:ℚ)+7+2)*((m:ℚ)+7+3) * a (m+9) : ℚ) ≤ 6 * 9^(m+7+1) := h
    have h'' : ((((m:ℚ)+7+2)*((m:ℚ)+7+3) * a (m+9) : ℚ) : ℝ) ≤ ((6 * 9^(m+7+1) : ℚ) : ℝ) :=
      by exact_mod_cast h'
    push_cast at h''
    have e2 : m+7+1 = m+8 := by omega
    rw [e2] at h''
    linarith
  have hSY : (a (m+11):ℝ)/(a (m+10)) ≤ Yb m := by
    unfold Yb
    rw [div_le_div_iff₀ hB (by positivity)]
    have h := (bounds (m+8)).2.2
    have e1 : m+8+3 = m+11 := by omega
    have e2 : m+8+2 = m+10 := by omega
    rw [e1, e2] at h
    have h' : ((((m+8:ℕ):ℚ)+4) * a (m+11) : ℚ) < 9 * (((m+8:ℕ):ℚ)+2) * a (m+10) := h
    have h'' : (((((m+8:ℕ):ℚ)+4) * a (m+11) : ℚ) : ℝ) < ((9 * (((m+8:ℕ):ℚ)+2) * a (m+10) : ℚ) : ℝ) :=
      by exact_mod_cast h'
    push_cast at h''
    nlinarith
  have hZR : Zb m ≤ (a (m+10):ℝ)/(a (m+9)) := by
    unfold Zb
    rw [div_le_div_iff₀ (by positivity) hA]
    have h := ell m
    have h'' : ((9*((m:ℚ)+8) * a (m+9) : ℚ) : ℝ) ≤ ((((m:ℚ)+10) * a (m+10) : ℚ) : ℝ) :=
      by exact_mod_cast h
    push_cast at h''
    nlinarith
  set A : ℝ := (a (m+9):ℝ) with hAdef
  set R : ℝ := (a (m+10):ℝ)/A with hRdef
  set S : ℝ := (a (m+11):ℝ)/(a (m+10)) with hSdef
  have hR : 0 < R := by positivity
  have hS : 0 < S := by positivity
  have e1 : (a (m+10):ℝ) = A * R := by rw [hRdef]; field_simp
  have e2 : (a (m+11):ℝ) = A * R * S := by rw [hSdef, ← e1]; field_simp
  have core : A^2 * S^((m+9)*(m+10)) < R^((m+9)*(m+10) + 2*(m+9)) :=
    calc A^2 * S^((m+9)*(m+10))
        ≤ Xb m ^ 2 * Yb m ^ ((m+9)*(m+10)) :=
          mul_le_mul (pow_le_pow_left₀ hA.le hAX 2) (pow_le_pow_left₀ hS.le hSY _)
            (by positivity) (by unfold Xb; positivity)
      _ < Zb m ^ ((m+9)*(m+10) + 2*(m+9)) := J_ineq m
      _ ≤ R^((m+9)*(m+10) + 2*(m+9)) := pow_le_pow_left₀ (by unfold Zb; positivity) hZR _
  rw [e1, e2]
  calc (A * R * S)^((m+9)*(m+10)) * A^((m+10)*(m+11))
      = (A^(2*(m+9)*(m+11)) * R^((m+9)*(m+10))) * (A^2 * S^((m+9)*(m+10))) := by ring
    _ < (A^(2*(m+9)*(m+11)) * R^((m+9)*(m+10))) * R^((m+9)*(m+10) + 2*(m+9)) :=
        mul_lt_mul_of_pos_left core (by positivity)
    _ = (A * R)^(2*(m+9)*(m+11)) := by ring

theorem I_all (n : ℕ) (hn : 1 ≤ n) :
    (a (n+2):ℝ) ^ (n*(n+1)) * (a n:ℝ) ^ ((n+1)*(n+2)) < (a (n+1):ℝ) ^ (2*n*(n+2)) := by
  rcases Nat.lt_or_ge n 9 with h | h
  · exact_mod_cast I_small n hn (by omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have := I_big m
    have e1 : m+9+2 = m+11 := by omega
    have e2 : m+9+1 = m+10 := by omega
    rw [e1, e2]
    convert this using 2

theorem rr_eq (k : ℕ) (hk : 1 ≤ k) : rootRatio k =
    Real.exp (Real.log (a (k+1)) / ((k:ℝ)+1) - Real.log (a k) / k) := by
  have h1 : (0:ℝ) < a (k+1) := by exact_mod_cast a_pos (k+1) (by omega)
  have h2 : (0:ℝ) < a k := by exact_mod_cast a_pos k hk
  unfold rootRatio
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_sub]
  congr 1
  ring

end S2Main

open S2Main in
theorem OMA.solution : type_of% @OMA.S_oeis_a246065.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    unfold ratio
    have h0 : (0:ℝ) < a (m+2) := by exact_mod_cast (bounds m).1
    have h1 : (0:ℝ) < a (m+3) := by exact_mod_cast (bounds (m+1)).1
    have e1 : m+2+1 = m+3 := by omega
    have e2 : m+2+1+1 = m+4 := by omega
    rw [e1, e2, div_lt_div_iff₀ h0 h1]
    exact_mod_cast ratio_mono_q m
  · have hlow : Tendsto (fun n:ℕ => (9:ℝ) - 18 * (1/((n:ℝ)+1))) atTop (𝓝 9) := by
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 18)
      have h2 := (tendsto_const_nhds (x := (9:ℝ))).sub h
      simpa using h2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 9] with n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      unfold ratio
      have hA : (0:ℝ) < a (m+9) := by exact_mod_cast (bounds (m+7)).1
      have h := ell m
      have h'' : ((9*((m:ℚ)+8) * a (m+9) : ℚ) : ℝ) ≤ ((((m:ℚ)+10) * a (m+10) : ℚ) : ℝ) :=
        by exact_mod_cast h
      push_cast at h'' ⊢
      have e1 : m+9+1 = m+10 := by omega
      rw [e1, le_div_iff₀ hA]
      have : (9:ℝ) - 18 * (1/((m:ℝ)+9+1)) = 9*((m:ℝ)+8)/((m:ℝ)+10) := by
        field_simp; ring
      rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    · filter_upwards [eventually_ge_atTop 2] with n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      unfold ratio
      have h0 : (0:ℝ) < a (m+2) := by exact_mod_cast (bounds m).1
      have h := (bounds m).2.2
      have h'' : ((((m:ℚ)+4) * a (m+3) : ℚ) : ℝ) < ((9 * ((m:ℚ)+2) * a (m+2) : ℚ) : ℝ) :=
        by exact_mod_cast h
      push_cast at h''
      have e1 : m+2+1 = m+3 := by omega
      rw [e1, div_le_iff₀ h0]
      nlinarith
  · intro n hn
    rw [rr_eq (n+1) (by omega), rr_eq n hn]
    apply Real.exp_lt_exp.mpr
    have hI := I_all n hn
    have p0 : (0:ℝ) < a n := by exact_mod_cast a_pos n hn
    have p1 : (0:ℝ) < a (n+1) := by exact_mod_cast a_pos (n+1) (by omega)
    have p2 : (0:ℝ) < a (n+2) := by exact_mod_cast a_pos (n+2) (by omega)
    have hlog := Real.log_lt_log (by positivity) hI
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog
    push_cast at hlog ⊢
    have e1 : n+1+1 = n+2 := by omega
    rw [e1]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [← sub_pos]
    have key : Real.log (a (n+1)) / ((n:ℝ)+1) - Real.log (a n) / n -
        (Real.log (a (n+2)) / ((n:ℝ)+1+1) - Real.log (a (n+1)) / ((n:ℝ)+1)) =
        (2*n*(n+2)*Real.log (a (n+1)) - n*(n+1)*Real.log (a (n+2)) -
          (n+1)*(n+2)*Real.log (a n)) / (n*(n+1)*(n+2)) := by
      field_simp; ring
    rw [key]
    apply div_pos _ (by positivity)
    nlinarith
  · have hrr : ∀ᶠ k in atTop, Real.exp (Real.log (a (k+1)) / ((k:ℝ)+1) - Real.log (a k) / k) =
        rootRatio k := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact (rr_eq k hk).symm
    have hup : Tendsto (fun k:ℕ => Real.log 9 * (1/((k:ℝ)+1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log 9)
    have hlo : Tendsto (fun k:ℕ => -(Real.log 9 * (1/((k:ℝ)+1)))) atTop (𝓝 0) := by
      simpa using hup.neg
    have hL : Tendsto (fun k:ℕ => Real.log (a (k+1)) / ((k:ℝ)+1) - Real.log (a k) / k)
        atTop (𝓝 0) := by
      have hb : ∀ m : ℕ, -(Real.log 9 * (1/(((m+2:ℕ):ℝ)+1))) ≤
          Real.log (a (m+2+1)) / (((m+2:ℕ):ℝ)+1) - Real.log (a (m+2)) / ((m+2:ℕ):ℝ) ∧
          Real.log (a (m+2+1)) / (((m+2:ℕ):ℝ)+1) - Real.log (a (m+2)) / ((m+2:ℕ):ℝ) ≤
            Real.log 9 * (1/(((m+2:ℕ):ℝ)+1)) := by
        intro m
        obtain ⟨h0, h1, h2⟩ := bounds m
        have e1 : m+2+1 = m+3 := by omega
        rw [e1]
        have q0 : (0:ℝ) < a (m+2) := by exact_mod_cast h0
        have q1 : (4:ℝ) * a (m+2) < a (m+3) := by exact_mod_cast h1
        have q2 : (((m:ℚ)+4) * a (m+3) : ℚ) < 9 * ((m:ℚ)+2) * a (m+2) := h2
        have q2' : ((((m:ℚ)+4) * a (m+3) : ℚ) : ℝ) < ((9 * ((m:ℚ)+2) * a (m+2) : ℚ) : ℝ) :=
          by exact_mod_cast q2
        push_cast at q2'
        have q3 : (a (m+3):ℝ) < 9 * a (m+2) := by nlinarith
        have q4 : (9:ℝ) ≤ a (m+2) := by exact_mod_cast a_ge m
        have q5 : (a (m+2):ℝ) ≤ 9^(m+2) := by exact_mod_cast a_le m
        set α := Real.log (a (m+2)) with hα
        set β := Real.log (a (m+3)) with hβ
        have l9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
        have hα0 : 0 ≤ α := Real.log_nonneg (by linarith)
        have hαk : α ≤ ((m:ℝ)+2) * Real.log 9 := by
          have := Real.log_le_log q0 q5
          rw [Real.log_pow] at this
          push_cast at this
          linarith
        have hβα : α ≤ β := Real.log_le_log q0 (by linarith)
        have hβ9 : β ≤ Real.log 9 + α := by
          rw [← Real.log_mul (by norm_num) q0.ne']
          exact Real.log_le_log (by linarith) q3.le
        push_cast
        have hm : (0:ℝ) < (m:ℝ)+2 := by positivity
        have key : β / ((m:ℝ)+2+1) - α / ((m:ℝ)+2) =
            (((m:ℝ)+2) * β - ((m:ℝ)+3) * α) / (((m:ℝ)+2)*((m:ℝ)+3)) := by
          field_simp; ring
        rw [key]
        constructor
        · rw [le_div_iff₀ (by positivity)]
          have : -(Real.log 9 * (1 / ((m:ℝ)+2+1))) * (((m:ℝ)+2)*((m:ℝ)+3)) =
              -(Real.log 9 * ((m:ℝ)+2)) := by field_simp; ring
          rw [this]
          nlinarith
        · rw [div_le_iff₀ (by positivity)]
          have : Real.log 9 * (1 / ((m:ℝ)+2+1)) * (((m:ℝ)+2)*((m:ℝ)+3)) =
              Real.log 9 * ((m:ℝ)+2) := by field_simp; ring
          rw [this]
          nlinarith
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
      · filter_upwards [eventually_ge_atTop 2] with k hk
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        exact (hb m).1
      · filter_upwards [eventually_ge_atTop 2] with k hk
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        exact (hb m).2
    have := ((Real.continuous_exp.tendsto 0).comp hL).congr' hrr
    simpa using this
