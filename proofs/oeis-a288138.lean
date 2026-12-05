import OMAStatements.S_oeis_a288138

namespace OMA.S_oeis_a288138

open PowerSeries



/-- The pattern three or more cells inside the edge of the diamond, by t mod 3 and d mod 12. -/
def T (r s : ℕ) : Bool :=
  (r == 0 && (s == 2 || s == 3 || s == 4 || s == 5 || s == 6 || s == 8 || s == 10)) ||
  (r == 1 && (s == 0 || s == 2 || s == 6 || s == 7 || s == 8 || s == 9 || s == 10)) ||
  (r == 2 && (s == 0 || s == 1 || s == 2 || s == 4 || s == 6 || s == 10 || s == 11))

/-- The state at stage t of a cell at distance d = |x| + |y| from the origin. -/
def g (t d : ℕ) : Bool :=
  if t < d then t % 2 == 1 else if d + 3 ≤ t then T (t % 3) (d % 12)
  else if d + 1 = t then true else t % 2 == 0

theorem g_out {t d : ℕ} (h : t < d) : g t d = (t % 2 == 1) := by
  simp [g, h]

theorem g_in {t d : ℕ} (h : d + 3 ≤ t) : g t d = T (t % 3) (d % 12) := by
  unfold g; split_ifs <;> first | rfl | omega

theorem g_e1 {t d : ℕ} (h : d + 1 = t) : g t d = true := by
  unfold g; split_ifs <;> first | rfl | omega

theorem g_e02 {t d : ℕ} (h : d = t ∨ d + 2 = t) : g t d = (t % 2 == 0) := by
  unfold g; split_ifs <;> first | rfl | omega

/-- One step at distance d: n neighbors at distance d - 1, p at d + 1. -/
theorem st (t d n p : ℕ) (h : (n = 1 ∧ p = 3 ∨ n = 2 ∧ p = 2) ∧ 1 ≤ d ∨ n = 0 ∧ p = 4 ∧ d = 0) :
    Nat.testBit 427 ((g t d).toNat + 2 * (n * (g t (d - 1)).toNat + p * (g t (d + 1)).toNat)) =
      g (t + 1) d := by
  have p1 : (t + 1) % 2 = (t % 2 + 1) % 2 := by omega
  obtain ⟨_, _, _, _⟩ : t % 2 < 2 ∧ t % 3 < 3 ∧ t % 12 < 12 ∧ d % 12 < 12 := by omega
  rcases h with ⟨hn, hd⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rcases (by omega : d + 4 ≤ t ∨ d + 3 = t ∨
      d + 2 = t ∨ d + 1 = t ∨ d = t ∨ d = t + 1 ∨ t + 2 ≤ d) with c | c | c | c | c | c | c <;>
    [(rw [g_in (by omega : d + 3 ≤ t), g_in (by omega : d - 1 + 3 ≤ t),
        g_in (by omega : d + 1 + 3 ≤ t), g_in (by omega : d + 3 ≤ t + 1),
        show (t + 1) % 3 = (t % 3 + 1) % 3 by omega,
        show (d - 1) % 12 = (d % 12 + 11) % 12 by omega,
        show (d + 1) % 12 = (d % 12 + 1) % 12 by omega];
      generalize t % 3 = r at *;
      generalize d % 12 = s at *;
      interval_cases r <;> interval_cases s <;> rfl);
    (rw [g_in (by omega : d + 3 ≤ t), g_in (by omega : d - 1 + 3 ≤ t),
        g_e02 (by omega : d + 1 = t ∨ d + 1 + 2 = t), g_in (by omega : d + 3 ≤ t + 1),
        show (t + 1) % 3 = (t % 12 + 1) % 3 by omega, show t % 3 = t % 12 % 3 by omega,
        show d % 12 = (t % 12 + 9) % 12 by omega, show (d - 1) % 12 = (t % 12 + 8) % 12 by omega,
        show t % 2 = t % 12 % 2 by omega];
      generalize t % 12 = r at *;
      interval_cases r <;> rfl);
    (rw [g_e02 (by omega : d = t ∨ d + 2 = t), g_in (by omega : d - 1 + 3 ≤ t),
        g_e1 (by omega : d + 1 + 1 = t), g_in (by omega : d + 3 ≤ t + 1),
        show (t + 1) % 3 = (t % 12 + 1) % 3 by omega, show t % 3 = t % 12 % 3 by omega,
        show d % 12 = (t % 12 + 10) % 12 by omega, show (d - 1) % 12 = (t % 12 + 9) % 12 by omega,
        show t % 2 = t % 12 % 2 by omega];
      generalize t % 12 = r at *;
      interval_cases r <;> rfl);
    (rw [g_e1 (by omega : d + 1 = t), g_e02 (by omega : d - 1 = t ∨ d - 1 + 2 = t),
        g_e02 (by omega : d + 1 = t ∨ d + 1 + 2 = t), g_e02 (by omega : d = t + 1 ∨ d + 2 = t + 1),
        p1];
      generalize t % 2 = r at *;
      interval_cases r <;> rfl);
    (rw [g_e02 (by omega : d = t ∨ d + 2 = t), g_e1 (by omega : d - 1 + 1 = t),
        g_out (by omega : t < d + 1), g_e1 (by omega : d + 1 = t + 1)];
      generalize t % 2 = r at *;
      interval_cases r <;> rfl);
    (rw [g_out (by omega : t < d), g_e02 (by omega : d - 1 = t ∨ d - 1 + 2 = t),
        g_out (by omega : t < d + 1), g_e02 (by omega : d = t + 1 ∨ d + 2 = t + 1), p1];
      generalize t % 2 = r at *;
      interval_cases r <;> rfl);
    (rw [g_out (by omega : t < d), g_out (by omega : t < d - 1), g_out (by omega : t < d + 1),
        g_out (by omega : t + 1 < d), p1];
      generalize t % 2 = r at *;
      interval_cases r <;> rfl)])
  · rcases (by omega : t ≤ 3 ∨ 4 ≤ t) with ht | ht
    · interval_cases t <;> rfl
    · rw [zero_mul, g_in (by omega : 0 + 3 ≤ t), g_in (by omega : 0 + 1 + 3 ≤ t),
        g_in (by omega : 0 + 3 ≤ t + 1), show (t + 1) % 3 = (t % 3 + 1) % 3 by omega];
      generalize t % 3 = r at *;
      interval_cases r <;> rfl

/-- Any cell: its four neighbors are at distance d - 1 or d + 1. -/
theorem key (t d a b c e : ℕ) (ha : a = d - 1 ∨ a = d + 1) (hb : b = d - 1 ∨ b = d + 1)
    (hc : c = d - 1 ∨ c = d + 1) (he : e = d - 1 ∨ e = d + 1)
    (h : 1 ≤ d ∧ 4 * d ≤ a + b + c + e ∧ a + b + c + e < 4 * d + 4 ∨ d = 0 ∧ a + b + c + e = 4) :
    Nat.testBit 427 ((g t d).toNat + 2 * ((g t a).toNat + (g t b).toNat + (g t c).toNat +
      (g t e).toNat)) = g (t + 1) d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases he with rfl | rfl <;> first | (exfalso; omega) |
      (rw [← st t d 1 3 (by omega)]; congr 1; ring1) |
      (rw [← st t d 2 2 (by omega)]; congr 1; ring1) |
      (rw [← st t d 0 4 (by omega)]; congr 1; ring1)

/-- Stage t is the pattern `g` of the distance |x| + |y|. -/
theorem state_pattern (t : ℕ) : ∀ x y, state t x y = g t (x.natAbs + y.natAbs) := by
  induction t with
  | zero => simp [state, g]
  | succ t ih =>
    intro x y
    simp only [state, ih]
    exact key t _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

theorem a_eq (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), if g n (2 * k) then 2 ^ (n - k) else 0 := by
  unfold a
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [state_pattern, show ((k : ℤ)).natAbs + ((k : ℤ)).natAbs = 2 * k by omega]

/-- Controls: the entry's terms a(0..16). -/
theorem controls : (List.range 17).map a = [1, 3, 6, 7, 28, 63, 56, 223, 496, 511, 1760, 3967,
    4032, 14335, 31616, 32255, 114432] := by
  rw [funext a_eq]
  decide

/-! ### Splitting the diagonal into all cells minus the two kinds of OFF cells -/

/-- All cells. -/
def c1 (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (2 : ℤ) ^ (n - k)

/-- The OFF cells outside the diamond (at even stages). -/
def c2 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if n < 2 * k ∧ n % 2 = 0 then (2 : ℤ) ^ (n - k) else 0

/-- The OFF cells three or more cells inside the edge. -/
def c3 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if 2 * k + 3 ≤ n ∧ k % 6 = 2 * n % 6 then (2 : ℤ) ^ (n - k) else 0

theorem a_split (n : ℕ) : (a n : ℤ) = c1 n - c2 n - c3 n := by
  unfold c1 c2 c3
  rw [a_eq, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold g T; split_ifs <;> simp_all <;> omega

theorem c1_succ (n : ℕ) : c1 (n + 1) = 2 * c1 n + 1 := by
  unfold c1
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  simp only [Finset.mem_range] at hk
  rw [show n + 1 - k = n - k + 1 by omega, pow_succ]
  ring

/-- The diagonal cells beyond k = m, read from the corner end, summed up to m + j. -/
theorem lower (m j : ℕ) :
    ∑ k ∈ Finset.range (m + 1 + j), (if m < k then (2 : ℤ) ^ (m + j - k) else 0) = 2 ^ j - 1 := by
  induction j with
  | zero =>
    rw [Finset.sum_eq_zero (fun k hk => by simp only [Finset.mem_range] at hk; simp; omega)]
    simp
  | succ j ih =>
    rw [← add_assoc, Finset.sum_range_succ, if_pos (by omega),
      show m + (j + 1) - (m + 1 + j) = 0 by omega, pow_zero]
    have e : ∑ k ∈ Finset.range (m + 1 + j), (if m < k then (2 : ℤ) ^ (m + (j + 1) - k) else 0) =
        2 * ∑ k ∈ Finset.range (m + 1 + j), (if m < k then (2 : ℤ) ^ (m + j - k) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp only [Finset.mem_range] at hk
      split_ifs
      · rw [show m + (j + 1) - k = m + j - k + 1 by omega, pow_succ]; ring
      · ring
    rw [e, ih, pow_succ]
    ring

theorem c2_eq (n : ℕ) : c2 n = if n % 2 = 0 then 2 ^ (n / 2) - 1 else 0 := by
  unfold c2
  rcases Nat.mod_two_eq_zero_or_one n with p | p
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [if_pos p, show 2 * m / 2 = m by omega, ← lower m m, show 2 * m + 1 = m + 1 + m by ring]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h : m < k
    · rw [if_pos ⟨by omega, p⟩, if_pos h, show 2 * m - k = m + m - k by omega]
    · rw [if_neg (by omega), if_neg h]
  · rw [if_neg (by omega)]
    exact Finset.sum_eq_zero (fun k _ => if_neg (by omega))

theorem c3_rec (n : ℕ) :
    c3 (n + 3) = 8 * c3 n + (if n % 4 = 0 then (2 : ℤ) ^ (n + 3 - n / 2) else 0) := by
  have hpt : ∀ k, (if 2 * k + 3 ≤ n + 3 ∧ k % 6 = 2 * (n + 3) % 6 then (2 : ℤ) ^ (n + 3 - k)
      else 0) = 8 * (if 2 * k + 3 ≤ n ∧ k % 6 = 2 * n % 6 then (2 : ℤ) ^ (n - k) else 0) +
        (if k = n / 2 ∧ n % 4 = 0 then (2 : ℤ) ^ (n + 3 - k) else 0) := by
    intro k
    split_ifs <;> first | (exfalso; omega) |
      (rw [show n + 3 - k = n - k + 3 by omega, pow_add]; ring) | ring
  have hext : c3 n = ∑ k ∈ Finset.range (n + 3 + 1),
      (if 2 * k + 3 ≤ n ∧ k % 6 = 2 * n % 6 then (2 : ℤ) ^ (n - k) else 0) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    split_ifs <;> first | omega | simp [c3]
  have hone : ∑ k ∈ Finset.range (n + 3 + 1),
      (if k = n / 2 ∧ n % 4 = 0 then (2 : ℤ) ^ (n + 3 - k) else 0) =
      if n % 4 = 0 then (2 : ℤ) ^ (n + 3 - n / 2) else 0 := by
    rw [Finset.sum_eq_single (n / 2)] <;> simp <;> omega
  rw [hext, ← hone, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => hpt k)

/-! ### The three generating functions and their combination -/

theorem G1 : mk c1 * ((1 - X) * (1 - 2 * X)) = 1 := by
  have hD : mk c1 * ((1 - X) * (1 - 2 * X)) =
      mk c1 - C 3 * (mk c1 * X ^ 1) + C 2 * (mk c1 * X ^ 2) := by rw [map_ofNat C 2, map_ofNat C 3]; ring
  rw [hD]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one]
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | h
  · simp [c1]
  · simp [c1, Finset.sum_range_succ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp
    rw [c1_succ (m + 1), c1_succ m]
    ring

theorem G2 : mk c2 * ((1 - 2 * X ^ 2) * (1 - X ^ 2)) = X ^ 2 := by
  have hD : mk c2 * ((1 - 2 * X ^ 2) * (1 - X ^ 2)) =
      mk c2 - C 3 * (mk c2 * X ^ 2) + C 2 * (mk c2 * X ^ 4) := by rw [map_ofNat C 2, map_ofNat C 3]; ring
  rw [hD]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases (by omega : n < 4 ∨ 4 ≤ n) with h | h
  · interval_cases n <;> simp [c2, Finset.sum_range_succ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [c2_eq]
    simp
    rcases Nat.mod_two_eq_zero_or_one m with p | p
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), show 2 * j / 2 = j by omega,
        show (2 * j + 4) / 2 = j + 2 by omega]
      ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring

theorem G3 : mk c3 * ((1 - 8 * X ^ 3) * (1 - 4 * X ^ 4)) = 8 * X ^ 3 := by
  have hD : mk c3 * ((1 - 8 * X ^ 3) * (1 - 4 * X ^ 4)) =
      mk c3 - C 8 * (mk c3 * X ^ 3) - C 4 * (mk c3 * X ^ 4) + C 32 * (mk c3 * X ^ 7) := by
    rw [map_ofNat C 4, map_ofNat C 8, map_ofNat C 32]; ring
  have hN : (8 * X ^ 3 : PowerSeries ℤ) = X ^ 3 * C 8 := by rw [map_ofNat C 8]; ring
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases (by omega : n < 7 ∨ 7 ≤ n) with h | h
  · interval_cases n <;> simp [c3, Finset.sum_range_succ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    simp
    have r1 := c3_rec (m + 4)
    have r2 := c3_rec m
    rw [show m + 4 + 3 - (m + 4) / 2 = m + 3 - m / 2 + 2 by omega, show m + 4 + 3 = m + 7 by ring,
      show (m + 4) % 4 = m % 4 by omega] at r1
    rw [r1, r2]
    split_ifs
    · rw [pow_add]; ring
    · ring

/-- Barker's g.f. with the denominator cleared. -/
theorem gf : mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2) *
    (1 + 2 * X ^ 2) * (1 + 2 * X + 4 * X ^ 2)) =
      1 + 3 * X + 5 * X ^ 2 - 4 * X ^ 3 - 6 * X ^ 4 + 4 * X ^ 5 - 24 * X ^ 6 := by
  rw [show mk (fun n => (a n : ℤ)) = mk c1 - mk c2 - mk c3 by ext; simp [a_split]]
  linear_combination ((1 + X) * (1 - 2 * X ^ 2) * (1 + 2 * X ^ 2) * (1 + 2 * X + 4 * X ^ 2)) * G1 -
    ((1 - 2 * X) * (1 + 2 * X ^ 2) * (1 + 2 * X + 4 * X ^ 2)) * G2 - ((1 - X) * (1 + X)) * G3

end OMA.S_oeis_a288138

theorem OMA.solution : type_of% @OMA.S_oeis_a288138.main :=
  OMA.S_oeis_a288138.gf
