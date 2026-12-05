import OMAStatements.S_oeis_a265436

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a265436

theorem A (n r : ℕ) : r ^ 2 ≤ 4 * n + 4 ∧ 4 * n + 4 < (r + 1) ^ 2 ∧ 4 ≤ n → a n + r = n + 1
  | ⟨h, k, l⟩ => by
    have : r ≤ n ∧ 2 ≤ r := by constructor <;> nlinarith
    obtain ⟨m, e⟩ : ∃ m, m + r = n + 1 := ⟨n + 1 - r, by omega⟩
    convert e
    refine IsLeast.csInf_eq ⟨⟨by omega, by omega, fun x y z w _ _ _ _ _ _ u => ?_⟩, fun q o => ?_⟩
    · by_cases c : x + y < m + n
      · linarith [mul_nonneg (by omega : (0 : ℤ) ≤ z - m) (by omega : (0 : ℤ) ≤ w - m),
          Nat.mul_le_mul_left m u, sq_le_sq' (by omega) (by omega : (x : ℤ) + y - 2 * m ≤ r - 2),
          sq_nonneg (y - x - 1 : ℤ)]
      · linarith [mul_nonneg (by omega : (0 : ℤ) ≤ n - z) (by omega : (0 : ℤ) ≤ n - w),
          Nat.mul_le_mul_left n u, sq_le_sq' (by omega) (by omega : (2 : ℤ) * n - x - y ≤ r - 1),
          sq_nonneg (y - x : ℤ)]
    by_contra g
    obtain ⟨j, t, rfl, _⟩ : ∃ j t, r = 2 * j + 2 + t ∧ t ≤ 1 := ⟨(r - 2) / 2, r % 2, by omega⟩
    nlinarith [o.2.2 (q + j) (q + j + 1 + t) q (q + (2 * j + 2 + t)) (by omega) (by omega)
      (by omega) le_rfl (by omega) (by omega) (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a265436.main := by
  intro n hn
  obtain ⟨s, h, k⟩ : ∃ s, s ^ 2 ≤ 4 * n ∧ 4 * n < (s + 1) ^ 2 :=
    ⟨_, Nat.sqrt_le' _, Nat.lt_succ_sqrt' _⟩
  have p := A (n - 1) s (by omega)
  have b (t) (u : 4 * n < t * t) (v : t * t ≤ 4 * n + 4) : a n = a (n - 1) := by
    have := A n (s + 1) ⟨by rcases le_or_gt t s with c | c <;> nlinarith,
      by cases s <;> nlinarith, by omega⟩
    omega
  constructor
  · rintro (⟨t, e⟩ | ⟨t, e⟩)
    exacts [b t (by omega) (by omega), b (2 * t) (by linarith) (by linarith)]
  · intro i
    have := A n s ⟨by omega, by
      by_contra c
      obtain ⟨w, rfl | rfl⟩ := s.even_or_odd'
      exacts [i (.inl ⟨2 * w + 1, by ring_nf at *; omega⟩),
        i (.inr ⟨w + 1, by ring_nf at *; omega⟩)], by omega⟩
    omega
