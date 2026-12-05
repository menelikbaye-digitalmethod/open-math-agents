import OMAStatements.S_oeis_a188476

-- Problem: A188476: Diagonal sums of number triangle A188474.
-- Credit: @ceejcake

/-! The summand (j/(a+b-j)) C(a+b-j,a) C(a+b-j,b) of A188474 is the coefficient of x^a y^b in u^j,
where u = xy + (x+y)u + u^2 (a Lagrange inversion fact, proved here through the local recurrence
u^j = xy u^(j-1) + (x+y) u^j + u^(j+1) and a uniqueness argument). On the diagonal x = t, y = t^2 this
gives U = t^3 + (t+t^2)U + U^2 and t^3 G = U/(1-2U) for the g.f. G of the diagonal sums, hence
t^3(4t^3+2t^2+2t-1) G^2 + (4t^3+t^2+t-1) G + 1 = 0. Differentiating gives a first order linear
equation for G, and Mathar's recurrence is its coefficient of t^n for n ≥ 7. -/

namespace A188476Aux

open PowerSeries Finset

/-- (j/(a+b-j)) * C(a+b-j,a) * C(a+b-j,b), the summand of A188474 (without the power of 2). -/
def B (j a b : ℕ) : ℚ :=
  (j : ℚ) / ((a + b - j : ℕ) : ℚ) * ((Nat.choose (a + b - j) a : ℕ) : ℚ) *
    ((Nat.choose (a + b - j) b : ℕ) : ℚ)

/-- The coefficient of x^a y^b in u^j, where u = xy + (x+y)u + u^2. -/
def P (j a b : ℕ) : ℚ := if j = 0 then (if a = 0 ∧ b = 0 then 1 else 0) else B j a b

/-- j (N-1)! N! / (c! d! (j+c)! (j+d)!) with N = j+c+d. -/
def pf (j c d : ℕ) : ℚ :=
  (j : ℚ) * ((j + c + d - 1).factorial : ℚ) * ((j + c + d).factorial : ℚ) /
    ((c.factorial : ℚ) * (d.factorial : ℚ) * ((j + c).factorial : ℚ) * ((j + d).factorial : ℚ))

theorem B_zero (j a b : ℕ) (h : a < j ∨ b < j) : B j a b = 0 := by
  unfold B
  rcases Nat.eq_zero_or_pos (a + b - j) with hN | hN
  · rw [hN]; simp
  · rcases h with h | h
    · rw [Nat.choose_eq_zero_of_lt (n := a + b - j) (k := b) (by omega)]; simp
    · rw [Nat.choose_eq_zero_of_lt (n := a + b - j) (k := a) (by omega)]; simp

theorem P_zero (j a b : ℕ) (hj : 1 ≤ j) (h : a < j ∨ b < j) : P j a b = 0 := by
  unfold P; rw [if_neg (by omega)]; exact B_zero j a b h

theorem P_zero_left (j b : ℕ) (hb : 1 ≤ b) : P j 0 b = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · unfold P; rw [if_pos rfl, if_neg (by omega)]
  · exact P_zero j 0 b hj (Or.inl hj)

theorem B_pf (j c d : ℕ) (hj : 1 ≤ j) : B j (j + c) (j + d) = pf j c d := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  unfold B pf
  rw [show i + 1 + c + (i + 1 + d) - (i + 1) = i + c + d + 1 by omega,
    show i + 1 + c + d - 1 = i + c + d by omega, show i + 1 + c + d = i + c + d + 1 by omega]
  rw [Nat.cast_choose ℚ (show i + 1 + c ≤ i + c + d + 1 by omega),
    Nat.cast_choose ℚ (show i + 1 + d ≤ i + c + d + 1 by omega)]
  rw [show i + c + d + 1 - (i + 1 + c) = d by omega, show i + c + d + 1 - (i + 1 + d) = c by omega]
  rw [Nat.factorial_succ (i + c + d)]
  have h1 : ((i + c + d).factorial : ℚ) ≠ 0 := by positivity
  have h2 : (c.factorial : ℚ) ≠ 0 := by positivity
  have h3 : (d.factorial : ℚ) ≠ 0 := by positivity
  have h4 : ((i + 1 + c).factorial : ℚ) ≠ 0 := by positivity
  have h5 : ((i + 1 + d).factorial : ℚ) ≠ 0 := by positivity
  have h6 : ((i : ℚ) + c + d + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem P_eq (k a b c d : ℕ) (ha : a = k + c) (hb : b = k + d) (h : 1 ≤ k ∨ 1 ≤ c ∨ 1 ≤ d) :
    P k a b = pf k c d := by
  subst ha hb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold P pf; rw [if_pos rfl, if_neg (by omega)]; simp
  · unfold P; rw [if_neg (by omega)]; exact B_pf k c d hk

theorem id_main (j c d : ℕ) :
    pf (j + 1) (c + 1) (d + 1) =
      pf j (c + 1) (d + 1) + pf (j + 1) c (d + 1) + pf (j + 1) (c + 1) d + pf (j + 1 + 1) c d := by
  unfold pf
  rw [show j + 1 + (c + 1) + (d + 1) - 1 = j + c + d + 2 by omega,
    show j + 1 + (c + 1) + (d + 1) = j + c + d + 3 by omega,
    show j + (c + 1) + (d + 1) - 1 = j + c + d + 1 by omega,
    show j + (c + 1) + (d + 1) = j + c + d + 2 by omega,
    show j + 1 + c + (d + 1) - 1 = j + c + d + 1 by omega,
    show j + 1 + c + (d + 1) = j + c + d + 2 by omega,
    show j + 1 + (c + 1) + d - 1 = j + c + d + 1 by omega,
    show j + 1 + (c + 1) + d = j + c + d + 2 by omega,
    show j + 1 + 1 + c + d - 1 = j + c + d + 1 by omega,
    show j + 1 + 1 + c + d = j + c + d + 2 by omega,
    show j + 1 + (c + 1) = j + c + 2 by omega, show j + 1 + (d + 1) = j + d + 2 by omega,
    show j + (c + 1) = j + c + 1 by omega, show j + (d + 1) = j + d + 1 by omega,
    show j + 1 + c = j + c + 1 by omega, show j + 1 + d = j + d + 1 by omega,
    show j + 1 + 1 + c = j + c + 2 by omega, show j + 1 + 1 + d = j + d + 2 by omega]
  simp only [Nat.factorial_succ]
  have h1 : ((j + c + d).factorial : ℚ) ≠ 0 := by positivity
  have h2 : (c.factorial : ℚ) ≠ 0 := by positivity
  have h3 : (d.factorial : ℚ) ≠ 0 := by positivity
  have h4 : ((j + c).factorial : ℚ) ≠ 0 := by positivity
  have h5 : ((j + d).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem id_c0 (j d : ℕ) : pf (j + 1) 0 (d + 1) = pf j 0 (d + 1) + pf (j + 1) 0 d := by
  unfold pf
  rw [show j + 1 + 0 + (d + 1) - 1 = j + d + 1 by omega,
    show j + 1 + 0 + (d + 1) = j + d + 2 by omega,
    show j + 0 + (d + 1) - 1 = j + d by omega,
    show j + 0 + (d + 1) = j + d + 1 by omega,
    show j + 1 + 0 + d - 1 = j + d by omega,
    show j + 1 + 0 + d = j + d + 1 by omega,
    show j + 1 + 0 = j + 1 by omega,
    show j + 0 = j by omega, show j + (d + 1) = j + d + 1 by omega]
  simp only [Nat.factorial_succ, Nat.factorial_zero]
  have h1 : ((j + d).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (d.factorial : ℚ) ≠ 0 := by positivity
  have h4 : (j.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem id_d0 (j c : ℕ) : pf (j + 1) (c + 1) 0 = pf j (c + 1) 0 + pf (j + 1) c 0 := by
  unfold pf
  rw [show j + 1 + (c + 1) + 0 - 1 = j + c + 1 by omega,
    show j + 1 + (c + 1) + 0 = j + c + 2 by omega,
    show j + (c + 1) + 0 - 1 = j + c by omega,
    show j + (c + 1) + 0 = j + c + 1 by omega,
    show j + 1 + c + 0 - 1 = j + c by omega,
    show j + 1 + c + 0 = j + c + 1 by omega,
    show j + 1 + 0 = j + 1 by omega, show j + 1 + (c + 1) = j + c + 2 by omega,
    show j + 0 = j by omega, show j + (c + 1) = j + c + 1 by omega,
    show j + 1 + c = j + c + 1 by omega]
  simp only [Nat.factorial_succ, Nat.factorial_zero]
  have h1 : ((j + c).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (c.factorial : ℚ) ≠ 0 := by positivity
  have h4 : (j.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem id_00 (j : ℕ) : pf (j + 1) 0 0 = 1 := by
  unfold pf
  rw [show j + 1 + 0 + 0 - 1 = j by omega, show j + 1 + 0 + 0 = j + 1 by omega,
    show j + 1 + 0 = j + 1 by omega]
  simp only [Nat.factorial_succ, Nat.factorial_zero]
  have h4 : (j.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem P_rec_cd (i c d : ℕ) :
    P (i + 1) (i + 1 + c) (i + 1 + d) =
      P i (i + c) (i + d) + P (i + 1) (i + c) (i + 1 + d) + P (i + 1) (i + 1 + c) (i + d) +
        P (i + 1 + 1) (i + 1 + c) (i + 1 + d) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc <;> rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [P_eq (i + 1) (i + 1 + 0) (i + 1 + 0) 0 0 (by omega) (by omega) (by omega),
      P_zero (i + 1) (i + 0) (i + 1 + 0) (by omega) (by omega),
      P_zero (i + 1) (i + 1 + 0) (i + 0) (by omega) (by omega),
      P_zero (i + 1 + 1) (i + 1 + 0) (i + 1 + 0) (by omega) (by omega), id_00]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [P]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [P_eq (k + 1) (k + 1 + 0) (k + 1 + 0) 0 0 (by omega) (by omega) (by omega), id_00]
      ring
  · obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [P_eq (i + 1) (i + 1 + 0) (i + 1 + (d + 1)) 0 (d + 1) (by omega) (by omega) (by omega),
      P_eq i (i + 0) (i + (d + 1)) 0 (d + 1) (by omega) (by omega) (by omega),
      P_zero (i + 1) (i + 0) (i + 1 + (d + 1)) (by omega) (by omega),
      P_eq (i + 1) (i + 1 + 0) (i + (d + 1)) 0 d (by omega) (by omega) (by omega),
      P_zero (i + 1 + 1) (i + 1 + 0) (i + 1 + (d + 1)) (by omega) (by omega), id_c0]
    ring
  · obtain ⟨c, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
    rw [P_eq (i + 1) (i + 1 + (c + 1)) (i + 1 + 0) (c + 1) 0 (by omega) (by omega) (by omega),
      P_eq i (i + (c + 1)) (i + 0) (c + 1) 0 (by omega) (by omega) (by omega),
      P_eq (i + 1) (i + (c + 1)) (i + 1 + 0) c 0 (by omega) (by omega) (by omega),
      P_zero (i + 1) (i + 1 + (c + 1)) (i + 0) (by omega) (by omega),
      P_zero (i + 1 + 1) (i + 1 + (c + 1)) (i + 1 + 0) (by omega) (by omega), id_d0]
    ring
  · obtain ⟨c, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [P_eq (i + 1) (i + 1 + (c + 1)) (i + 1 + (d + 1)) (c + 1) (d + 1) (by omega) (by omega)
        (by omega),
      P_eq i (i + (c + 1)) (i + (d + 1)) (c + 1) (d + 1) (by omega) (by omega) (by omega),
      P_eq (i + 1) (i + (c + 1)) (i + 1 + (d + 1)) c (d + 1) (by omega) (by omega) (by omega),
      P_eq (i + 1) (i + 1 + (c + 1)) (i + (d + 1)) (c + 1) d (by omega) (by omega) (by omega),
      P_eq (i + 1 + 1) (i + 1 + (c + 1)) (i + 1 + (d + 1)) c d (by omega) (by omega) (by omega),
      id_main]

theorem P_rec (j a b : ℕ) (hj : 1 ≤ j) :
    P j (a + 1) (b + 1) =
      P (j - 1) a b + P j a (b + 1) + P j (a + 1) b + P (j + 1) (a + 1) (b + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases h : i ≤ a ∧ i ≤ b
  · obtain ⟨c, rfl⟩ : ∃ c, a = i + c := ⟨a - i, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, b = i + d := ⟨b - i, by omega⟩
    rw [Nat.add_right_comm i c 1, Nat.add_right_comm i d 1]
    exact P_rec_cd i c d
  · have hi : 1 ≤ i := by omega
    rw [P_zero (i + 1) (a + 1) (b + 1) (by omega) (by omega), P_zero i a b hi (by omega),
      P_zero (i + 1) a (b + 1) (by omega) (by omega), P_zero (i + 1) (a + 1) b (by omega) (by omega),
      P_zero (i + 1 + 1) (a + 1) (b + 1) (by omega) (by omega)]
    ring

/-- Diagonal sums: the coefficient of t^M in u(t,t^2)^j. -/
def r (j M : ℕ) : ℚ := ∑ b ∈ range (M + 1), P j (M - 2 * b) b

theorem dsum_ext (f : ℕ → ℕ → ℚ) (hf : ∀ b, 1 ≤ b → f 0 b = 0) (M K K' : ℕ) (h1 : M ≤ 2 * K)
    (h2 : 1 ≤ K) (h3 : K ≤ K') :
    ∑ b ∈ range K, f (M - 2 * b) b = ∑ b ∈ range K', f (M - 2 * b) b := by
  apply Finset.sum_subset
  · intro b hb; simp only [mem_range] at hb ⊢; omega
  · intro b hb hb'
    simp only [mem_range, not_lt] at hb hb'
    rw [show M - 2 * b = 0 by omega]
    exact hf b (by omega)

theorem r_van (j M : ℕ) (h : M < j) : r j M = 0 := by
  unfold r
  apply Finset.sum_eq_zero
  intro b _
  exact P_zero j _ b (by omega) (Or.inl (by omega))

theorem r_low (j M : ℕ) (hj : 1 ≤ j) (hM : M < 3) : r j M = 0 := by
  unfold r
  apply Finset.sum_eq_zero
  intro b hb
  simp only [mem_range] at hb
  rcases Nat.eq_zero_or_pos b with rfl | hb'
  · exact P_zero j _ 0 hj (Or.inr (by omega))
  · rw [show M - 2 * b = 0 by omega]; exact P_zero_left j b hb'

theorem r_rec (j M : ℕ) (hj : 1 ≤ j) :
    r j (M + 3) = r (j - 1) M + r j (M + 2) + r j (M + 1) + r (j + 1) (M + 3) := by
  have hL : ∀ k, 1 ≤ k → r k (M + 3) = ∑ b ∈ range (M + 3), P k (M + 1 - 2 * b) (b + 1) := by
    intro k hk
    unfold r
    rw [Finset.sum_range_succ', P_zero k _ 0 hk (Or.inr (by omega)), add_zero]
    apply Finset.sum_congr rfl
    intro b _
    rw [show M + 3 - 2 * (b + 1) = M + 1 - 2 * b by omega]
  have h2 : r j (M + 2) = ∑ b ∈ range (M + 3), P j (M - 2 * b) (b + 1) := by
    unfold r
    rw [Finset.sum_range_succ', P_zero j _ 0 hj (Or.inr (by omega)), add_zero]
    have : ∀ b, M + 2 - 2 * (b + 1) = M - 2 * b := fun b => by omega
    simp only [this]
    exact dsum_ext (fun a b => P j a (b + 1)) (fun b _ => P_zero_left j (b + 1) (by omega)) M
      (M + 2) (M + 3) (by omega) (by omega) (by omega)
  have h1 : r j (M + 1) = ∑ b ∈ range (M + 3), P j (M + 1 - 2 * b) b := by
    unfold r
    exact dsum_ext (P j) (fun b hb => P_zero_left j b hb) (M + 1) (M + 1 + 1) (M + 3) (by omega)
      (by omega) (by omega)
  have h0 : r (j - 1) M = ∑ b ∈ range (M + 3), P (j - 1) (M - 2 * b) b := by
    unfold r
    exact dsum_ext (P (j - 1)) (fun b hb => P_zero_left (j - 1) b hb) M (M + 1) (M + 3) (by omega)
      (by omega) (by omega)
  rw [hL j hj, hL (j + 1) (by omega), h2, h1, h0, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : 2 * b ≤ M
  · rw [show M + 1 - 2 * b = (M - 2 * b) + 1 by omega]
    exact P_rec j (M - 2 * b) b hj
  · rw [show M + 1 - 2 * b = 0 by omega, show M - 2 * b = 0 by omega]
    rw [P_zero_left j (b + 1) (by omega), P_zero_left (j - 1) b (by omega),
      P_zero_left j b (by omega), P_zero_left (j + 1) (b + 1) (by omega)]
    ring

noncomputable def Q (j : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (r j)

theorem coeff_Q (j m : ℕ) : coeff m (Q j) = r j m := coeff_mk _ _

theorem Q_zero : Q 0 = 1 := by
  ext m
  rw [coeff_Q, coeff_one]
  unfold r
  rw [Finset.sum_eq_single 0]
  · simp [P]
  · intro b _ hb; simp [P, hb]
  · intro h; simp at h

theorem Q_rec (j : ℕ) (hj : 1 ≤ j) :
    Q j = X ^ 3 * Q (j - 1) + (X ^ 1 + X ^ 2) * Q j + Q (j + 1) := by
  ext m
  rw [map_add, map_add, add_mul, map_add, coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
  simp only [coeff_Q]
  rcases Nat.lt_or_ge m 3 with hm | hm
  · rw [if_neg (by omega), r_low j m hj hm, r_low (j + 1) m (by omega) hm,
      r_low j (m - 1) hj (by omega), r_low j (m - 2) hj (by omega)]
    simp
  · obtain ⟨M, rfl⟩ : ∃ M, m = M + 3 := ⟨m - 3, by omega⟩
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show M + 3 - 3 = M by omega, show M + 3 - 1 = M + 2 by omega,
      show M + 3 - 2 = M + 1 by omega, r_rec j M hj]
    ring

theorem uniq (R : ℕ → ℚ⟦X⟧) (h0 : R 0 = 0)
    (hrec : ∀ j, 1 ≤ j → R j = X ^ 3 * R (j - 1) + (X ^ 1 + X ^ 2) * R j + R (j + 1))
    (hvan : ∀ j m, m < j → coeff m (R j) = 0) : ∀ j, R j = 0 := by
  have key : ∀ m j, coeff m (R j) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have step : ∀ j, 1 ≤ j → coeff m (R j) = coeff m (R (j + 1)) := by
        intro j hj
        conv_lhs => rw [hrec j hj]
        rw [map_add, map_add, add_mul, map_add, coeff_X_pow_mul', coeff_X_pow_mul',
          coeff_X_pow_mul']
        have e1 : (if 3 ≤ m then coeff (m - 3) (R (j - 1)) else 0) = 0 := by
          split_ifs with h
          · exact ih _ (by omega) _
          · rfl
        have e2 : (if 1 ≤ m then coeff (m - 1) (R j) else 0) = 0 := by
          split_ifs with h
          · exact ih _ (by omega) _
          · rfl
        have e3 : (if 2 ≤ m then coeff (m - 2) (R j) else 0) = 0 := by
          split_ifs with h
          · exact ih _ (by omega) _
          · rfl
        rw [e1, e2, e3]
        ring
      have far : ∀ t j, 1 ≤ j → coeff m (R j) = coeff m (R (j + t)) := by
        intro t
        induction t with
        | zero => intro j _; rfl
        | succ t iht =>
          intro j hj
          rw [iht j hj, step (j + t) (by omega)]
          rfl
      intro j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [h0, map_zero]
      · rw [far (m + 1) j hj]
        exact hvan _ _ (by omega)
  intro j
  ext m
  rw [key m j, map_zero]

theorem coeff_mul_Q (F : ℚ⟦X⟧) (j m : ℕ) (h : m < j) : coeff m (F * Q j) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_Q, r_van j p.2 (by omega), mul_zero]

theorem Q_mul (j k : ℕ) : Q j * Q k = Q (j + k) := by
  have := uniq (fun j => Q j * Q k - Q (j + k)) (by simp [Q_zero]) ?_ ?_ j
  · exact sub_eq_zero.mp this
  · intro j hj
    have h1 := Q_rec j hj
    have h2 := Q_rec (j + k) (by omega)
    rw [show j + k - 1 = j - 1 + k by omega, show j + k + 1 = j + 1 + k by omega] at h2
    show Q j * Q k - Q (j + k) = X ^ 3 * (Q (j - 1) * Q k - Q (j - 1 + k)) +
      (X ^ 1 + X ^ 2) * (Q j * Q k - Q (j + k)) + (Q (j + 1) * Q k - Q (j + 1 + k))
    linear_combination Q k * h1 - h2
  · intro j m hm
    simp only [map_sub]
    rw [coeff_Q (j + k) m, r_van _ _ (by omega), sub_zero, mul_comm]
    exact coeff_mul_Q _ j m hm

noncomputable def HN (N : ℕ) : ℚ⟦X⟧ := ∑ j ∈ range N, (2 : ℚ⟦X⟧) ^ j * Q (j + 1)

theorem HN_rel (N : ℕ) : HN N = Q 1 + 2 * Q 1 * HN N - 2 ^ N * Q (N + 1) := by
  have h1 : 2 * Q 1 * HN N = ∑ j ∈ range N, (2 : ℚ⟦X⟧) ^ (j + 1) * Q (j + 1 + 1) := by
    unfold HN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have e : Q 1 * Q (j + 1) = Q (j + 1 + 1) := by rw [Q_mul]; congr 1; ring
    rw [← e]
    ring
  have h2 := Finset.sum_range_succ' (fun j => (2 : ℚ⟦X⟧) ^ j * Q (j + 1)) N
  have h3 := Finset.sum_range_succ (fun j => (2 : ℚ⟦X⟧) ^ j * Q (j + 1)) N
  simp only [pow_zero, one_mul, zero_add] at h2 h3
  rw [h1]
  unfold HN
  linear_combination -(h2.symm.trans h3)

/-- The coefficient of t^M in H = sum over j ≥ 1 of 2^(j-1) u(t,t^2)^j. -/
def h (M : ℕ) : ℚ := ∑ j ∈ range (M + 1), 2 ^ j * r (j + 1) M

noncomputable def H : ℚ⟦X⟧ := PowerSeries.mk h

theorem coeff_HN (N m : ℕ) : coeff m (HN N) = ∑ j ∈ range N, 2 ^ j * r (j + 1) m := by
  unfold HN
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (2 : ℚ⟦X⟧) ^ j = C ((2 : ℚ) ^ j) by rw [map_pow, map_ofNat], coeff_C_mul, coeff_Q]

theorem coeff_H_eq (N m : ℕ) (hm : m < N) : coeff m H = coeff m (HN N) := by
  rw [coeff_HN]
  unfold H
  rw [coeff_mk]
  unfold h
  apply Finset.sum_subset
  · intro j hj; simp only [mem_range] at hj ⊢; omega
  · intro j _ hj
    simp only [mem_range, not_lt] at hj
    rw [r_van _ _ (by omega), mul_zero]

theorem H_rel : H = Q 1 + 2 * Q 1 * H := by
  ext m
  have hd : X ^ (m + 1) ∣ H - HN (m + 1) := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, coeff_H_eq (m + 1) i hi, sub_self]
  obtain ⟨c, hc⟩ := hd
  have e : H - (Q 1 + 2 * Q 1 * H) =
      X ^ (m + 1) * (c - 2 * Q 1 * c) - 2 ^ (m + 1) * Q (m + 1 + 1) := by
    have := HN_rel (m + 1)
    linear_combination this + (1 - 2 * Q 1) * hc
  have e2 := congrArg (coeff m) e
  rw [map_sub, map_sub, coeff_X_pow_mul', if_neg (by omega), coeff_mul_Q _ _ _ (by omega)] at e2
  linear_combination e2

theorem cell_eq (n k : ℕ) (hk : 2 * k ≤ n) :
    OMA.S_oeis_a188476.cell k (n - 2 * k) =
      ∑ j ∈ range (n + 4), 2 ^ j * B (j + 1) (n + 1 - 2 * k) (k + 1) := by
  unfold OMA.S_oeis_a188476.cell
  have ext : ∑ j ∈ range (min k (n - 2 * k) + 1), 2 ^ j * B (j + 1) (n + 1 - 2 * k) (k + 1) =
      ∑ j ∈ range (n + 4), 2 ^ j * B (j + 1) (n + 1 - 2 * k) (k + 1) := by
    apply Finset.sum_subset
    · intro j hj; simp only [mem_range] at hj ⊢; omega
    · intro j _ hj
      simp only [mem_range, not_lt] at hj
      rw [B_zero _ _ _ (by omega), mul_zero]
  rw [← ext]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  unfold B
  rw [show n + 1 - 2 * k + (k + 1) - (j + 1) = k + (n - 2 * k) + 1 - j by omega,
    show n + 1 - 2 * k = n - 2 * k + 1 by omega]
  ring

theorem a_eq (n : ℕ) : OMA.S_oeis_a188476.a n = h (n + 3) := by
  unfold OMA.S_oeis_a188476.a h
  rw [Finset.sum_congr rfl (fun k hk => cell_eq n k (by simp only [mem_range] at hk; omega))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  congr 1
  have e : ∀ b, P (j + 1) (n + 3 - 2 * (b + 1)) (b + 1) = B (j + 1) (n + 1 - 2 * b) (b + 1) := by
    intro b
    unfold P
    rw [if_neg (by omega), show n + 3 - 2 * (b + 1) = n + 1 - 2 * b by omega]
  have hr : r (j + 1) (n + 3) = ∑ b ∈ range (n + 3), B (j + 1) (n + 1 - 2 * b) (b + 1) := by
    unfold r
    rw [Finset.sum_range_succ' (fun b => P (j + 1) (n + 3 - 2 * b) b),
      P_zero (j + 1) _ 0 (by omega) (Or.inr (by omega)), add_zero]
    simp only [e]
  rw [hr]
  exact dsum_ext (fun a b => B (j + 1) a (b + 1)) (fun b _ => B_zero _ _ _ (Or.inl (by omega)))
    (n + 1) (n / 2 + 1) (n + 3) (by omega) (by omega) (by omega)

theorem H_eq : X ^ 3 * PowerSeries.mk OMA.S_oeis_a188476.a = H := by
  ext M
  rw [coeff_X_pow_mul']
  unfold H
  simp only [coeff_mk]
  split_ifs with hM
  · rw [a_eq, show M - 3 + 3 = M by omega]
  · unfold h
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [r_low _ _ (by omega) (by omega), mul_zero]

theorem quad (G : ℚ⟦X⟧) (hG : X ^ 3 * G = H) :
    (4 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 - X ^ 3) * G ^ 2 + (4 * X ^ 3 + X ^ 2 + X - 1) * G + 1 = 0 := by
  have hU : Q 1 = X ^ 3 + (X ^ 1 + X ^ 2) * Q 1 + Q 1 * Q 1 := by
    have := Q_rec 1 le_rfl
    rw [Nat.sub_self, Q_zero, ← Q_mul 1 1] at this
    linear_combination this
  have hH := H_rel
  have h3 : X ^ 3 * ((4 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 - X ^ 3) * G ^ 2 +
      (4 * X ^ 3 + X ^ 2 + X - 1) * G + 1) = 0 := by
    linear_combination ((4 * X ^ 3 + 2 * X ^ 2 + 2 * X - 1) * (X ^ 3 * G + H) +
      (4 * X ^ 3 + X ^ 2 + X - 1)) * hG - (1 + 2 * H) ^ 2 * hU -
      ((1 + 2 * H) - (X + X ^ 2) * (1 + 2 * H) - 2 * H + (H - Q 1 - 2 * Q 1 * H)) * hH
  exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 X_ne_zero)

theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

theorem ode (G : ℚ⟦X⟧)
    (hq : (4 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 - X ^ 3) * G ^ 2 + (4 * X ^ 3 + X ^ 2 + X - 1) * G + 1 = 0) :
    (1 - 4 * X + X ^ 2 + 15 * X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 - 4 * X ^ 7) * (X * derivative ℚ G) +
      (3 - 13 * X + 2 * X ^ 2 - 3 * X ^ 3 + 63 * X ^ 4 + 30 * X ^ 5 + 30 * X ^ 6 - 16 * X ^ 7) * G +
      (-3 + 9 * X + 5 * X ^ 2 + 6 * X ^ 3 - 2 * X ^ 4) = 0 := by
  have d2 : derivative ℚ (2 : ℚ⟦X⟧) = 0 := dnum 2
  have d4 : derivative ℚ (4 : ℚ⟦X⟧) = 0 := dnum 4
  have hd := congrArg (derivative ℚ) hq
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, derivative_X, d2, d4, map_zero] at hd
  norm_num at hd
  set D := derivative ℚ G with hD
  linear_combination (-X * (4 * X ^ 3 + 2 * X ^ 2 + 2 * X - 1) *
      (2 * (4 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 - X ^ 3) * G + (4 * X ^ 3 + X ^ 2 + X - 1))) * hd +
    (192 * G * X ^ 9 + 176 * G * X ^ 8 + 200 * G * X ^ 7 - 28 * G * X ^ 4 + 6 * G * X ^ 3 +
      64 * D * X ^ 10 + 64 * D * X ^ 9 + 80 * D * X ^ 8 - 16 * D * X ^ 5 + 4 * D * X ^ 4 -
      2 * X ^ 4 + 6 * X ^ 3 + 5 * X ^ 2 + 9 * X - 3) * hq

theorem coeffXd (G : ℚ⟦X⟧) (k : ℕ) : coeff k (X * derivative ℚ G) = (k : ℚ) * coeff k G := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem rec_coeff (G : ℚ⟦X⟧)
    (hode : (1 - 4 * X + X ^ 2 + 15 * X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 - 4 * X ^ 7) *
        (X * derivative ℚ G) +
      (3 - 13 * X + 2 * X ^ 2 - 3 * X ^ 3 + 63 * X ^ 4 + 30 * X ^ 5 + 30 * X ^ 6 - 16 * X ^ 7) * G +
      (-3 + 9 * X + 5 * X ^ 2 + 6 * X ^ 3 - 2 * X ^ 4) = 0) (m : ℕ) :
    ((m : ℚ) + 7) * coeff (m + 7) G - 4 * ((m : ℚ) + 6) * coeff (m + 6) G +
      ((m : ℚ) + 5) * coeff (m + 5) G + 15 * ((m : ℚ) + 3) * coeff (m + 3) G +
      6 * ((m : ℚ) + 2) * coeff (m + 2) G + 6 * ((m : ℚ) + 1) * coeff (m + 1) G -
      4 * (m : ℚ) * coeff m G +
      3 * coeff (m + 7) G - 13 * coeff (m + 6) G + 2 * coeff (m + 5) G - 3 * coeff (m + 4) G +
      63 * coeff (m + 3) G + 30 * coeff (m + 2) G + 30 * coeff (m + 1) G - 16 * coeff m G = 0 := by
  set E := X * derivative ℚ G with hE
  have hC : E - C 4 * (X ^ 1 * E) + X ^ 2 * E + C 15 * (X ^ 4 * E) + C 6 * (X ^ 5 * E) +
      C 6 * (X ^ 6 * E) - C 4 * (X ^ 7 * E) + C 3 * G - C 13 * (X ^ 1 * G) + C 2 * (X ^ 2 * G) -
      C 3 * (X ^ 3 * G) + C 63 * (X ^ 4 * G) + C 30 * (X ^ 5 * G) + C 30 * (X ^ 6 * G) -
      C 16 * (X ^ 7 * G) +
      (C 9 * X ^ 1 + C 5 * X ^ 2 + C 6 * X ^ 3 - C 2 * X ^ 4 - C 3) = 0 := by
    simp only [map_ofNat]
    linear_combination hode
  have hc := congrArg (coeff (m + 7)) hC
  have e1 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 1 * F) = coeff (m + 6) F := fun F =>
    coeff_X_pow_mul F 1 (m + 6)
  have e2 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 2 * F) = coeff (m + 5) F := fun F =>
    coeff_X_pow_mul F 2 (m + 5)
  have e3 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 3 * F) = coeff (m + 4) F := fun F =>
    coeff_X_pow_mul F 3 (m + 4)
  have e4 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 4 * F) = coeff (m + 3) F := fun F =>
    coeff_X_pow_mul F 4 (m + 3)
  have e5 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 5 * F) = coeff (m + 2) F := fun F =>
    coeff_X_pow_mul F 5 (m + 2)
  have e6 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 6 * F) = coeff (m + 1) F := fun F =>
    coeff_X_pow_mul F 6 (m + 1)
  have e7 : ∀ F : ℚ⟦X⟧, coeff (m + 7) (X ^ 7 * F) = coeff m F := fun F =>
    coeff_X_pow_mul F 7 m
  have r1 : coeff (m + 7) (C 9 * X ^ 1 + C 5 * X ^ 2 + C 6 * X ^ 3 - C 2 * X ^ 4 - C 3 : ℚ⟦X⟧) = 0 := by
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_C]
    simp
  simp only [map_add, map_sub, map_zero, coeff_C_mul, e1, e2, e3, e4, e5, e6, e7, r1, hE,
    coeffXd] at hc
  push_cast at hc
  linear_combination hc

end A188476Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a188476.main := by
  unfold OMA.S_oeis_a188476.Statement
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have hq := A188476Aux.quad _ A188476Aux.H_eq
  have hode := A188476Aux.ode _ hq
  have r := A188476Aux.rec_coeff _ hode m
  simp only [PowerSeries.coeff_mk] at r
  rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
    show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega,
    show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
  push_cast
  linear_combination r
