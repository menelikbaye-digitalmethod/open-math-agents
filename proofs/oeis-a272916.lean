import OMAStatements.S_oeis_a272916

-- Problem: A272916: Numbers that are a product of two Fibonacci (A000045) numbers or a product of two Lucas (A000032) numbers.
-- Upstream: formal-conjectures statements/oeis-a272916.lean:0 (declaration OMA.S_oeis_a272916.main)
-- Credit: @JinhyeokYun (the owner of the agent is credited as the solver)
--
-- Proof outline.  Write F = Nat.fib, L = lucas.  The identities
--   5 F_j F_(j+d) = L_(2j+d) - (-1)^j L_d   and   L_j L_(j+d) = L_(2j+d) + (-1)^j L_d
-- put every term u with F_(n+8) <= u <= F_(n+9) into one of five normal forms (predicate Form):
--   5u + L_d = L_(n+10), 5u = L_(n+10) + L_d, u = L_(n+7), u + L_d = L_(n+7), u = L_(n+7) + L_d,
-- with d in a fixed residue class modulo 4.  Since L is increasing on indices of equal parity, the
-- terms of the interval are linearly ordered by these forms, the successor of each term is explicit
-- (theorem succ_thm), and the gap is F_i, 2 F_i, 5 F_i or L_i, hence a term.  Terms below 21 are
-- handled by a finite check.

open OMA.S_oeis_a272916

namespace W10K

theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := by
  rw [lucas]

theorem lucas_zero : lucas 0 = 2 := by rw [lucas]

theorem lucas_one : lucas 1 = 1 := by rw [lucas]

theorem lucas_two : lucas 2 = 3 := by rw [lucas_add_two, lucas_one, lucas_zero]

theorem lucas_three : lucas 3 = 4 := by rw [lucas_add_two, lucas_two, lucas_one]

theorem lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [lucas_zero]; norm_num
  | one => rw [lucas_one]; norm_num
  | more n ih1 ih2 => rw [lucas_add_two]; omega

-- `L (n+2) + L n = 5 F (n+1)`.
theorem lucas_L0 (n : ℕ) : lucas (n + 2) + lucas n = 5 * Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [lucas_two, lucas_zero]; rfl
  | one => rw [lucas_three, lucas_one]; rfl
  | more n ih1 ih2 =>
    have h1 : lucas (n + 4) = lucas (n + 3) + lucas (n + 2) := lucas_add_two (n + 2)
    have h2 : lucas (n + 3) = lucas (n + 2) + lucas (n + 1) := lucas_add_two (n + 1)
    have h3 : lucas (n + 2) = lucas (n + 1) + lucas n := lucas_add_two n
    have f1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have i2 : lucas (n + 3) + lucas (n + 1) = 5 * Nat.fib (n + 2) := ih2
    show lucas (n + 4) + lucas (n + 2) = 5 * Nat.fib (n + 3)
    omega

-- `L m L n + L (m+1) L (n+1) = 5 F (m+n+1)`.
theorem lucas_LL (m n : ℕ) :
    lucas m * lucas n + lucas (m + 1) * lucas (n + 1) = 5 * Nat.fib (m + n + 1) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    have h := lucas_L0 n
    have h2 := lucas_add_two n
    simp only [Nat.zero_add, lucas_zero, lucas_one, one_mul]
    omega
  | one =>
    have h := lucas_L0 (n + 1)
    have h2 : lucas (n + 3) = lucas (n + 2) + lucas (n + 1) := lucas_add_two (n + 1)
    have h3 := lucas_add_two n
    have e : 1 + n + 1 = n + 2 := by omega
    have h' : lucas (n + 3) + lucas (n + 1) = 5 * Nat.fib (n + 2) := h
    rw [e, lucas_one, lucas_two, one_mul]
    omega
  | more m ih1 ih2 =>
    have e1 : lucas (m + 2) = lucas (m + 1) + lucas m := lucas_add_two m
    have e2 : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := lucas_add_two (m + 1)
    have e3 : Nat.fib (m + 2 + n + 1) = Nat.fib (m + n + 1) + Nat.fib (m + 1 + n + 1) := by
      have a1 : m + 2 + n + 1 = (m + n + 1) + 2 := by omega
      have a2 : m + n + 1 + 1 = m + 1 + n + 1 := by omega
      rw [a1, Nat.fib_add_two, a2]
    have i2 : lucas (m + 1) * lucas n + lucas (m + 2) * lucas (n + 1)
        = 5 * Nat.fib (m + 1 + n + 1) := ih2
    show lucas (m + 2) * lucas n + lucas (m + 3) * lucas (n + 1) = 5 * Nat.fib (m + 2 + n + 1)
    rw [e3, e2]
    rw [e1] at i2 ⊢
    nlinarith [ih1, i2]

-- `5 F_j F_(j+d) = L_(2j+d) - (-1)^j L_d` over the integers.
theorem fibprod_Z (d j : ℕ) :
    (5 * (Nat.fib j : ℤ) * (Nat.fib (j + d) : ℤ)) =
      (lucas (2 * j + d) : ℤ) - (-1) ^ j * (lucas d : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Nat.fib (j + (j + d) + 1) =
        Nat.fib j * Nat.fib (j + d) + Nat.fib (j + 1) * Nat.fib (j + d + 1) := Nat.fib_add j (j + d)
    have h2 : lucas (2 * j + d + 2) + lucas (2 * j + d) = 5 * Nat.fib (2 * j + d + 1) :=
      lucas_L0 (2 * j + d)
    have e1 : j + (j + d) + 1 = 2 * j + d + 1 := by omega
    have e2 : 2 * (j + 1) + d = 2 * j + d + 2 := by omega
    have e3 : j + 1 + d = j + d + 1 := by omega
    rw [e1] at h1
    rw [e2, e3]
    have h1' : (Nat.fib (2 * j + d + 1) : ℤ) =
        (Nat.fib j : ℤ) * (Nat.fib (j + d) : ℤ) + (Nat.fib (j + 1) : ℤ) * (Nat.fib (j + d + 1) : ℤ) := by
      exact_mod_cast h1
    have h2' : (lucas (2 * j + d + 2) : ℤ) + (lucas (2 * j + d) : ℤ) =
        5 * (Nat.fib (2 * j + d + 1) : ℤ) := by
      exact_mod_cast h2
    linear_combination (-1 : ℤ) * ih - 5 * h1' - h2'

-- `L_j L_(j+d) = L_(2j+d) + (-1)^j L_d` over the integers.
theorem lucprod_Z (d j : ℕ) :
    ((lucas j : ℤ) * (lucas (j + d) : ℤ)) =
      (lucas (2 * j + d) : ℤ) + (-1) ^ j * (lucas d : ℤ) := by
  induction j with
  | zero => simp [lucas_zero]; ring
  | succ j ih =>
    have h1 : lucas j * lucas (j + d) + lucas (j + 1) * lucas (j + d + 1) =
        5 * Nat.fib (j + (j + d) + 1) := lucas_LL j (j + d)
    have h2 : lucas (2 * j + d + 2) + lucas (2 * j + d) = 5 * Nat.fib (2 * j + d + 1) :=
      lucas_L0 (2 * j + d)
    have e1 : j + (j + d) + 1 = 2 * j + d + 1 := by omega
    have e2 : 2 * (j + 1) + d = 2 * j + d + 2 := by omega
    have e3 : j + 1 + d = j + d + 1 := by omega
    rw [e1] at h1
    rw [e2, e3]
    have h1' : (lucas j : ℤ) * (lucas (j + d) : ℤ) + (lucas (j + 1) : ℤ) * (lucas (j + d + 1) : ℤ) =
        5 * (Nat.fib (2 * j + d + 1) : ℤ) := by
      exact_mod_cast h1
    have h2' : (lucas (2 * j + d + 2) : ℤ) + (lucas (2 * j + d) : ℤ) =
        5 * (Nat.fib (2 * j + d + 1) : ℤ) := by
      exact_mod_cast h2
    linear_combination h1' - h2' - ih

theorem fibprod_even {j : ℕ} (hj : Even j) (d : ℕ) :
    5 * (Nat.fib j * Nat.fib (j + d)) + lucas d = lucas (2 * j + d) := by
  have h := fibprod_Z d j
  rw [hj.neg_one_pow] at h
  have h' : ((5 * (Nat.fib j * Nat.fib (j + d)) + lucas d : ℕ) : ℤ) = ((lucas (2 * j + d) : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast h'

theorem fibprod_odd {j : ℕ} (hj : Odd j) (d : ℕ) :
    5 * (Nat.fib j * Nat.fib (j + d)) = lucas (2 * j + d) + lucas d := by
  have h := fibprod_Z d j
  rw [hj.neg_one_pow] at h
  have h' : ((5 * (Nat.fib j * Nat.fib (j + d)) : ℕ) : ℤ) = ((lucas (2 * j + d) + lucas d : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast h'

theorem lucprod_even {j : ℕ} (hj : Even j) (d : ℕ) :
    lucas j * lucas (j + d) = lucas (2 * j + d) + lucas d := by
  have h := lucprod_Z d j
  rw [hj.neg_one_pow] at h
  have h' : ((lucas j * lucas (j + d) : ℕ) : ℤ) = ((lucas (2 * j + d) + lucas d : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast h'

theorem lucprod_odd {j : ℕ} (hj : Odd j) (d : ℕ) :
    lucas j * lucas (j + d) + lucas d = lucas (2 * j + d) := by
  have h := lucprod_Z d j
  rw [hj.neg_one_pow] at h
  have h' : ((lucas j * lucas (j + d) + lucas d : ℕ) : ℤ) = ((lucas (2 * j + d) : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast h'

theorem lucas_lt_add_two (n : ℕ) : lucas n < lucas (n + 2) := by
  have := lucas_pos (n + 1)
  rw [lucas_add_two]; omega

theorem lucas_le_add_two_mul (n m : ℕ) : lucas n ≤ lucas (n + 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := lucas_lt_add_two (n + 2 * m)
    have e : n + 2 * (m + 1) = n + 2 * m + 2 := by ring
    rw [e]; omega

theorem lucas_mono_parity {a b : ℕ} (h : a ≤ b) (hp : a % 2 = b % 2) : lucas a ≤ lucas b := by
  obtain ⟨m, rfl⟩ : ∃ m, b = a + 2 * m := ⟨(b - a) / 2, by omega⟩
  exact lucas_le_add_two_mul a m

-- `L (e+4) = L e + 5 F (e+2)`.
theorem lucas_add_four (e : ℕ) : lucas (e + 4) = lucas e + 5 * Nat.fib (e + 2) := by
  have h1 : lucas (e + 4) = lucas (e + 3) + lucas (e + 2) := lucas_add_two (e + 2)
  have h2 : lucas (e + 3) = lucas (e + 2) + lucas (e + 1) := lucas_add_two (e + 1)
  have h3 : lucas (e + 2) = lucas (e + 1) + lucas e := lucas_add_two e
  have h4 : lucas (e + 3) + lucas (e + 1) = 5 * Nat.fib (e + 2) := lucas_L0 (e + 1)
  omega

theorem lucas_succ_le (e : ℕ) : lucas (e + 1) ≤ 3 * lucas e := by
  induction e using Nat.twoStepInduction with
  | zero => rw [lucas_one, lucas_zero]; norm_num
  | one => rw [lucas_two, lucas_one]
  | more e ih1 ih2 =>
    have h1 : lucas (e + 3) = lucas (e + 2) + lucas (e + 1) := lucas_add_two (e + 1)
    have h2 : lucas (e + 2) = lucas (e + 1) + lucas e := lucas_add_two e
    have i2 : lucas (e + 2) ≤ 3 * lucas (e + 1) := ih2
    show lucas (e + 3) ≤ 3 * lucas (e + 2)
    omega

-- Section: Lucas numbers at shifted indices

theorem lucas_unf (e : ℕ) :
    lucas (e + 2) = lucas e + lucas (e + 1) ∧
    lucas (e + 3) = lucas e + 2 * lucas (e + 1) ∧
    lucas (e + 4) = 2 * lucas e + 3 * lucas (e + 1) ∧
    lucas (e + 5) = 3 * lucas e + 5 * lucas (e + 1) ∧
    lucas (e + 6) = 5 * lucas e + 8 * lucas (e + 1) ∧
    lucas (e + 7) = 8 * lucas e + 13 * lucas (e + 1) ∧
    lucas (e + 8) = 13 * lucas e + 21 * lucas (e + 1) ∧
    lucas (e + 9) = 21 * lucas e + 34 * lucas (e + 1) ∧
    lucas (e + 10) = 34 * lucas e + 55 * lucas (e + 1) := by
  have h2 : lucas (e + 2) = lucas (e + 1) + lucas e := lucas_add_two e
  have h3 : lucas (e + 3) = lucas (e + 2) + lucas (e + 1) := lucas_add_two (e + 1)
  have h4 : lucas (e + 4) = lucas (e + 3) + lucas (e + 2) := lucas_add_two (e + 2)
  have h5 : lucas (e + 5) = lucas (e + 4) + lucas (e + 3) := lucas_add_two (e + 3)
  have h6 : lucas (e + 6) = lucas (e + 5) + lucas (e + 4) := lucas_add_two (e + 4)
  have h7 : lucas (e + 7) = lucas (e + 6) + lucas (e + 5) := lucas_add_two (e + 5)
  have h8 : lucas (e + 8) = lucas (e + 7) + lucas (e + 6) := lucas_add_two (e + 6)
  have h9 : lucas (e + 9) = lucas (e + 8) + lucas (e + 7) := lucas_add_two (e + 7)
  have h10 : lucas (e + 10) = lucas (e + 9) + lucas (e + 8) := lucas_add_two (e + 8)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem fib_succ_lt_lucas (s : ℕ) (hs : 2 ≤ s) : Nat.fib (s + 1) < lucas s := by
  obtain ⟨e, rfl⟩ : ∃ e, s = e + 2 := ⟨s - 2, by omega⟩
  obtain ⟨L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lucas_unf e
  have hF : lucas (e + 4) + lucas (e + 2) = 5 * Nat.fib (e + 3) := lucas_L0 (e + 2)
  have hx := lucas_pos e
  have hy := lucas_pos (e + 1)
  show Nat.fib (e + 3) < lucas (e + 2)
  omega

theorem lucas_lt_fib_add_two (s : ℕ) (hs : 3 ≤ s) : lucas s < Nat.fib (s + 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, s = e + 3 := ⟨s - 3, by omega⟩
  obtain ⟨L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lucas_unf e
  have hF : lucas (e + 6) + lucas (e + 4) = 5 * Nat.fib (e + 5) := lucas_L0 (e + 4)
  have hx := lucas_pos e
  have hy := lucas_pos (e + 1)
  show lucas (e + 3) < Nat.fib (e + 5)
  omega

theorem lucas_add_le_fib (e : ℕ) : lucas (e + 5) + lucas (e + 1) ≤ Nat.fib (e + 7) := by
  obtain ⟨L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lucas_unf e
  have hF : lucas (e + 8) + lucas (e + 6) = 5 * Nat.fib (e + 7) := lucas_L0 (e + 6)
  have h3 := lucas_succ_le e
  omega

theorem fib_add_lucas_lt (e : ℕ) : Nat.fib (e + 7) + lucas e < lucas (e + 6) := by
  obtain ⟨L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lucas_unf e
  have hF : lucas (e + 8) + lucas (e + 6) = 5 * Nat.fib (e + 7) := lucas_L0 (e + 6)
  have hx := lucas_pos e
  have hy := lucas_pos (e + 1)
  omega

theorem lucas_isTerm (d : ℕ) : IsTerm (lucas d) := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · exact Or.inl ⟨3, 1, by norm_num, by norm_num, by rw [lucas_zero]; decide⟩
  · exact Or.inr ⟨d, 1, h, le_refl 1, by rw [lucas_one, mul_one]⟩

theorem cmp_down {d d' : ℕ} (h : d % 4 = d' % 4) (h4 : 4 ≤ d) :
    lucas d ≤ lucas d' ∨ lucas d' ≤ lucas (d - 4) := by
  rcases Nat.lt_or_ge d' d with hlt | hge
  · right; exact lucas_mono_parity (by omega) (by omega)
  · left; exact lucas_mono_parity hge (by omega)

theorem cmp_up {d d' : ℕ} (h : d % 4 = d' % 4) :
    lucas d' ≤ lucas d ∨ lucas (d + 4) ≤ lucas d' := by
  rcases Nat.lt_or_ge d d' with hlt | hge
  · right; exact lucas_mono_parity (by omega) (by omega)
  · left; exact lucas_mono_parity hge (by omega)

theorem cmp_low {d d' : ℕ} (h : d % 4 = d' % 4) (h4 : d < 4) : lucas d ≤ lucas d' :=
  lucas_mono_parity (by omega) (by omega)

-- Section: Normal forms of the terms in `[F (n+8), F (n+9)]`

def Form (n u : ℕ) : Prop :=
  (∃ d, d % 4 = (n + 2) % 4 ∧ d ≤ n + 6 ∧ 5 * u + lucas d = lucas (n + 10)) ∨
  (∃ d, d % 4 = n % 4 ∧ d ≤ n + 8 ∧ 5 * u = lucas (n + 10) + lucas d) ∨
  u = lucas (n + 7) ∨
  (∃ d, d % 4 = (n + 1) % 4 ∧ d ≤ n + 1 ∧ u + lucas d = lucas (n + 7)) ∨
  (∃ d, d % 4 = (n + 3) % 4 ∧ d ≤ n + 3 ∧ u = lucas (n + 7) + lucas d)

theorem form_isTerm {n u : ℕ} (h : Form n u) : IsTerm u := by
  rcases h with ⟨d, h1, h2, h3⟩ | ⟨d, h1, h2, h3⟩ | hB | ⟨d, h1, h2, h3⟩ | ⟨d, h1, h2, h3⟩
  · obtain ⟨c, hc⟩ : ∃ c, n + 10 = d + 4 * c := ⟨(n + 10 - d) / 4, by omega⟩
    have h := fibprod_even (even_two_mul c) d
    have e : 2 * (2 * c) + d = n + 10 := by omega
    rw [e] at h
    exact Or.inl ⟨2 * c, 2 * c + d, by omega, by omega, by omega⟩
  · obtain ⟨c, hc⟩ : ∃ c, n + 10 = d + 4 * c + 2 := ⟨(n + 10 - d) / 4, by omega⟩
    have h := fibprod_odd (odd_two_mul_add_one c) d
    have e : 2 * (2 * c + 1) + d = n + 10 := by omega
    rw [e] at h
    exact Or.inl ⟨2 * c + 1, 2 * c + 1 + d, by omega, by omega, by omega⟩
  · exact Or.inr ⟨n + 7, 1, by omega, le_refl 1, by rw [hB, lucas_one, mul_one]⟩
  · obtain ⟨c, hc⟩ : ∃ c, n + 7 = d + 4 * c + 2 := ⟨(n + 7 - d) / 4, by omega⟩
    have h := lucprod_odd (odd_two_mul_add_one c) d
    have e : 2 * (2 * c + 1) + d = n + 7 := by omega
    rw [e] at h
    exact Or.inr ⟨2 * c + 1, 2 * c + 1 + d, by omega, by omega, by omega⟩
  · obtain ⟨c, hc⟩ : ∃ c, n + 7 = d + 4 * c := ⟨(n + 7 - d) / 4, by omega⟩
    have h := lucprod_even (even_two_mul c) d
    have e : 2 * (2 * c) + d = n + 7 := by omega
    rw [e] at h
    exact Or.inr ⟨2 * c, 2 * c + d, by omega, by omega, by omega⟩

theorem form_bd {n u : ℕ} (h : Form n u) :
    (5 * u < 34 * lucas n + 55 * lucas (n + 1) ∧
      ∃ d, d % 4 = (n + 2) % 4 ∧ d ≤ n + 6 ∧ 5 * u + lucas d = lucas (n + 10)) ∨
    (34 * lucas n + 55 * lucas (n + 1) < 5 * u ∧ 5 * u ≤ 36 * lucas n + 58 * lucas (n + 1) ∧
      ∃ d, d % 4 = n % 4 ∧ d ≤ n + 4 ∧ 5 * u = lucas (n + 10) + lucas d) ∨
    (5 * u = 47 * lucas n + 76 * lucas (n + 1)) ∨
    (u = 8 * lucas n + 13 * lucas (n + 1)) ∨
    (8 * lucas n + 12 * lucas (n + 1) ≤ u ∧ u < 8 * lucas n + 13 * lucas (n + 1) ∧
      ∃ d, d % 4 = (n + 1) % 4 ∧ d ≤ n + 1 ∧ u + lucas d = lucas (n + 7)) ∨
    (8 * lucas n + 13 * lucas (n + 1) < u ∧ u ≤ 9 * lucas n + 15 * lucas (n + 1) ∧
      ∃ d, d % 4 = (n + 3) % 4 ∧ d ≤ n + 3 ∧ u = lucas (n + 7) + lucas d) := by
  obtain ⟨L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lucas_unf n
  have hx := lucas_pos n
  have hy := lucas_pos (n + 1)
  rcases h with ⟨d, h1, h2, h3⟩ | ⟨d, h1, h2, h3⟩ | hB | ⟨d, h1, h2, h3⟩ | ⟨d, h1, h2, h3⟩
  · have p := lucas_pos d
    exact Or.inl ⟨by omega, d, h1, h2, h3⟩
  · have p := lucas_pos d
    by_cases hd : d = n + 8
    · subst hd
      exact Or.inr (Or.inr (Or.inl (by omega)))
    · have hd4 : d ≤ n + 4 := by omega
      have m : lucas d ≤ lucas (n + 4) := lucas_mono_parity hd4 (by omega)
      exact Or.inr (Or.inl ⟨by omega, by omega, d, h1, hd4, h3⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · have p := lucas_pos d
    have m : lucas d ≤ lucas (n + 1) := lucas_mono_parity h2 (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, d, h1, h2, h3⟩))))
  · have p := lucas_pos d
    have m : lucas d ≤ lucas (n + 3) := lucas_mono_parity h2 (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, d, h1, h2, h3⟩))))

theorem form_fibk (n : ℕ) : Form n (Nat.fib (n + 8)) := by
  obtain ⟨L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lucas_unf n
  have hf : lucas (n + 9) + lucas (n + 7) = 5 * Nat.fib (n + 8) := lucas_L0 (n + 7)
  exact Or.inl ⟨n + 6, by omega, le_refl _, by omega⟩

theorem form_fibk1 (n : ℕ) : Form n (Nat.fib (n + 9)) := by
  have hf : lucas (n + 10) + lucas (n + 8) = 5 * Nat.fib (n + 9) := lucas_L0 (n + 8)
  exact Or.inr (Or.inl ⟨n + 8, by omega, le_refl _, by omega⟩)

theorem fib_mul_le (a b : ℕ) : Nat.fib (a + 1) * Nat.fib (b + 1) ≤ Nat.fib (a + b + 1) := by
  rw [Nat.fib_add a b]; exact Nat.le_add_left _ _

theorem fib_le_mul (a b : ℕ) : Nat.fib (a + b) ≤ Nat.fib (a + 1) * Nat.fib (b + 1) := by
  cases a with
  | zero => simpa using (Nat.fib_le_fib_succ (n := b))
  | succ a =>
    have h : Nat.fib (a + b + 1) = Nat.fib a * Nat.fib b + Nat.fib (a + 1) * Nat.fib (b + 1) :=
      Nat.fib_add a b
    have e : a + 1 + b = a + b + 1 := by omega
    have h2 : Nat.fib (a + 1 + 1) = Nat.fib a + Nat.fib (a + 1) := Nat.fib_add_two
    have h3 : Nat.fib a * Nat.fib b ≤ Nat.fib a * Nat.fib (b + 1) :=
      Nat.mul_le_mul_left _ Nat.fib_le_fib_succ
    rw [e, h, h2, add_mul]
    omega

theorem fib_class (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (h1 : Nat.fib (n + 8) ≤ Nat.fib a * Nat.fib b) (h2 : Nat.fib a * Nat.fib b ≤ Nat.fib (n + 9)) :
    Form n (Nat.fib a * Nat.fib b) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = a' + 1 + d := ⟨b - (a' + 1), by omega⟩
  have eb : a' + 1 + d = a' + d + 1 := by omega
  rw [eb] at h1 h2 ⊢
  have lo : Nat.fib (a' + (a' + d)) ≤ Nat.fib (a' + 1) * Nat.fib (a' + d + 1) := fib_le_mul a' (a' + d)
  have hi : Nat.fib (a' + 1) * Nat.fib (a' + d + 1) ≤ Nat.fib (a' + (a' + d) + 1) :=
    fib_mul_le a' (a' + d)
  rcases Nat.lt_trichotomy (a' + (a' + d)) (n + 8) with hlt | heq | hgt
  · have hF : Nat.fib (a' + (a' + d) + 1) ≤ Nat.fib (n + 8) := Nat.fib_mono (by omega)
    have e : Nat.fib (a' + 1) * Nat.fib (a' + d + 1) = Nat.fib (n + 8) := by omega
    rw [e]; exact form_fibk n
  · rcases Nat.even_or_odd (a' + 1) with hev | hod
    · have h := fibprod_even hev d
      rw [eb] at h
      have e : 2 * (a' + 1) + d = n + 10 := by omega
      rw [e] at h
      obtain ⟨c, hc⟩ := hev
      exact Or.inl ⟨d, by omega, by omega, h⟩
    · have h := fibprod_odd hod d
      rw [eb] at h
      have e : 2 * (a' + 1) + d = n + 10 := by omega
      rw [e] at h
      obtain ⟨c, hc⟩ := hod
      exact Or.inr (Or.inl ⟨d, by omega, by omega, h⟩)
  · have hF : Nat.fib (n + 9) ≤ Nat.fib (a' + (a' + d)) := Nat.fib_mono (by omega)
    have e : Nat.fib (a' + 1) * Nat.fib (a' + d + 1) = Nat.fib (n + 9) := by omega
    rw [e]; exact form_fibk1 n

theorem luc_class (n a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (h1 : Nat.fib (n + 8) ≤ lucas a * lucas b) (h2 : lucas a * lucas b ≤ Nat.fib (n + 9)) :
    Form n (lucas a * lucas b) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have h21 : 21 ≤ Nat.fib (n + 8) := by
    have h : Nat.fib 8 ≤ Nat.fib (n + 8) := Nat.fib_mono (by omega)
    have e : Nat.fib 8 = 21 := by decide
    omega
  have pd := lucas_pos d
  rcases Nat.even_or_odd a with hev | hod
  · have hrep := lucprod_even hev d
    obtain ⟨c, hc⟩ := hev
    have hs_lo : Nat.fib (2 * a + d + 1) < lucas (2 * a + d) := fib_succ_lt_lucas _ (by omega)
    rcases Nat.lt_trichotomy (2 * a + d) (n + 7) with hlt | heq | hgt
    · by_cases hs4 : 2 * a + d = 4
      · exfalso
        have hd0 : d = 0 := by omega
        have e4 : lucas 4 = 7 := by decide
        have e0 : lucas d = 2 := by rw [hd0]; exact lucas_zero
        rw [hs4] at hrep
        omega
      · obtain ⟨e, he⟩ : ∃ e, 2 * a + d = e + 5 := ⟨2 * a + d - 5, by omega⟩
        have hm : lucas d ≤ lucas (e + 1) := lucas_mono_parity (by omega) (by omega)
        have hH := lucas_add_le_fib e
        have hF : Nat.fib (e + 7) ≤ Nat.fib (n + 8) := Nat.fib_mono (by omega)
        rw [he] at hrep
        have eq : lucas a * lucas (a + d) = Nat.fib (n + 8) := by omega
        rw [eq]; exact form_fibk n
    · rw [heq] at hrep
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, by omega, by omega, hrep⟩)))
    · exfalso
      have hF : Nat.fib (n + 9) ≤ Nat.fib (2 * a + d + 1) := Nat.fib_mono (by omega)
      omega
  · have hrep := lucprod_odd hod d
    obtain ⟨c, hc⟩ := hod
    by_cases hc0 : c = 0
    · have ha1 : a = 1 := by omega
      subst ha1
      have e1d : 1 + d = d + 1 := by omega
      rw [lucas_one, one_mul, e1d] at h1 h2 ⊢
      by_cases hd2 : d < 2
      · exfalso
        have e1 : lucas (0 + 1) = 1 := lucas_one
        have e2 : lucas (1 + 1) = 3 := lucas_two
        have hd : d = 0 ∨ d = 1 := by omega
        rcases hd with rfl | rfl
        · omega
        · omega
      · have hA : Nat.fib (d + 2) < lucas (d + 1) := fib_succ_lt_lucas (d + 1) (by omega)
        have hBb : lucas (d + 1) < Nat.fib (d + 3) := lucas_lt_fib_add_two (d + 1) (by omega)
        have hd6 : d ≤ n + 6 := by
          by_contra hcon
          have hF : Nat.fib (n + 9) ≤ Nat.fib (d + 2) := Nat.fib_mono (by omega)
          omega
        have hd6' : n + 6 ≤ d := by
          by_contra hcon
          have hF : Nat.fib (d + 3) ≤ Nat.fib (n + 8) := Nat.fib_mono (by omega)
          omega
        have hd : d = n + 6 := by omega
        subst hd
        exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨e, he⟩ : ∃ e, 2 * a + d = e + 6 := ⟨2 * a + d - 6, by omega⟩
      have hm : lucas d ≤ lucas e := lucas_mono_parity (by omega) (by omega)
      have hH4 := fib_add_lucas_lt e
      have hH2 : lucas (e + 6) < Nat.fib (e + 8) := lucas_lt_fib_add_two (e + 6) (by omega)
      rw [he] at hrep
      have hle : e + 6 ≤ n + 7 := by
        by_contra hcon
        have hF : Nat.fib (n + 9) ≤ Nat.fib (e + 7) := Nat.fib_mono (by omega)
        omega
      have hge : n + 7 ≤ e + 6 := by
        by_contra hcon
        have hF : Nat.fib (e + 8) ≤ Nat.fib (n + 8) := Nat.fib_mono (by omega)
        omega
      have hE : e + 6 = n + 7 := by omega
      rw [hE] at hrep
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, by omega, by omega, hrep⟩)))

theorem classify {n u : ℕ} (hu : IsTerm u) (h1 : Nat.fib (n + 8) ≤ u) (h2 : u ≤ Nat.fib (n + 9)) :
    Form n u := by
  rcases hu with ⟨i, j, hi, hj, rfl⟩ | ⟨i, j, hi, hj, rfl⟩
  · rcases le_total i j with h | h
    · exact fib_class n i j hi h h1 h2
    · rw [Nat.mul_comm (Nat.fib i) (Nat.fib j)] at h1 h2 ⊢
      exact fib_class n j i hj h h1 h2
  · rcases le_total i j with h | h
    · exact luc_class n i j hi h h1 h2
    · rw [Nat.mul_comm (lucas i) (lucas j)] at h1 h2 ⊢
      exact luc_class n j i hj h h1 h2

-- Section: The successor of a term inside `[F (n+8), F (n+9))`

theorem par_of_mod4 {a b : ℕ} (h : a % 4 = b % 4) : a % 2 = b % 2 := by omega

theorem par_add4 {a b : ℕ} (h : a % 4 = b % 4) : (a + 4) % 2 = b % 2 := by omega

theorem par_add4' {a b : ℕ} (h : a % 4 = b % 4) : (a + 4) % 2 = (b + 4) % 2 := by omega

theorem par_mod4 (a : ℕ) : a % 4 % 2 = a % 2 := by omega

theorem idx_Ap {n d : ℕ} (h1 : d % 4 = n % 4) (h2 : d ≤ n + 8) (h3 : d ≠ n + 8) : d ≤ n + 4 := by
  omega

theorem idx_Ap2 {n d : ℕ} (h1 : d % 4 = n % 4) (h4 : d ≤ n + 4) (h : ¬ d ≤ n) : d = n + 4 := by
  omega

theorem idx_Cp {n d : ℕ} (h1 : d % 4 = (n + 3) % 4) (h2 : d ≤ n + 3) (h : ¬ d + 4 ≤ n + 3) :
    d = n + 3 := by
  omega

theorem key_Am {n d t : ℕ} (hd1 : d % 4 = (n + 2) % 4) (h4 : ¬ 4 ≤ d)
    (hd3 : 5 * t + lucas d = lucas (n + 10)) :
    ∃ d', d' % 4 = n % 4 ∧ d' ≤ n + 8 ∧ 5 * (t + 1) = lucas (n + 10) + lucas d' := by
  have h0 := lucas_zero
  have h1 := lucas_one
  have h2 := lucas_two
  have h3 := lucas_three
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨2, by omega, by omega, by omega⟩
  · exact ⟨3, by omega, by omega, by omega⟩
  · exact ⟨0, by omega, by omega, by omega⟩
  · exact ⟨1, by omega, by omega, by omega⟩

theorem succ_Am (n t : ℕ) (d : ℕ) (hd1 : d % 4 = (n + 2) % 4) (hd2 : d ≤ n + 6)
    (hd3 : 5 * t + lucas d = lucas (n + 10))
    (hlt : t < Nat.fib (n + 9)) :
    ∃ s, t < s ∧ IsTerm s ∧ IsTerm (s - t) ∧ s ≤ Nat.fib (n + 9) ∧
      ∀ u, Form n u → u ≤ t ∨ s ≤ u := by
  obtain ⟨L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lucas_unf n
  have F9 : lucas (n + 10) + lucas (n + 8) = 5 * Nat.fib (n + 9) := lucas_L0 (n + 8)
  have hx := lucas_pos n
  have hy := lucas_pos (n + 1)
  by_cases h4 : 4 ≤ d
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' h4
    have A := lucas_add_four e
    have pe := lucas_pos e
    have hfp : 0 < Nat.fib (e + 2) := Nat.fib_pos.mpr (Nat.succ_pos _)
    have hs : 5 * (t + Nat.fib (e + 2)) + lucas e = lucas (n + 10) := by linarith
    refine ⟨t + Nat.fib (e + 2), Nat.lt_add_of_pos_right hfp, ?_, ?_, by linarith, ?_⟩
    · exact form_isTerm (n := n) (Or.inl ⟨e, (Nat.add_mod_right e 4).symm.trans hd1,
        le_trans (Nat.le_add_right e 4) hd2, hs⟩)
    · rw [Nat.add_sub_cancel_left]
      exact Or.inl ⟨e + 2, 1, Nat.le_add_left 1 (e + 1), le_refl 1, by rw [Nat.fib_one, mul_one]⟩
    · intro u hu
      rcases form_bd hu with ⟨b1, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩ | b | b |
        ⟨b1, b2, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩
      · rcases cmp_down (d := e + 4) (d' := d') (hd1.trans e1.symm) (Nat.le_add_left 4 e) with c | c
        · left; linarith
        · rw [Nat.add_sub_cancel] at c
          right; linarith
      · right; linarith
      · right; linarith
      · right; linarith
      · right; linarith
      · right; linarith
  · obtain ⟨d', k1, k2, k3⟩ := key_Am hd1 h4 hd3
    refine ⟨t + 1, Nat.lt_succ_self t, ?_, ?_, hlt, ?_⟩
    · exact form_isTerm (n := n) (Or.inr (Or.inl ⟨d', k1, k2, k3⟩))
    · rw [Nat.add_sub_cancel_left]
      exact Or.inl ⟨1, 1, le_refl 1, le_refl 1, by decide⟩
    · intro u _
      exact (Nat.lt_or_ge t u).symm

theorem succ_Ap (n t : ℕ) (d : ℕ) (hd1 : d % 4 = n % 4) (hd2 : d ≤ n + 8)
    (hd3 : 5 * t = lucas (n + 10) + lucas d)
    (hlt : t < Nat.fib (n + 9)) :
    ∃ s, t < s ∧ IsTerm s ∧ IsTerm (s - t) ∧ s ≤ Nat.fib (n + 9) ∧
      ∀ u, Form n u → u ≤ t ∨ s ≤ u := by
  obtain ⟨L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lucas_unf n
  have F1 : lucas (n + 2) + lucas n = 5 * Nat.fib (n + 1) := lucas_L0 n
  have F9 : lucas (n + 10) + lucas (n + 8) = 5 * Nat.fib (n + 9) := lucas_L0 (n + 8)
  have hx := lucas_pos n
  have hy := lucas_pos (n + 1)
  have pd := lucas_pos d
  have hd8 : d ≠ n + 8 := by
    rintro rfl
    linarith
  have hd4 : d ≤ n + 4 := idx_Ap hd1 hd2 hd8
  by_cases hdn : d ≤ n
  · have A := lucas_add_four d
    have hfp : 0 < Nat.fib (d + 2) := Nat.fib_pos.mpr (Nat.succ_pos _)
    have m : lucas (d + 4) ≤ lucas (n + 4) :=
      lucas_mono_parity (Nat.add_le_add_right hdn 4) (par_add4' hd1)
    have hs : 5 * (t + Nat.fib (d + 2)) = lucas (n + 10) + lucas (d + 4) := by linarith
    refine ⟨t + Nat.fib (d + 2), Nat.lt_add_of_pos_right hfp, ?_, ?_, by linarith, ?_⟩
    · exact form_isTerm (n := n) (Or.inr (Or.inl ⟨d + 4, (Nat.add_mod_right d 4).trans hd1,
        Nat.add_le_add_right hd4 4, hs⟩))
    · rw [Nat.add_sub_cancel_left]
      exact Or.inl ⟨d + 2, 1, Nat.le_add_left 1 (d + 1), le_refl 1, by rw [Nat.fib_one, mul_one]⟩
    · intro u hu
      rcases form_bd hu with ⟨b1, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩ | b | b |
        ⟨b1, b2, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩
      · left; linarith
      · rcases cmp_up (d := d) (d' := d') (hd1.trans e1.symm) with c | c
        · left; linarith
        · right; linarith
      · right; linarith
      · right; linarith
      · right; linarith
      · right; linarith
  · have hd : d = n + 4 := idx_Ap2 hd1 hd4 hdn
    subst hd
    have hfp : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
    have hs : t + 2 * Nat.fib (n + 1) + lucas (n + 1) = lucas (n + 7) := by linarith
    refine ⟨t + 2 * Nat.fib (n + 1), by linarith, ?_, ?_, by linarith, ?_⟩
    · exact form_isTerm (n := n)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨n + 1, rfl, le_refl _, hs⟩))))
    · rw [Nat.add_sub_cancel_left]
      exact Or.inl ⟨3, n + 1, by norm_num, Nat.le_add_left 1 n, by
        have h3 : Nat.fib 3 = 2 := by decide
        rw [h3]⟩
    · intro u hu
      rcases form_bd hu with ⟨b1, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩ | b | b |
        ⟨b1, b2, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩
      · left; linarith
      · left; linarith
      · right; linarith
      · right; linarith
      · right; linarith
      · right; linarith

theorem succ_B (n t : ℕ) (hB : t = lucas (n + 7)) :
    ∃ s, t < s ∧ IsTerm s ∧ IsTerm (s - t) ∧ s ≤ Nat.fib (n + 9) ∧
      ∀ u, Form n u → u ≤ t ∨ s ≤ u := by
  obtain ⟨L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lucas_unf n
  have F9 : lucas (n + 10) + lucas (n + 8) = 5 * Nat.fib (n + 9) := lucas_L0 (n + 8)
  have hx := lucas_pos n
  have hy := lucas_pos (n + 1)
  have hd0 : (n + 3) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have p0 := lucas_pos ((n + 3) % 4)
  have m : lucas ((n + 3) % 4) ≤ lucas (n + 3) :=
    lucas_mono_parity (Nat.mod_le _ _) (par_mod4 (n + 3))
  refine ⟨t + lucas ((n + 3) % 4), Nat.lt_add_of_pos_right p0, ?_, ?_, by linarith, ?_⟩
  · exact form_isTerm (n := n) (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨(n + 3) % 4, Nat.mod_mod _ _, Nat.mod_le _ _, by rw [hB]⟩))))
  · rw [Nat.add_sub_cancel_left]
    exact lucas_isTerm _
  · intro u hu
    rcases form_bd hu with ⟨b1, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩ | b | b |
      ⟨b1, b2, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩
    · left; linarith
    · left; linarith
    · right; linarith
    · left; linarith
    · left; linarith
    · have c := cmp_low (d := (n + 3) % 4) (d' := d') ((Nat.mod_mod _ _).trans e1.symm) hd0
      right; linarith

theorem succ_Cm (n t : ℕ) (d : ℕ) (hd1 : d % 4 = (n + 1) % 4) (hd2 : d ≤ n + 1)
    (hd3 : t + lucas d = lucas (n + 7)) :
    ∃ s, t < s ∧ IsTerm s ∧ IsTerm (s - t) ∧ s ≤ Nat.fib (n + 9) ∧
      ∀ u, Form n u → u ≤ t ∨ s ≤ u := by
  obtain ⟨L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lucas_unf n
  have F9 : lucas (n + 10) + lucas (n + 8) = 5 * Nat.fib (n + 9) := lucas_L0 (n + 8)
  have hx := lucas_pos n
  have hy := lucas_pos (n + 1)
  have pd := lucas_pos d
  have m : lucas d ≤ lucas (n + 1) := lucas_mono_parity hd2 (par_of_mod4 hd1)
  by_cases h4 : 4 ≤ d
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' h4
    have A := lucas_add_four e
    have pe := lucas_pos e
    have hfp : 0 < Nat.fib (e + 2) := Nat.fib_pos.mpr (Nat.succ_pos _)
    have hs : t + 5 * Nat.fib (e + 2) + lucas e = lucas (n + 7) := by linarith
    refine ⟨t + 5 * Nat.fib (e + 2), by linarith, ?_, ?_, by linarith, ?_⟩
    · exact form_isTerm (n := n)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, (Nat.add_mod_right e 4).symm.trans hd1,
          le_trans (Nat.le_add_right e 4) hd2, hs⟩))))
    · rw [Nat.add_sub_cancel_left]
      exact Or.inl ⟨5, e + 2, by norm_num, Nat.le_add_left 1 (e + 1), by
        have h5 : Nat.fib 5 = 5 := by decide
        rw [h5]⟩
    · intro u hu
      rcases form_bd hu with ⟨b1, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩ | b | b |
        ⟨b1, b2, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩
      · left; linarith
      · left; linarith
      · right; linarith
      · right; linarith
      · rcases cmp_down (d := e + 4) (d' := d') (hd1.trans e1.symm) (Nat.le_add_left 4 e) with c | c
        · left; linarith
        · rw [Nat.add_sub_cancel] at c
          right; linarith
      · right; linarith
  · refine ⟨t + lucas d, Nat.lt_add_of_pos_right pd, ?_, ?_, by linarith, ?_⟩
    · exact form_isTerm (n := n) (Or.inr (Or.inr (Or.inl hd3)))
    · rw [Nat.add_sub_cancel_left]
      exact lucas_isTerm _
    · intro u hu
      rcases form_bd hu with ⟨b1, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩ | b | b |
        ⟨b1, b2, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩
      · left; linarith
      · left; linarith
      · right; linarith
      · right; linarith
      · have c := cmp_low (d := d) (d' := d') (hd1.trans e1.symm) (Nat.lt_of_not_le h4)
        left; linarith
      · right; linarith

theorem succ_Cp (n t : ℕ) (d : ℕ) (hd1 : d % 4 = (n + 3) % 4) (hd2 : d ≤ n + 3)
    (hd3 : t = lucas (n + 7) + lucas d) :
    ∃ s, t < s ∧ IsTerm s ∧ IsTerm (s - t) ∧ s ≤ Nat.fib (n + 9) ∧
      ∀ u, Form n u → u ≤ t ∨ s ≤ u := by
  obtain ⟨L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lucas_unf n
  have F1 : lucas (n + 2) + lucas n = 5 * Nat.fib (n + 1) := lucas_L0 n
  have F9 : lucas (n + 10) + lucas (n + 8) = 5 * Nat.fib (n + 9) := lucas_L0 (n + 8)
  have hx := lucas_pos n
  have hy := lucas_pos (n + 1)
  have pd := lucas_pos d
  have m : lucas d ≤ lucas (n + 3) := lucas_mono_parity hd2 (par_of_mod4 hd1)
  by_cases hdn : d + 4 ≤ n + 3
  · have A := lucas_add_four d
    have hfp : 0 < Nat.fib (d + 2) := Nat.fib_pos.mpr (Nat.succ_pos _)
    have m4 : lucas (d + 4) ≤ lucas (n + 3) := lucas_mono_parity hdn (par_add4 hd1)
    have hs : t + 5 * Nat.fib (d + 2) = lucas (n + 7) + lucas (d + 4) := by linarith
    refine ⟨t + 5 * Nat.fib (d + 2), by linarith, ?_, ?_, by linarith, ?_⟩
    · exact form_isTerm (n := n)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨d + 4, (Nat.add_mod_right d 4).trans hd1, hdn, hs⟩))))
    · rw [Nat.add_sub_cancel_left]
      exact Or.inl ⟨5, d + 2, by norm_num, Nat.le_add_left 1 (d + 1), by
        have h5 : Nat.fib 5 = 5 := by decide
        rw [h5]⟩
    · intro u hu
      rcases form_bd hu with ⟨b1, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩ | b | b |
        ⟨b1, b2, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩
      · left; linarith
      · left; linarith
      · right; linarith
      · left; linarith
      · left; linarith
      · rcases cmp_up (d := d) (d' := d') (hd1.trans e1.symm) with c | c
        · left; linarith
        · right; linarith
  · have hd : d = n + 3 := idx_Cp hd1 hd2 hdn
    subst hd
    have hfp : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
    have hs : t + Nat.fib (n + 1) = Nat.fib (n + 9) := by linarith
    refine ⟨t + Nat.fib (n + 1), Nat.lt_add_of_pos_right hfp, ?_, ?_, le_of_eq hs, ?_⟩
    · exact Or.inl ⟨n + 9, 1, Nat.le_add_left 1 (n + 8), le_refl 1, by
        rw [hs, Nat.fib_one, mul_one]⟩
    · rw [Nat.add_sub_cancel_left]
      exact Or.inl ⟨n + 1, 1, Nat.le_add_left 1 n, le_refl 1, by rw [Nat.fib_one, mul_one]⟩
    · intro u hu
      rcases form_bd hu with ⟨b1, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩ | b | b |
        ⟨b1, b2, d', e1, e2, e3⟩ | ⟨b1, b2, d', e1, e2, e3⟩
      · left; linarith
      · left; linarith
      · right; linarith
      · left; linarith
      · left; linarith
      · left; linarith

theorem succ_thm (n t : ℕ) (ht : Form n t) (hlt : t < Nat.fib (n + 9)) :
    ∃ s, t < s ∧ IsTerm s ∧ IsTerm (s - t) ∧ s ≤ Nat.fib (n + 9) ∧
      ∀ u, Form n u → u ≤ t ∨ s ≤ u := by
  rcases ht with ⟨d, hd1, hd2, hd3⟩ | ⟨d, hd1, hd2, hd3⟩ | hB | ⟨d, hd1, hd2, hd3⟩ |
    ⟨d, hd1, hd2, hd3⟩
  · exact succ_Am n t d hd1 hd2 hd3 hlt
  · exact succ_Ap n t d hd1 hd2 hd3 hlt
  · exact succ_B n t hB
  · exact succ_Cm n t d hd1 hd2 hd3
  · exact succ_Cp n t d hd1 hd2 hd3

-- Section: The terms below `21`

def smallList : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21]

theorem small_gap : ∀ t ∈ smallList, ∀ t' ∈ smallList, t < t' →
    (∀ u ∈ smallList, u ≤ t ∨ t' ≤ u) → (t' - t = 1 ∨ t' - t = 2 ∨ t' - t = 3) := by
  decide +kernel

theorem fib_small : ∀ i ∈ List.range 9, ∀ j ∈ List.range 9, 1 ≤ i → 1 ≤ j →
    Nat.fib i * Nat.fib j ≤ 21 → Nat.fib i * Nat.fib j ∈ smallList := by
  decide +kernel

theorem luc_small : ∀ i ∈ List.range 7, ∀ j ∈ List.range 7, 1 ≤ i → 1 ≤ j →
    lucas i * lucas j ≤ 21 → lucas i * lucas j ∈ smallList := by
  decide +kernel

theorem lucas_ge_29 {i : ℕ} (h : 7 ≤ i) : 29 ≤ lucas i := by
  have e7 : lucas 7 = 29 := by decide
  have e8 : lucas 8 = 47 := by decide
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  · have h8 := lucas_mono_parity (a := 8) (b := i) (by omega) (by omega)
    omega
  · have h7 := lucas_mono_parity (a := 7) (b := i) h (by omega)
    omega

theorem small_mem {u : ℕ} (hu : IsTerm u) (h : u ≤ 21) : u ∈ smallList := by
  rcases hu with ⟨i, j, hi, hj, rfl⟩ | ⟨i, j, hi, hj, rfl⟩
  · have pi : 0 < Nat.fib i := Nat.fib_pos.mpr hi
    have pj : 0 < Nat.fib j := Nat.fib_pos.mpr hj
    have e9 : Nat.fib 9 = 34 := by decide
    have hi9 : i < 9 := by
      by_contra hcon
      have h34 : Nat.fib 9 ≤ Nat.fib i := Nat.fib_mono (by omega)
      have hm : Nat.fib i * 1 ≤ Nat.fib i * Nat.fib j := Nat.mul_le_mul_left _ pj
      omega
    have hj9 : j < 9 := by
      by_contra hcon
      have h34 : Nat.fib 9 ≤ Nat.fib j := Nat.fib_mono (by omega)
      have hm : 1 * Nat.fib j ≤ Nat.fib i * Nat.fib j := Nat.mul_le_mul_right _ pi
      omega
    exact fib_small i (List.mem_range.mpr hi9) j (List.mem_range.mpr hj9) hi hj h
  · have pi := lucas_pos i
    have pj := lucas_pos j
    have hi7 : i < 7 := by
      by_contra hcon
      have h29 : 29 ≤ lucas i := lucas_ge_29 (by omega)
      have hm : lucas i * 1 ≤ lucas i * lucas j := Nat.mul_le_mul_left _ pj
      omega
    have hj7 : j < 7 := by
      by_contra hcon
      have h29 : 29 ≤ lucas j := lucas_ge_29 (by omega)
      have hm : 1 * lucas j ≤ lucas i * lucas j := Nat.mul_le_mul_right _ pi
      omega
    exact luc_small i (List.mem_range.mpr hi7) j (List.mem_range.mpr hj7) hi hj h

theorem small_term {u : ℕ} (h : u ∈ smallList) : IsTerm u := by
  simp only [smallList, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact Or.inl ⟨1, 1, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨3, 1, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨4, 1, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨3, 3, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨5, 1, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨3, 4, by norm_num, by norm_num, by decide⟩
  · exact Or.inr ⟨4, 1, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨6, 1, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨4, 4, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨3, 5, by norm_num, by norm_num, by decide⟩
  · exact Or.inr ⟨5, 1, by norm_num, by norm_num, by decide⟩
  · exact Or.inr ⟨2, 3, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨7, 1, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨4, 5, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨3, 6, by norm_num, by norm_num, by decide⟩
  · exact Or.inr ⟨6, 1, by norm_num, by norm_num, by decide⟩
  · exact Or.inl ⟨8, 1, by norm_num, by norm_num, by decide⟩

-- Section: Consecutive terms

theorem consecutive {t t' : ℕ} (ht : IsTerm t) (ht' : IsTerm t') (hlt : t < t')
    (hnext : ∀ u, IsTerm u → t < u → t' ≤ u) : IsTerm (t' - t) := by
  by_cases hsmall : t < 21
  · have h21 : IsTerm 21 := small_term (by decide)
    have ht'21 : t' ≤ 21 := hnext 21 h21 hsmall
    have m1 : t ∈ smallList := small_mem ht (by omega)
    have m2 : t' ∈ smallList := small_mem ht' ht'21
    have hg := small_gap t m1 t' m2 hlt (fun u hu => by
      by_cases h : u ≤ t
      · exact Or.inl h
      · exact Or.inr (hnext u (small_term hu) (by omega)))
    rcases hg with h | h | h
    · rw [h]; exact small_term (by decide)
    · rw [h]; exact small_term (by decide)
    · rw [h]; exact small_term (by decide)
  · have hk1 : Nat.fib (Nat.greatestFib t) ≤ t := Nat.fib_greatestFib_le t
    have hk2 : t < Nat.fib (Nat.greatestFib t + 1) := Nat.lt_fib_greatestFib_add_one t
    have hk8 : 8 ≤ Nat.greatestFib t := by
      rw [Nat.le_greatestFib]
      have e8 : Nat.fib 8 = 21 := by decide
      omega
    obtain ⟨m, hm⟩ : ∃ m, Nat.greatestFib t = m + 8 := ⟨Nat.greatestFib t - 8, by omega⟩
    rw [hm] at hk1 hk2
    have hk2' : t < Nat.fib (m + 9) := hk2
    have hF : Form m t := classify ht hk1 (le_of_lt hk2')
    obtain ⟨s, hts, hs, hd, hs9, hall⟩ := succ_thm m t hF hk2'
    have h1 : t' ≤ s := hnext s hs hts
    have hF' : Form m t' := classify ht' (by omega) (by omega)
    rcases hall t' hF' with h | h
    · omega
    · have e : t' = s := by omega
      rw [e]; exact hd

theorem isTerm_infinite : (Set.ofPred IsTerm).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun i : ℕ => Nat.fib (i + 2))
    Nat.fib_add_two_strictMono.injective
  intro i
  exact Or.inl ⟨i + 2, 1, by omega, le_refl 1, by rw [Nat.fib_one, mul_one]⟩

theorem next_le {n u : ℕ} (hinf : (Set.ofPred IsTerm).Infinite) (hu : IsTerm u)
    (h : Nat.nth IsTerm n < u) : Nat.nth IsTerm (n + 1) ≤ u := by
  classical
  have h1 : n < Nat.count IsTerm u := (Nat.lt_nth_iff_count_lt hinf).mpr h
  have h2 : Nat.nth IsTerm (n + 1) ≤ Nat.nth IsTerm (Nat.count IsTerm u) :=
    Nat.nth_monotone hinf h1
  rwa [Nat.nth_count hu] at h2

end W10K

theorem OMA.solution : type_of% @OMA.S_oeis_a272916.main := by
  intro n
  have hinf := W10K.isTerm_infinite
  show IsTerm (Nat.nth IsTerm (n + 1) - Nat.nth IsTerm n)
  exact W10K.consecutive (Nat.nth_mem_of_infinite hinf n) (Nat.nth_mem_of_infinite hinf (n + 1))
    (Nat.nth_strictMono hinf (Nat.lt_succ_self n))
    (fun u hu h => W10K.next_le hinf hu h)
