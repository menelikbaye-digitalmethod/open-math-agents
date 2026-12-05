import OMAStatements.S_oeis_a344962

-- Problem: A344962: a(n) is the position in A341258 of the reversal of the n-th word in A341258.
-- Statement: statements/oeis-a344962.lean (declaration OMA.S_oeis_a344962.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Proof of the conjecture of Clark Kimberling (OEIS A344962, Jul 10 2021): a(n) = A344682(n),
-- where A344682 is due to Remy Sigrist. AI-assisted (Claude).
--
-- Write g for the golden ratio, s(m) = floor(m*g) and t(m) = s(m) + m.
-- 1. (`s_s_lt_t`, `t_lt_s_s`, `cover`) s(s(n)) < t(n) < s(s(n)+1), and every n >= 1 is
--    s(k+1) or t(k+1). So t lists the complement of s, s'(s(k+1)) = k and t'(t(k+1)) = k.
-- 2. (`w_s`, `w_t`) Hence w(s(k+1)) = 0w(k) and w(t(k+1)) = 1w(k), with w(0) empty. The position
--    of a word is P(empty) = 0, P(0u) = s(P(u)+1), P(1u) = t(P(u)+1) (`w_P`, `P_surj`).
-- 3. (`shift`) For any list c of binary digits, with E_j(c) = sum_k c_k * Fib(k+j):
--    s(E_2(c) + 1) = E_3(c) + 1, since 0 < g*(E_2(c)+1) - (E_3(c)+1) < 1 by induction on c.
-- 4. (`ev_cd`) So P(u) = E_2(cd u), where cd u replaces each letter 0 of u by the digit 1 and
--    each letter 1 by the digits 0,1 (least significant digit first). Let cN(u) be the number
--    with binary digits cd u.
-- 5. (`c_strictMono`, `c_noAdj`, `c_surj`, `nth_eq`) n -> cN(word of n) is strictly increasing
--    and its range is the set of numbers with no adjacent 0's in binary, so it is A003754(n+1).
-- 6. (`cd_rev`) Reversing all but the leading binary digit of cN(u) gives cN(reverse u). Hence
--    A344682(n) = E_2(cd (reverse u)) = P(reverse u) = a(n), u the word of n.

namespace OMA.P_oeis_a344962

open OMA.S_oeis_a344962

/-! ### The golden ratio -/

lemma g_sq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
  have h := Real.goldenRatio_sq
  rw [sq] at h
  exact h

lemma g_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio

lemma g_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two

lemma g_irr (a b : ℕ) (ha : 0 < a) : (a : ℝ) * Real.goldenRatio ≠ b := by
  intro h
  apply Real.goldenRatio_irrational
  refine ⟨(b : ℚ) / (a : ℚ), ?_⟩
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast
  rw [div_eq_iff (ne_of_gt ha')]
  linarith

/-! ### The Wythoff sequences -/

noncomputable def s (m : ℕ) : ℕ := ⌊(m : ℝ) * Real.goldenRatio⌋₊

noncomputable def t (m : ℕ) : ℕ := s m + m

lemma s_le (m : ℕ) : (s m : ℝ) ≤ m * Real.goldenRatio :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (le_of_lt Real.goldenRatio_pos))

lemma lt_s (m : ℕ) : (m : ℝ) * Real.goldenRatio < s m + 1 := Nat.lt_floor_add_one _

lemma s_lt (m : ℕ) (hm : 0 < m) : (s m : ℝ) < m * Real.goldenRatio :=
  lt_of_le_of_ne (s_le m) (fun h => g_irr m (s m) hm h.symm)

lemma s_eq (m n : ℕ) (h1 : (n : ℝ) ≤ m * Real.goldenRatio)
    (h2 : (m : ℝ) * Real.goldenRatio < n + 1) : s m = n :=
  (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg m) (le_of_lt Real.goldenRatio_pos))).2 ⟨h1, h2⟩

lemma le_s (m n : ℕ) (h : (n : ℝ) ≤ m * Real.goldenRatio) : n ≤ s m := Nat.le_floor h

lemma s_strictMono : StrictMono s := by
  intro a b h
  have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
  have h2 := s_le a
  have h3 := g_gt
  have h4 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h5 : s a + 1 ≤ s b := by
    apply le_s
    push_cast
    nlinarith
  omega

lemma self_le_s (m : ℕ) : m ≤ s m := by
  apply le_s
  have h3 := g_gt
  have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

lemma s_one : s 1 = 1 := by
  apply s_eq
  · have := g_gt
    push_cast
    linarith
  · have := g_lt
    push_cast
    linarith

lemma t_one : t 1 = 2 := by
  unfold t
  rw [s_one]

lemma s_s_lt_t (n : ℕ) (hn : 0 < n) : s (s n) < t n := by
  have h1 := s_le (s n)
  have h2 := s_lt n hn
  have h3 := g_gt
  have h4 := g_sq
  have h5 := mul_pos (sub_pos.2 h3) (sub_pos.2 h2)
  have h6 : (s (s n) : ℝ) < ((s n + n : ℕ) : ℝ) := by
    push_cast
    nlinarith
  unfold t
  exact_mod_cast h6

lemma t_lt_s_s (n : ℕ) : t n < s (s n + 1) := by
  have h2 := lt_s n
  have h3 := g_gt
  have h4 := g_sq
  have h5 := mul_pos (sub_pos.2 h3) (sub_pos.2 h2)
  have h6 : s n + n + 1 ≤ s (s n + 1) := by
    apply le_s
    push_cast
    nlinarith
  unfold t
  omega

lemma t_ne_s (n m : ℕ) (hn : 0 < n) : t n ≠ s m := by
  intro h
  rcases Nat.lt_or_ge (s n) m with h1 | h1
  · have h2 := s_strictMono.monotone (show s n + 1 ≤ m from h1)
    have h3 := t_lt_s_s n
    omega
  · have h2 := s_strictMono.monotone h1
    have h3 := s_s_lt_t n hn
    omega

lemma cover (n : ℕ) (hn : 1 ≤ n) : ∃ k, n = s (k + 1) ∨ n = t (k + 1) := by
  by_cases h : s (⌊(n : ℝ) / Real.goldenRatio⌋₊ + 1) = n
  · exact ⟨_, Or.inl h.symm⟩
  · have hg := g_gt
    have hg0 : (0 : ℝ) < Real.goldenRatio := Real.goldenRatio_pos
    have hsq := g_sq
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨m, hm⟩ : ∃ m, m = ⌊(n : ℝ) / Real.goldenRatio⌋₊ := ⟨_, rfl⟩
    rw [← hm] at h
    have h1 : (m : ℝ) ≤ n / Real.goldenRatio := by
      rw [hm]
      exact Nat.floor_le (by positivity)
    have h2 : (n : ℝ) / Real.goldenRatio < m + 1 := by
      rw [hm]
      exact Nat.lt_floor_add_one _
    rw [le_div_iff₀ hg0] at h1
    rw [div_lt_iff₀ hg0] at h2
    have h3 : n ≤ s (m + 1) := by
      apply le_s
      push_cast
      linarith
    have h4 : n + 1 ≤ s (m + 1) := by
      rcases Nat.lt_or_ge n (s (m + 1)) with h5 | h5
      · exact h5
      · exact absurd (le_antisymm h5 h3) h
    have h5 := s_lt (m + 1) (Nat.succ_pos m)
    have h6 : (n : ℝ) + 1 ≤ s (m + 1) := by exact_mod_cast h4
    push_cast at h5
    have h7 : (m : ℝ) < n := by
      have h8 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have h8 : m < n := by exact_mod_cast h7
    obtain ⟨j, hj⟩ : ∃ j, n = m + (j + 1) := ⟨n - m - 1, by omega⟩
    refine ⟨j, Or.inr ?_⟩
    have h9 : (n : ℝ) = m + (j + 1) := by exact_mod_cast hj
    have h10 : s (j + 1) = m := by
      apply s_eq
      · push_cast
        nlinarith
      · push_cast
        nlinarith
    unfold t
    omega

/-! ### The counting functions and the words -/

lemma inS_true (n : ℕ) : inS n = true ↔ ∃ m, 0 < m ∧ n = s m := by
  simp only [inS, s, decide_eq_true_eq]

lemma inS_s (k : ℕ) : inS (s (k + 1)) = true :=
  (inS_true _).2 ⟨k + 1, Nat.succ_pos k, rfl⟩

lemma inS_t (k : ℕ) : inS (t (k + 1)) = false := by
  rw [← Bool.not_eq_true, inS_true]
  rintro ⟨m, -, hm⟩
  exact t_ne_s (k + 1) m (Nat.succ_pos k) hm

lemma count_S (N j : ℕ) (h : ∀ m, 0 < m → (s m < N ↔ m ≤ j)) :
    ((Finset.Icc 1 (N - 1)).filter (fun k => inS k = true)).card = j := by
  have h1 : (Finset.Icc 1 (N - 1)).filter (fun k => inS k = true) = (Finset.Icc 1 j).image s := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, inS_true]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, m, hm, rfl⟩
      exact ⟨m, ⟨hm, (h m hm).1 (by omega)⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      have h2 := (h m hm1).2 hm2
      have h3 := self_le_s m
      exact ⟨⟨by omega, by omega⟩, m, hm1, rfl⟩
  rw [h1, Finset.card_image_of_injective _ s_strictMono.injective]
  simp

lemma sCount_s (k : ℕ) : sCount (s (k + 1)) = k := by
  unfold sCount
  apply count_S
  intro m _
  rw [s_strictMono.lt_iff_lt]
  omega

lemma tCount_t (k : ℕ) : tCount (t (k + 1)) = k := by
  have h1 : ((Finset.Icc 1 (t (k + 1) - 1)).filter (fun i => inS i = true)).card = s (k + 1) := by
    apply count_S
    intro m _
    constructor
    · intro h
      by_contra h2
      have h3 := s_strictMono.monotone (show s (k + 1) + 1 ≤ m by omega)
      have h4 := t_lt_s_s (k + 1)
      omega
    · intro h
      have h3 := s_strictMono.monotone h
      have h4 := s_s_lt_t (k + 1) (Nat.succ_pos k)
      omega
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (t (k + 1) - 1))
    (fun i => inS i = true)
  simp only [Bool.not_eq_true, Nat.card_Icc] at h2
  unfold tCount
  have h3 : t (k + 1) = s (k + 1) + (k + 1) := rfl
  omega

lemma w_zero : w 0 = [] := by
  rw [w]
  simp

lemma w_s (k : ℕ) : w (s (k + 1)) = 0 :: w k := by
  have h1 := self_le_s (k + 1)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [show (0 : ℕ) + 1 = 1 from rfl, s_one, w_zero, w]
    simp
  · have h2 : s (k + 1) ≠ 2 := by
      intro h
      exact t_ne_s 1 (k + 1) Nat.one_pos (by rw [t_one, h])
    have h3 : s (k + 1) ≠ 0 := by omega
    have h4 : s (k + 1) ≠ 1 := by omega
    rw [w]
    simp [h2, h3, h4, inS_s, sCount_s]

lemma w_t (k : ℕ) : w (t (k + 1)) = 1 :: w k := by
  have h1 := self_le_s (k + 1)
  have h0 : t (k + 1) = s (k + 1) + (k + 1) := rfl
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [show (0 : ℕ) + 1 = 1 from rfl, t_one, w_zero, w]
    simp
  · have h2 : t (k + 1) ≠ 2 := by omega
    have h3 : t (k + 1) ≠ 0 := by omega
    have h4 : t (k + 1) ≠ 1 := by omega
    rw [w]
    simp [h2, h3, h4, inS_t, tCount_t]

/-- The position of a word. -/
noncomputable def P : List Bool → ℕ
  | [] => 0
  | false :: u => s (P u + 1)
  | true :: u => t (P u + 1)

lemma w_P (u : List Bool) : w (P u) = u.map Bool.toNat := by
  induction u with
  | nil => simp [P, w_zero]
  | cons b u ih =>
    cases b
    · simp [P, w_s, ih]
    · simp [P, w_t, ih]

lemma toNat_inj : Function.Injective Bool.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all

lemma P_inj (u v : List Bool) (h : P u = P v) : u = v := by
  have h1 := w_P u
  rw [h, w_P v] at h1
  exact (List.map_injective_iff.2 toNat_inj h1).symm

lemma P_surj (n : ℕ) : ∃ u, P u = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨[], by rw [hn]; rfl⟩
    · obtain ⟨k, hk | hk⟩ := cover n hn
      · have h1 := self_le_s (k + 1)
        obtain ⟨u, hu⟩ := ih k (by omega)
        exact ⟨false :: u, by rw [hk, ← hu]; rfl⟩
      · have h1 : t (k + 1) = s (k + 1) + (k + 1) := rfl
        obtain ⟨u, hu⟩ := ih k (by omega)
        exact ⟨true :: u, by rw [hk, ← hu]; rfl⟩

/-- The word at position `n`, as a list of booleans. -/
noncomputable def W (n : ℕ) : List Bool := Classical.choose (P_surj n)

lemma P_W (n : ℕ) : P (W n) = n := Classical.choose_spec (P_surj n)

lemma W_zero : W 0 = [] := P_inj _ _ (by rw [P_W]; rfl)

lemma W_s (k : ℕ) : W (s (k + 1)) = false :: W k :=
  P_inj _ _ (by rw [P_W]; simp [P, P_W])

lemma W_t (k : ℕ) : W (t (k + 1)) = true :: W k :=
  P_inj _ _ (by rw [P_W]; simp [P, P_W])

lemma w_eq (n : ℕ) : w n = (W n).map Bool.toNat := by
  rw [← w_P, P_W]

lemma P_pos (u : List Bool) (hu : u ≠ []) : 1 ≤ P u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons b u =>
    cases b
    · have := self_le_s (P u + 1)
      simp only [P]
      omega
    · have := self_le_s (P u + 1)
      simp only [P, t]
      omega

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = P (W n).reverse := by
  have hW : W n ≠ [] := by
    intro h
    have h1 := P_W n
    rw [h] at h1
    have h2 : P [] = 0 := rfl
    omega
  have hset : {k : ℕ | 1 ≤ k ∧ w k = (w n).reverse} = {P (W n).reverse} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hk⟩
      rw [w_eq k, w_eq n, ← List.map_reverse] at hk
      have h1 := List.map_injective_iff.2 toNat_inj hk
      rw [← h1, P_W]
    · intro hk
      subst hk
      refine ⟨P_pos _ (by simpa using hW), ?_⟩
      rw [w_P, w_eq n, List.map_reverse]
  unfold a
  rw [hset]
  exact csInf_singleton _

/-! ### Fibonacci evaluation and the shift lemma -/

def ev : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: c, j => d * Nat.fib j + ev c (j + 1)

lemma ev_add (c : List ℕ) (j : ℕ) : ev c (j + 2) = ev c j + ev c (j + 1) := by
  induction c generalizing j with
  | nil => rfl
  | cons d c ih =>
    simp only [ev]
    rw [ih (j + 1), Nat.fib_add_two]
    ring

lemma sum_ev (l : List ℕ) (j : ℕ) :
    ∑ k ∈ Finset.range l.length, l.getD k 0 * Nat.fib (k + j) = ev l j := by
  induction l generalizing j with
  | nil => rfl
  | cons d l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have h1 : ∀ k, k + 1 + j = k + (j + 1) := fun k => by ring
    simp only [List.getD_cons_succ, List.getD_cons_zero, h1, ih, ev, Nat.zero_add]
    ring

lemma A022290_eq (n : ℕ) : A022290 n = ev (Nat.digits 2 n) 2 := sum_ev _ 2

lemma shift_real (c : List ℕ) (hc : ∀ d ∈ c, d ≤ 1) :
    (ev c 3 : ℝ) + 1 < Real.goldenRatio * (ev c 2 + 1) ∧
      Real.goldenRatio * (ev c 2 + 1) < ev c 3 + 2 := by
  induction c with
  | nil =>
    have h1 := g_gt
    have h2 := g_lt
    simp only [ev]
    push_cast
    constructor <;> linarith
  | cons d c ih =>
    obtain ⟨i1, i2⟩ := ih (fun e he => hc e (List.mem_cons_of_mem d he))
    have hd : d ≤ 1 := hc d List.mem_cons_self
    have h1 := g_gt
    have h2 := g_lt
    have e2 : ev (d :: c) 2 = d + ev c 3 := by simp [ev]
    have e3 : ev (d :: c) 3 = 2 * d + ev c 2 + ev c 3 := by
      have f3 : Nat.fib 3 = 2 := rfl
      simp only [ev, f3]
      rw [ev_add c 2]
      ring
    rw [e2, e3]
    push_cast
    have hid : Real.goldenRatio * ((d : ℝ) + ev c 3 + 1) - (2 * d + ev c 2 + ev c 3 + 1) =
        d * (Real.goldenRatio - 2) + 1 -
          (Real.goldenRatio - 1) * (Real.goldenRatio * (ev c 2 + 1) - (ev c 3 + 1)) := by
      linear_combination ((ev c 2 : ℝ) + 1) * g_sq
    have hu1 : 0 < Real.goldenRatio * ((ev c 2 : ℝ) + 1) - (ev c 3 + 1) := by linarith
    have hu2 : 0 < 1 - (Real.goldenRatio * ((ev c 2 : ℝ) + 1) - (ev c 3 + 1)) := by linarith
    have p1 := mul_pos (sub_pos.2 h1) hu1
    have p2 := mul_pos (sub_pos.2 h2) hu1
    have p3 := mul_pos (sub_pos.2 h1) hu2
    have p4 := mul_pos (sub_pos.2 h2) hu2
    interval_cases d
    · push_cast at hid ⊢
      constructor <;> nlinarith
    · push_cast at hid ⊢
      constructor <;> nlinarith

lemma shift (c : List ℕ) (hc : ∀ d ∈ c, d ≤ 1) : s (ev c 2 + 1) = ev c 3 + 1 := by
  obtain ⟨i1, i2⟩ := shift_real c hc
  apply s_eq
  · push_cast
    linarith
  · push_cast
    linarith

/-! ### The binary code of a word -/

/-- Binary digits (least significant first) of the code of a word. -/
def cd : List Bool → List ℕ
  | [] => []
  | false :: u => 1 :: cd u
  | true :: u => 0 :: 1 :: cd u

/-- The code of a word, as a number. -/
def cN : List Bool → ℕ
  | [] => 0
  | false :: u => 2 * cN u + 1
  | true :: u => 4 * cN u + 2

lemma cd_le (u : List Bool) : ∀ d ∈ cd u, d ≤ 1 := by
  induction u with
  | nil => simp [cd]
  | cons b u ih =>
    intro d hd
    cases b
    · simp only [cd, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact le_rfl
      · exact ih d hd
    · simp only [cd, List.mem_cons] at hd
      rcases hd with rfl | rfl | hd
      · exact Nat.zero_le 1
      · exact le_rfl
      · exact ih d hd

lemma ev_cd (u : List Bool) : ev (cd u) 2 = P u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    have h1 := shift (cd u) (cd_le u)
    have f3 : Nat.fib 3 = 2 := rfl
    have f2 : Nat.fib 2 = 1 := rfl
    cases b
    · simp only [cd, ev, P, f2]
      rw [← ih, h1]
      ring
    · simp only [cd, ev, P, t, f2, f3]
      rw [← ih, h1, ev_add (cd u) 2]
      ring

lemma digits_cN (u : List Bool) : Nat.digits 2 (cN u) = cd u := by
  induction u with
  | nil => simp [cN, cd]
  | cons b u ih =>
    cases b
    · simp only [cN, cd]
      rw [Nat.digits_def' (by norm_num) (by omega)]
      have h1 : (2 * cN u + 1) % 2 = 1 := by omega
      have h2 : (2 * cN u + 1) / 2 = cN u := by omega
      rw [h1, h2, ih]
    · simp only [cN, cd]
      rw [Nat.digits_def' (by norm_num) (by omega)]
      have h1 : (4 * cN u + 2) % 2 = 0 := by omega
      have h2 : (4 * cN u + 2) / 2 = 2 * cN u + 1 := by omega
      rw [h1, h2, Nat.digits_def' (by norm_num) (by omega)]
      have h3 : (2 * cN u + 1) % 2 = 1 := by omega
      have h4 : (2 * cN u + 1) / 2 = cN u := by omega
      rw [h3, h4, ih]

lemma cd_append (u v : List Bool) : cd (u ++ v) = cd u ++ cd v := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b
    · simp [cd, ih]
    · simp [cd, ih]

lemma cd_rev (u : List Bool) (hu : u ≠ []) :
    ∃ d, cd u = d ++ [1] ∧ cd u.reverse = d.reverse ++ [1] := by
  induction u with
  | nil => exact absurd rfl hu
  | cons b u ih =>
    by_cases h : u = []
    · subst h
      cases b
      · exact ⟨[], by simp [cd]⟩
      · exact ⟨[0], by simp [cd]⟩
    · obtain ⟨d, h1, h2⟩ := ih h
      cases b
      · exact ⟨1 :: d, by simp [cd, cd_append, h1, h2]⟩
      · exact ⟨0 :: 1 :: d, by simp [cd, cd_append, h1, h2]⟩

/-! ### A003754 -/

/-- The code of the word at position `n`. -/
noncomputable def c (n : ℕ) : ℕ := cN (W n)

lemma c_zero : c 0 = 0 := by
  unfold c
  rw [W_zero]
  rfl

lemma c_s (k : ℕ) : c (s (k + 1)) = 2 * c k + 1 := by
  unfold c
  rw [W_s]
  rfl

lemma c_t (k : ℕ) : c (t (k + 1)) = 4 * c k + 2 := by
  unfold c
  rw [W_t]
  rfl

lemma c_lt (m : ℕ) : ∀ n, n < m → c n < c m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hnm
    have hb1 : ∀ b, b < s (b + 1) := fun b => by
      have := self_le_s (b + 1)
      omega
    have hb2 : ∀ b, s (b + 1) < t (b + 1) := fun b => by
      have : t (b + 1) = s (b + 1) + (b + 1) := rfl
      omega
    obtain ⟨b, hb | hb⟩ := cover m (by omega)
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn, c_zero, hb, c_s]
        omega
      · obtain ⟨a', ha | ha⟩ := cover n hn
        · have h1 : a' < b := by
            by_contra h
            have := s_strictMono.monotone (show b + 1 ≤ a' + 1 by omega)
            omega
          have h2 := ih b (by have := hb1 b; omega) a' h1
          rw [ha, hb, c_s, c_s]
          omega
        · have h1 : s (a' + 1) ≤ b := by
            by_contra h
            have h3 := s_strictMono.monotone (show b + 1 ≤ s (a' + 1) by omega)
            have h4 := s_s_lt_t (a' + 1) (Nat.succ_pos a')
            omega
          have h2 : 2 * c a' + 1 ≤ c b := by
            rcases Nat.eq_or_lt_of_le h1 with h3 | h3
            · rw [← h3, c_s]
            · have := ih b (by have := hb1 b; omega) _ h3
              rw [c_s] at this
              omega
          rw [ha, hb, c_s, c_t]
          omega
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn, c_zero, hb, c_t]
        omega
      · obtain ⟨a', ha | ha⟩ := cover n hn
        · have h1 : a' < s (b + 1) := by
            by_contra h
            have h3 := s_strictMono.monotone (show s (b + 1) + 1 ≤ a' + 1 by omega)
            have h4 := t_lt_s_s (b + 1)
            omega
          have h2 := ih (s (b + 1)) (by have := hb2 b; omega) a' h1
          rw [c_s] at h2
          rw [ha, hb, c_s, c_t]
          omega
        · have h1 : a' < b := by
            by_contra h
            have h3 := s_strictMono.monotone (show b + 1 ≤ a' + 1 by omega)
            have h4 : t (a' + 1) = s (a' + 1) + (a' + 1) := rfl
            have h5 : t (b + 1) = s (b + 1) + (b + 1) := rfl
            omega
          have h2 := ih b (by have := hb1 b; have := hb2 b; omega) a' h1
          rw [ha, hb, c_t, c_t]
          omega

lemma c_strictMono : StrictMono c := fun n m h => c_lt m n h

lemma na_zero : NoAdjZeros 0 := by
  simp [NoAdjZeros]

lemma na_odd (x : ℕ) : NoAdjZeros (2 * x + 1) ↔ NoAdjZeros x := by
  unfold NoAdjZeros
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * x + 1) % 2 = 1 := by omega
  have h2 : (2 * x + 1) / 2 = x := by omega
  rw [h1, h2, List.infix_cons_iff]
  simp

lemma na_even (x : ℕ) : NoAdjZeros (4 * x + 2) ↔ NoAdjZeros x := by
  unfold NoAdjZeros
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (4 * x + 2) % 2 = 0 := by omega
  have h2 : (4 * x + 2) / 2 = 2 * x + 1 := by omega
  rw [h1, h2, Nat.digits_def' (by norm_num) (by omega)]
  have h3 : (2 * x + 1) % 2 = 1 := by omega
  have h4 : (2 * x + 1) / 2 = x := by omega
  rw [h3, h4, List.infix_cons_iff, List.infix_cons_iff]
  simp

lemma na_four (x : ℕ) (hx : 0 < x) : ¬ NoAdjZeros (4 * x) := by
  unfold NoAdjZeros
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (4 * x) % 2 = 0 := by omega
  have h2 : (4 * x) / 2 = 2 * x := by omega
  rw [h1, h2, Nat.digits_def' (by norm_num) (by omega)]
  have h3 : (2 * x) % 2 = 0 := by omega
  have h4 : (2 * x) / 2 = x := by omega
  rw [h3, h4, not_not]
  exact ⟨[], Nat.digits 2 x, rfl⟩

lemma c_noAdj (n : ℕ) : NoAdjZeros (c n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn, c_zero]
      exact na_zero
    · obtain ⟨k, hk | hk⟩ := cover n hn
      · have h1 := self_le_s (k + 1)
        rw [hk, c_s, na_odd]
        exact ih k (by omega)
      · have h1 : t (k + 1) = s (k + 1) + (k + 1) := rfl
        rw [hk, c_t, na_even]
        exact ih k (by omega)

lemma c_surj (m : ℕ) : NoAdjZeros m → ∃ n, c n = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, by rw [h0, c_zero]⟩
    · rcases Nat.mod_two_eq_zero_or_one m with h | h
      · rcases Nat.mod_two_eq_zero_or_one (m / 2) with h' | h'
        · exfalso
          have h1 : m = 4 * (m / 2 / 2) := by omega
          rw [h1] at hm
          exact na_four _ (by omega) hm
        · have h1 : m = 4 * (m / 2 / 2) + 2 := by omega
          rw [h1, na_even] at hm
          obtain ⟨k, hk⟩ := ih (m / 2 / 2) (by omega) hm
          exact ⟨t (k + 1), by rw [c_t, hk]; omega⟩
      · have h1 : m = 2 * (m / 2) + 1 := by omega
        rw [h1, na_odd] at hm
        obtain ⟨k, hk⟩ := ih (m / 2) (by omega) hm
        exact ⟨s (k + 1), by rw [c_s, hk]; omega⟩

lemma nth_eq (n : ℕ) : Nat.nth NoAdjZeros n = c n := by
  have hr : Set.range c = {m | NoAdjZeros m} := by
    ext m
    constructor
    · rintro ⟨n, rfl⟩
      exact c_noAdj n
    · intro hm
      exact c_surj m hm
  have hinf : {m | NoAdjZeros m}.Infinite := by
    rw [← hr]
    exact Set.infinite_range_of_injective c_strictMono.injective
  have h1 := (StrictMono.range_inj (Nat.nth_strictMono hinf) c_strictMono).1
    (by rw [Nat.range_nth_of_infinite hinf, hr])
  rw [h1]

/-! ### The conjecture -/

lemma A344682_eq (n : ℕ) (hn : 1 ≤ n) : A344682 n = P (W n).reverse := by
  have hW : W n ≠ [] := by
    intro h
    have h1 := P_W n
    rw [h] at h1
    have h2 : P [] = 0 := rfl
    omega
  obtain ⟨d, h1, h2⟩ := cd_rev (W n) hW
  have h3 : A003754 (n + 1) = cN (W n) := by
    unfold A003754
    rw [Nat.add_sub_cancel, nth_eq]
    rfl
  have h4 : A059893 (cN (W n)) = cN (W n).reverse := by
    unfold A059893
    rw [digits_cN, h1, List.dropLast_concat, ← h2, ← digits_cN, Nat.ofDigits_digits]
  unfold A344682
  rw [if_neg (by omega), h3, h4, A022290_eq, digits_cN, ev_cd]

end OMA.P_oeis_a344962

theorem OMA.solution : type_of% @OMA.S_oeis_a344962.main := by
  intro n hn
  rw [OMA.P_oeis_a344962.a_eq n hn, OMA.P_oeis_a344962.A344682_eq n hn]
