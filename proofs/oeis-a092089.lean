import OMAStatements.S_oeis_a092089

namespace OMA.P_oeis_a092089

open OMA.S_oeis_a092089

/-! Part 1: Basic properties of `euclidCF` and `cfExpansions` -/

private lemma Q0 (x : ℕ) : euclidCF x 0 = [] := by
  rw [euclidCF]
  simp

private lemma Q1 {x y : ℕ} (hy : y ≠ 0) :
    euclidCF x y = (x / y) :: euclidCF y (x % y) := by
  rw [euclidCF]
  simp [hy]

private lemma Q2 {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    euclidCF (d * x) (d * y) = euclidCF x y := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hy : y = 0
    · subst hy
      simp [Q0]
    · have hdy : d * y ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hd) hy
      rw [Q1 hdy, Q1 hy]
      rw [Nat.mul_div_mul_left x y hd, Nat.mul_mod_mul_left]
      congr 1
      exact ih (x % y) (Nat.mod_lt x (Nat.pos_of_ne_zero hy)) y

private lemma Q3 {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    cfExpansions (d * x) (d * y) = cfExpansions x y := by
  unfold cfExpansions
  rw [Q2 hd]

private lemma Q4 {x y : ℕ} (hy : 0 < y) (hxy : y ≤ x) :
    ∀ q ∈ euclidCF x y, 1 ≤ q := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    rw [Q1 (Nat.ne_of_gt hy)]
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Nat.div_pos hxy hy
    · by_cases hmod : x % y = 0
      · rw [hmod, Q0] at hq
        cases hq
      · have hmod_pos : 0 < x % y := Nat.pos_of_ne_zero hmod
        have hmod_lt : x % y < y := Nat.mod_lt x hy
        exact ih (x % y) hmod_lt hmod_pos (le_of_lt hmod_lt) q hq

private lemma Q5 {x y : ℕ} (hy : 0 < y) (hxy : y < x) :
    ∃ z rest, (euclidCF x y).reverse = z :: rest ∧ 1 < z := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    rw [Q1 (Nat.ne_of_gt hy)]
    by_cases hmod : x % y = 0
    · rw [hmod, Q0]
      refine ⟨x / y, [], by simp, ?_⟩
      have hdm := Nat.div_add_mod x y
      rw [hmod, add_zero] at hdm
      by_contra hle
      have hle1 : x / y ≤ 1 := Nat.le_of_not_lt hle
      have : x ≤ y := by
        calc x = y * (x / y) := hdm.symm
          _ ≤ y * 1 := Nat.mul_le_mul_left y hle1
          _ = y := Nat.mul_one y
      omega
    · have hmod_pos : 0 < x % y := Nat.pos_of_ne_zero hmod
      have hmod_lt : x % y < y := Nat.mod_lt x hy
      obtain ⟨z, rest, hrev, hz⟩ := ih (x % y) hmod_lt hmod_pos hmod_lt
      refine ⟨z, rest ++ [x / y], ?_, hz⟩
      simp [List.reverse_cons, hrev]

/-! Part 2: 2x2 natural-number matrices for continued fractions -/

private structure M2 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

private def M2.one : M2 := ⟨1, 0, 0, 1⟩
private def M2.step (q : ℕ) : M2 := ⟨q, 1, 1, 0⟩
private def M2.mul (M N : M2) : M2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩
private def M2.T (M : M2) : M2 := ⟨M.a, M.c, M.b, M.d⟩

private lemma M2.e5 {M N : M2} :
    M = N ↔ M.a = N.a ∧ M.b = N.b ∧ M.c = N.c ∧ M.d = N.d := by
  cases M; cases N; simp

private lemma M2.e0 (M : M2) : M2.mul M2.one M = M := by
  cases M; simp [M2.mul, M2.one]

private lemma M2.e1 (M : M2) : M2.mul M M2.one = M := by
  cases M; simp [M2.mul, M2.one]

private lemma M2.e2 (L M N : M2) :
    M2.mul (M2.mul L M) N = M2.mul L (M2.mul M N) := by
  cases L; cases M; cases N
  simp only [M2.mul, M2.e5]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma M2.e3 (q : ℕ) : (M2.step q).T = M2.step q := rfl

private lemma M2.e4 (M N : M2) :
    (M2.mul M N).T = M2.mul N.T M.T := by
  cases M; cases N
  simp only [M2.mul, M2.T, M2.e5]
  refine ⟨by ring, by ring, by ring, by ring⟩

private def C : List ℕ → M2
  | [] => M2.one
  | q :: qs => M2.mul (M2.step q) (C qs)

private lemma Q6 (l1 l2 : List ℕ) :
    C (l1 ++ l2) = M2.mul (C l1) (C l2) := by
  induction l1 with
  | nil => simp [C, M2.e0]
  | cons q qs ih =>
    simp only [List.cons_append, C, ih, M2.e2]

private lemma Q7 (l : List ℕ) : C l.reverse = (C l).T := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    rw [List.reverse_cons, Q6, ih]
    simp only [C, M2.e1, M2.e4, M2.e3]

private lemma Q9 (l : List ℕ) :
    ((C l).a : ℤ) * (C l).d - ((C l).b : ℤ) * (C l).c =
      (-1 : ℤ) ^ l.length := by
  induction l with
  | nil => simp [C, M2.one]
  | cons q qs ih =>
    simp only [C, M2.mul, M2.step, List.length_cons, pow_succ]
    push_cast
    linarith

private lemma Q8 {l : List ℕ} (hodd : l.length % 2 = 1) :
    (C l).b * (C l).c = (C l).a * (C l).d + 1 := by
  have hd := Q9 l
  have hpow : (-1 : ℤ) ^ l.length = -1 := by
    have hmod : l.length = 2 * (l.length / 2) + 1 := by omega
    rw [hmod, pow_add, pow_mul]
    norm_num
  rw [hpow] at hd
  zify
  linarith

private lemma Q10 (x y : ℕ) :
    (C (euclidCF x y)).a * Nat.gcd x y = x ∧
    (C (euclidCF x y)).c * Nat.gcd x y = y := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hy : y = 0
    · subst hy
      simp [Q0, C, M2.one]
    · rw [Q1 hy]
      have hlt : x % y < y := Nat.mod_lt x (Nat.pos_of_ne_zero hy)
      obtain ⟨ha, hc⟩ := ih (x % y) hlt y
      have hgcd : Nat.gcd y (x % y) = Nat.gcd x y := by
        rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd] at ha hc
      simp only [C, M2.mul, M2.step, one_mul, zero_mul, add_zero]
      constructor
      · calc ((x / y) * (C (euclidCF y (x % y))).a + (C (euclidCF y (x % y))).c) *
              Nat.gcd x y
            = (x / y) * ((C (euclidCF y (x % y))).a * Nat.gcd x y) +
              (C (euclidCF y (x % y))).c * Nat.gcd x y := by ring
          _ = (x / y) * y + x % y := by rw [ha, hc]
          _ = x := Nat.div_add_mod' x y
      · exact ha

private lemma Q11 {l : List ℕ} (hne : l ≠ []) (hl : ∀ q ∈ l, 1 ≤ q) :
    1 ≤ (C l).b ∧ 1 ≤ (C l).c ∧
    (C l).c + (C l).d < (C l).a + (C l).b ∧
    (C l).b ≤ (C l).a ∧ (C l).d ≤ (C l).c := by
  cases l with
  | nil => exact absurd rfl hne
  | cons q qs =>
    have hq : 1 ≤ q := hl q (by simp)
    have hqs : ∀ x ∈ qs, 1 ≤ x := fun x hx => hl x (by simp [hx])
    cases qs with
    | nil =>
      simp only [C, M2.mul, M2.step, M2.one]
      omega
    | cons q' rest =>
      set N := C (q' :: rest) with hN_def
      have ih := Q11 (by simp) hqs
      rw [← hN_def] at ih
      obtain ⟨hb, hc, hlt, hba, hdc⟩ := ih
      have hm_eq : C (q :: q' :: rest) = M2.mul (M2.step q) N := by
        rw [C, hN_def]
      rw [hm_eq]
      simp only [M2.mul, M2.step, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · nlinarith
      · omega
      · nlinarith
      · nlinarith
      · exact hba

private lemma Q12 {q q' : ℕ} {rest : List ℕ}
    (hl : ∀ x ∈ q :: q' :: rest, 1 ≤ x) :
    ((C (q :: q' :: rest)).a + (C (q :: q' :: rest)).b) /
      ((C (q :: q' :: rest)).c + (C (q :: q' :: rest)).d) = q := by
  have hqs : ∀ x ∈ q' :: rest, 1 ≤ x := fun x hx => hl x (by simp [hx])
  set N := C (q' :: rest) with hN_def
  obtain ⟨_, _, hlt, _, _⟩ := Q11 (by simp) hqs
  rw [← hN_def] at hlt
  have hm_eq : C (q :: q' :: rest) = M2.mul (M2.step q) N := by
    rw [C, hN_def]
  rw [hm_eq]
  have hnum : (M2.mul (M2.step q) N).a + (M2.mul (M2.step q) N).b =
      (N.c + N.d) + (N.a + N.b) * q := by
    simp only [M2.mul, M2.step, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    ring
  have hden : (M2.mul (M2.step q) N).c + (M2.mul (M2.step q) N).d = N.a + N.b := by
    simp only [M2.mul, M2.step, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rw [hnum, hden, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]

private lemma M2.e6 {q : ℕ} {M N : M2}
    (h : M2.mul (M2.step q) M = M2.mul (M2.step q) N) : M = N := by
  cases M; cases N
  simp only [M2.mul, M2.step, M2.e5, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h3; subst h4
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> omega

private lemma Q13 {l1 l2 : List ℕ}
    (h1 : ∀ q ∈ l1, 1 ≤ q) (h2 : ∀ q ∈ l2, 1 ≤ q)
    (heq : C l1 = C l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons q2 qs2 =>
      have hc := (Q11 (by simp) h2).2.1
      rw [← heq] at hc
      simp [C, M2.one] at hc
  | cons q1 qs1 ih =>
    cases l2 with
    | nil =>
      have hc := (Q11 (by simp) h1).2.1
      rw [heq] at hc
      simp [C, M2.one] at hc
    | cons q2 qs2 =>
      cases qs1 with
      | nil =>
        cases qs2 with
        | nil =>
          have ha : (C [q1]).a = (C [q2]).a := congrArg M2.a heq
          simp [C, M2.mul, M2.step, M2.one] at ha
          rw [ha]
        | cons q2' rest2 =>
          have h2' : ∀ x ∈ q2' :: rest2, 1 ≤ x := fun x hx => h2 x (by simp [hx])
          have hb := (Q11 (by simp) h2').1
          have hd : (C [q1]).d = (C (q2 :: q2' :: rest2)).d := congrArg M2.d heq
          change (M2.mul (M2.step q1) M2.one).d =
            (M2.mul (M2.step q2) (C (q2' :: rest2))).d at hd
          simp only [M2.mul, M2.step, M2.one, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hd
          omega
      | cons q1' rest1 =>
        cases qs2 with
        | nil =>
          have h1' : ∀ x ∈ q1' :: rest1, 1 ≤ x := fun x hx => h1 x (by simp [hx])
          have hb := (Q11 (by simp) h1').1
          have hd : (C (q1 :: q1' :: rest1)).d = (C [q2]).d := congrArg M2.d heq
          change (M2.mul (M2.step q1) (C (q1' :: rest1))).d =
            (M2.mul (M2.step q2) M2.one).d at hd
          simp only [M2.mul, M2.step, M2.one, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at hd
          omega
        | cons q2' rest2 =>
          have hqeq : q1 = q2 := by
            rw [← Q12 h1, ← Q12 h2, heq]
          subst hqeq
          simp only [C] at heq
          have htail := M2.e6 heq
          have h1' : ∀ x ∈ q1' :: rest1, 1 ≤ x := fun x hx => h1 x (by simp [hx])
          have h2' : ∀ x ∈ q2' :: rest2, 1 ≤ x := fun x hx => h2 x (by simp [hx])
          rw [ih h1' h2' htail]

/-! Part 3: Serret-Smith characterization of odd-length palindromes -/

private lemma Q14 {m s : ℕ} {u : List ℕ}
    (hs1 : 1 ≤ s) (hsm : s < m)
    (hne : u ≠ []) (hpos : ∀ q ∈ u, 1 ≤ q) (hodd : u.length % 2 = 1)
    (ha : (C u).a = m) (hc : (C u).c = s) :
    u.reverse = u ↔ s * s ≡ 1 [MOD m] := by
  have hdet := Q8 hodd
  rw [ha, hc] at hdet
  constructor
  · intro hrev
    have hT : (C u).T = C u := by
      rw [← Q7, hrev]
    have hbc : (C u).b = s := by
      have : (C u).T.b = (C u).b := congrArg M2.b hT
      simpa [M2.T, hc] using this.symm
    rw [hbc] at hdet
    show s * s % m = 1 % m
    rw [hdet, Nat.mul_add_mod]
  · intro hsq
    have hba : (C u).b ≤ m := by
      have := (Q11 hne hpos).2.2.2.1
      omega
    have hblt : (C u).b < m := by
      rcases lt_or_eq_of_le hba with hlt | heq
      · exact hlt
      · rw [heq] at hdet
        have hdvd : m ∣ 1 := by
          have : m * s - m * (C u).d = 1 := by omega
          rw [← Nat.mul_sub] at this
          exact ⟨s - (C u).d, this.symm⟩
        have hm1 : m ≤ 1 := Nat.le_of_dvd (by omega) hdvd
        omega
    have hbs : (C u).b * s ≡ 1 [MOD m] := by
      show (C u).b * s % m = 1 % m
      rw [hdet, Nat.mul_add_mod]
    have hmod : (C u).b ≡ s [MOD m] := by
      calc (C u).b = (C u).b * 1 := (Nat.mul_one _).symm
        _ ≡ (C u).b * (s * s) [MOD m] := Nat.ModEq.mul_left _ hsq.symm
        _ = ((C u).b * s) * s := (Nat.mul_assoc _ _ _).symm
        _ ≡ 1 * s [MOD m] := Nat.ModEq.mul_right s hbs
        _ = s := Nat.one_mul s
    have hbeq : (C u).b = s := by
      have h1 : (C u).b % m = s % m := hmod
      rw [Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt hsm] at h1
      exact h1
    have hT : (C u).T = C u := by
      rw [M2.e5]
      simp [M2.T, hc, hbeq]
    have hrev_pos : ∀ q ∈ u.reverse, 1 ≤ q := fun q hq => hpos q (List.mem_reverse.mp hq)
    exact Q13 hrev_pos hpos (by rw [Q7, hT])

private def pc (m s : ℕ) : ℕ :=
  ((cfExpansions m s).filter (fun l => l.length % 2 = 1 ∧ l.reverse = l)).length

private lemma Q15 {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) (hcop : Nat.Coprime m s) :
    pc m s = if s * s ≡ 1 [MOD m] then 1 else 0 := by
  by_cases hm1 : m = 1
  · subst hm1
    have hs : s = 1 := by omega
    subst hs
    have hecf : euclidCF 1 1 = [1] := by
      rw [Q1 (by omega)]
      simp [Q0]
    simp [pc, cfExpansions, hecf, Nat.ModEq]
  · have hlt : s < m := by
      rcases lt_or_eq_of_le hsm with h | rfl
      · exact h
      · rw [Nat.coprime_self] at hcop
        exact absurd hcop hm1
    set l := euclidCF m s with hl_def
    obtain ⟨z, rest, hrev, hz⟩ := Q5 (by omega) hlt
    have hl_eq : l = rest.reverse ++ [z] := by
      have := congrArg List.reverse hrev
      simpa [List.reverse_reverse, List.reverse_cons] using this
    set l' := (1 :: (z - 1) :: rest).reverse with hl'_def
    have hl'_eq : l' = rest.reverse ++ [z - 1, 1] := by
      simp [hl'_def, List.reverse_cons, List.append_assoc]
    have hcf : cfExpansions m s = [l, l'] := by
      dsimp only [cfExpansions]
      rw [hrev]
      simp [hz, hl_def, hl'_def]
    have hlen' : l'.length = l.length + 1 := by
      rw [hl_eq, hl'_eq]
      simp
    have hl_pos : ∀ q ∈ l, 1 ≤ q := Q4 (by omega) (le_of_lt hlt)
    have hl'_pos : ∀ q ∈ l', 1 ≤ q := by
      intro q hq
      rw [hl'_eq, List.mem_append] at hq
      rcases hq with hq | hq
      · exact hl_pos q (by rw [hl_eq, List.mem_append]; exact Or.inl hq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> omega
    have hl_ne : l ≠ [] := by rw [hl_eq]; simp
    have hl'_ne : l' ≠ [] := by rw [hl'_eq]; simp
    have hl_col : (C l).a = m ∧ (C l).c = s := by
      have hcol := Q10 m s
      rw [hcop.gcd_eq_one, mul_one, mul_one] at hcol
      exact hcol
    have hl'_col : (C l').a = m ∧ (C l').c = s := by
      have h1 : C l = M2.mul (C rest.reverse) (C [z]) := by
        rw [hl_eq, Q6]
      have h2 : C l' = M2.mul (C rest.reverse) (C [z - 1, 1]) := by
        rw [hl'_eq, Q6]
      have hstep_a : (C [z - 1, 1]).a = (C [z]).a := by
        simp [C, M2.mul, M2.step, M2.one]
        omega
      have hstep_c : (C [z - 1, 1]).c = (C [z]).c := by
        simp [C, M2.mul, M2.step, M2.one]
      have ha' : (C l').a = (C l).a := by
        rw [h1, h2]
        simp only [M2.mul, hstep_a, hstep_c]
      have hc' : (C l').c = (C l).c := by
        rw [h1, h2]
        simp only [M2.mul, hstep_a, hstep_c]
      exact ⟨ha'.trans hl_col.1, hc'.trans hl_col.2⟩
    unfold pc
    rw [hcf]
    by_cases hodd : l.length % 2 = 1
    · have heven : ¬ (l'.length % 2 = 1) := by omega
      have hiff := Q14 hs1 hlt hl_ne hl_pos hodd hl_col.1 hl_col.2
      by_cases hsq : s * s ≡ 1 [MOD m]
      · have hrev_l : l.reverse = l := hiff.mpr hsq
        simp [hodd, heven, hrev_l, hsq]
      · have hrev_l : ¬ (l.reverse = l) := fun h => hsq (hiff.mp h)
        simp [hodd, heven, hrev_l, hsq]
    · have hodd' : l'.length % 2 = 1 := by omega
      have hiff := Q14 hs1 hlt hl'_ne hl'_pos hodd' hl'_col.1 hl'_col.2
      by_cases hsq : s * s ≡ 1 [MOD m]
      · have hrev_l' : l'.reverse = l' := hiff.mpr hsq
        simp [hodd, hodd', hrev_l', hsq]
      · have hrev_l' : ¬ (l'.reverse = l') := fun h => hsq (hiff.mp h)
        simp [hodd, hodd', hrev_l', hsq]

private lemma Q16 {m s : ℕ} (h : s * s ≡ 1 [MOD m]) :
    Nat.Coprime m s := by
  by_cases hm0 : m = 0
  · subst hm0
    have h1 : s * s = 1 := Nat.modEq_zero_iff.mp h
    have hs : s = 1 := by nlinarith
    subst hs
    exact Nat.coprime_one_right 0
  · by_cases hm1 : m = 1
    · subst hm1
      exact Nat.coprime_one_left s
    · have hm2 : 2 ≤ m := by omega
      have hmod : s * s % m = 1 := by
        change s * s % m = 1 % m at h
        rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at h
        exact h
      have hdm := Nat.div_add_mod (s * s) m
      rw [hmod] at hdm
      have hd_m : Nat.gcd m s ∣ m := Nat.gcd_dvd_left m s
      have hd_s : Nat.gcd m s ∣ s := Nat.gcd_dvd_right m s
      have hd_ss : Nat.gcd m s ∣ s * s := dvd_mul_of_dvd_left hd_s s
      have hd_mq : Nat.gcd m s ∣ m * (s * s / m) := dvd_mul_of_dvd_left hd_m _
      rw [← hdm] at hd_ss
      have hd_1 : Nat.gcd m s ∣ 1 := (Nat.dvd_add_right hd_mq).mp hd_ss
      exact Nat.eq_one_of_dvd_one hd_1

/-! Part 4: Reduction of `a n` to divisor sum of `h m` -/

private def h (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun s => s * s ≡ 1 [MOD m])).card

private lemma Q17 {m : ℕ} :
    ∑ s ∈ (Finset.Icc 1 m).filter (Nat.Coprime m), pc m s = h m := by
  have h1 : ∑ s ∈ (Finset.Icc 1 m).filter (Nat.Coprime m), pc m s =
      ∑ s ∈ (Finset.Icc 1 m).filter (Nat.Coprime m), if s * s ≡ 1 [MOD m] then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    exact Q15 hs.1.1 hs.1.2 hs.2
  rw [h1, Finset.sum_boole, Nat.cast_id]
  unfold h
  congr 1
  ext s
  simp only [Finset.mem_filter]
  constructor
  · intro ⟨⟨hs, _⟩, hsq⟩
    exact ⟨hs, hsq⟩
  · intro ⟨hs, hsq⟩
    exact ⟨⟨hs, Q16 hsq⟩, hsq⟩

private lemma Q18 {n : ℕ} (hn : 1 ≤ n) :
    a n = ∑ m ∈ n.divisors, h m := by
  have h1 : a n = ∑ r ∈ Finset.Icc 1 n, pc n r := rfl
  rw [h1]
  have h2 : ∑ m ∈ n.divisors, h m =
      ∑ x ∈ n.divisors.sigma (fun m => (Finset.Icc 1 m).filter (Nat.Coprime m)),
        pc x.1 x.2 := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro m _
    exact Q17.symm
  rw [h2]
  symm
  refine Finset.sum_bij (fun x _ => (n / x.1) * x.2) ?_ ?_ ?_ ?_
  · intro ⟨m, s⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hm_dvd, _⟩, ⟨hs1, hsm⟩, _⟩ := hx
    have hd_pos : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd)
      (Nat.pos_of_dvd_of_pos hm_dvd (by omega))
    have hmul : (n / m) * m = n := Nat.div_mul_cancel hm_dvd
    simp only [Finset.mem_Icc]
    exact ⟨by nlinarith, by calc (n / m) * s ≤ (n / m) * m := Nat.mul_le_mul_left _ hsm
      _ = n := hmul⟩
  · intro ⟨m1, s1⟩ hx1 ⟨m2, s2⟩ hx2 heq
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
    obtain ⟨⟨hm1_dvd, _⟩, _, hcop1⟩ := hx1
    obtain ⟨⟨hm2_dvd, _⟩, _, hcop2⟩ := hx2
    have hmul1 : (n / m1) * m1 = n := Nat.div_mul_cancel hm1_dvd
    have hmul2 : (n / m2) * m2 = n := Nat.div_mul_cancel hm2_dvd
    have hd1 : Nat.gcd n ((n / m1) * s1) = n / m1 := by
      calc Nat.gcd n ((n / m1) * s1)
          = Nat.gcd ((n / m1) * m1) ((n / m1) * s1) := by rw [hmul1]
        _ = (n / m1) * Nat.gcd m1 s1 := Nat.gcd_mul_left _ _ _
        _ = n / m1 := by rw [hcop1.gcd_eq_one, mul_one]
    have hd2 : Nat.gcd n ((n / m2) * s2) = n / m2 := by
      calc Nat.gcd n ((n / m2) * s2)
          = Nat.gcd ((n / m2) * m2) ((n / m2) * s2) := by rw [hmul2]
        _ = (n / m2) * Nat.gcd m2 s2 := Nat.gcd_mul_left _ _ _
        _ = n / m2 := by rw [hcop2.gcd_eq_one, mul_one]
    have hdeq : n / m1 = n / m2 := by rw [← hd1, ← hd2, heq]
    have hd1_pos : 0 < n / m1 := Nat.div_pos (Nat.le_of_dvd (by omega) hm1_dvd)
      (Nat.pos_of_dvd_of_pos hm1_dvd (by omega))
    have hmeq : m1 = m2 := Nat.eq_of_mul_eq_mul_left hd1_pos (by
      calc (n / m1) * m1 = n := hmul1
        _ = (n / m2) * m2 := hmul2.symm
        _ = (n / m1) * m2 := by rw [hdeq])
    have hseq : s1 = s2 := Nat.eq_of_mul_eq_mul_left hd1_pos (by
      calc (n / m1) * s1 = (n / m2) * s2 := heq
        _ = (n / m1) * s2 := by rw [hdeq])
    cases hmeq; cases hseq; rfl
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    set d := Nat.gcd n r
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r (by omega)
    have hd_n : d ∣ n := Nat.gcd_dvd_left n r
    have hd_r : d ∣ r := Nat.gcd_dvd_right n r
    set m := n / d
    set s := r / d
    have hdm : d * m = n := Nat.mul_div_cancel' hd_n
    have hds : d * s = r := Nat.mul_div_cancel' hd_r
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hd_n) hd_pos
    have hnm : n / m = d := by
      rw [← hdm, Nat.mul_div_cancel _ hm_pos]
    refine ⟨⟨m, s⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨d, by linarith⟩, by omega⟩, ⟨?_, ?_⟩, Nat.coprime_div_gcd_div_gcd hd_pos⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd_r) hd_pos
      · exact Nat.div_le_div_right hr.2
    · rw [hnm, hds]
  · intro ⟨m, s⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨hm_dvd, _⟩, _, _⟩ := hx
    have hd_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd (by omega) hm_dvd)
      (Nat.pos_of_dvd_of_pos hm_dvd (by omega))
    have hmul : (n / m) * m = n := Nat.div_mul_cancel hm_dvd
    change pc m s = pc n ((n / m) * s)
    unfold pc
    rw [← Q3 hd_pos m s, hmul]

/-! Part 5: Multiplicativity of `h` and `a` via CRT -/

private lemma Q19 (m : ℕ) [NeZero m] :
    h m = (Finset.univ.filter (fun x : ZMod m => x ^ 2 = 1)).card := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  unfold h
  refine Finset.card_bij (fun s _ => (s : ZMod m)) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : ((s * s : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) :=
      (ZMod.natCast_eq_natCast_iff (s * s) 1 m).mpr hs.2
    simpa [sq] using hcast
  · intro s1 hs1 s2 hs2 heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs1 hs2
    have hmod : s1 ≡ s2 [MOD m] := (ZMod.natCast_eq_natCast_iff s1 s2 m).mp heq
    rcases lt_or_eq_of_le hs1.1.2 with h1 | h1 <;> rcases lt_or_eq_of_le hs2.1.2 with h2 | h2
    · have : s1 % m = s2 % m := hmod
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    · have : s1 % m = s2 % m := hmod
      rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at this
      omega
    · have : s1 % m = s2 % m := hmod
      rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at this
      omega
    · omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_cases hval : x.val = 0
    · refine ⟨m, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hm, le_rfl⟩, ?_⟩
        rw [← ZMod.natCast_eq_natCast_iff]
        have hx0 : x = 0 := by rw [← ZMod.natCast_zmod_val x, hval]; simp
        rw [hx0] at hx
        simpa [sq] using hx
      · have hx0 : x = 0 := by rw [← ZMod.natCast_zmod_val x, hval]; simp
        simp [hx0]
    · refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.pos_of_ne_zero hval, le_of_lt (ZMod.val_lt x)⟩, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa [sq, ZMod.natCast_zmod_val] using hx

private lemma Q20 {m1 m2 : ℕ} (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (hcop : Nat.Coprime m1 m2) :
    h (m1 * m2) = h m1 * h m2 := by
  have : NeZero m1 := ⟨by omega⟩
  have : NeZero m2 := ⟨by omega⟩
  have : NeZero (m1 * m2) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [Q19 (m1 * m2), Q19 m1, Q19 m2, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    have he : (e x) ^ 2 = 1 := by rw [← map_pow, hx, map_one]
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_pow, e.apply_symm_apply, map_one]
    exact Prod.ext hp.1 hp.2

private lemma Q21 {n1 n2 : ℕ} (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2)
    (hcop : Nat.Coprime n1 n2) :
    a (n1 * n2) = a n1 * a n2 := by
  rw [Q18 (by nlinarith), Q18 hn1, Q18 hn2]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro ⟨d1, d2⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp
    simp only [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, Nat.mul_ne_zero (by omega) (by omega)⟩
  · intro ⟨d1, d2⟩ hp1 ⟨e1, e2⟩ hp2 heq
    simp only [Finset.mem_product, Nat.mem_divisors] at hp1 hp2
    have hcop_d2 : Nat.Coprime d2 n1 := (hcop.symm).coprime_dvd_left hp1.2.1
    have hcop_e2 : Nat.Coprime e2 n1 := (hcop.symm).coprime_dvd_left hp2.2.1
    have hcop_d1 : Nat.Coprime d1 n2 := hcop.coprime_dvd_left hp1.1.1
    have hcop_e1 : Nat.Coprime e1 n2 := hcop.coprime_dvd_left hp2.1.1
    have hg1 : d1 = e1 := by
      calc d1 = Nat.gcd d1 n1 := (Nat.gcd_eq_left hp1.1.1).symm
        _ = Nat.gcd (d1 * d2) n1 := (Nat.Coprime.gcd_mul_right_cancel d1 hcop_d2).symm
        _ = Nat.gcd (e1 * e2) n1 := by rw [heq]
        _ = Nat.gcd e1 n1 := Nat.Coprime.gcd_mul_right_cancel e1 hcop_e2
        _ = e1 := Nat.gcd_eq_left hp2.1.1
    have hg2 : d2 = e2 := by
      calc d2 = Nat.gcd d2 n2 := (Nat.gcd_eq_left hp1.2.1).symm
        _ = Nat.gcd (d1 * d2) n2 := (Nat.Coprime.gcd_mul_left_cancel d2 hcop_d1).symm
        _ = Nat.gcd (e1 * e2) n2 := by rw [heq]
        _ = Nat.gcd e2 n2 := Nat.Coprime.gcd_mul_left_cancel e2 hcop_e1
        _ = e2 := Nat.gcd_eq_left hp2.2.1
    exact Prod.ext hg1 hg2
  · intro m hm
    simp only [Nat.mem_divisors] at hm
    refine ⟨(Nat.gcd m n1, Nat.gcd m n2), ?_, ?_⟩
    · simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right m n1, by omega⟩, ⟨Nat.gcd_dvd_right m n2, by omega⟩⟩
    · rw [← hcop.gcd_mul m, Nat.gcd_eq_left hm.1]
  · intro ⟨d1, d2⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp
    have hd1 : 1 ≤ d1 := Nat.pos_of_dvd_of_pos hp.1.1 (by omega)
    have hd2 : 1 ≤ d2 := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
    have hcopd : Nat.Coprime d1 d2 := (hcop.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1
    exact (Q20 hd1 hd2 hcopd).symm

/-! Part 6: Evaluation on prime powers -/

private lemma Q22 : h 1 = 1 := by decide
private lemma Q23 : h 2 = 1 := by decide
private lemma Q24 : h 4 = 2 := by decide

private lemma Q25 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) :
    h (p ^ k) = 2 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpk3 : 3 ≤ p ^ k := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have : NeZero (p ^ k) := ⟨by omega⟩
  rw [Q19 (p ^ k)]
  have hset : Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 = 1) = {1, -1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      set s := x.val with hs_def
      have hs0 : s ≠ 0 := by
        intro h0
        have hx0 : x = 0 := by rw [← ZMod.natCast_zmod_val x, ← hs_def, h0]; simp
        rw [hx0] at hx
        have h01 : ((0 : ℕ) : ZMod (p ^ k)) = ((1 : ℕ) : ZMod (p ^ k)) := by simpa using hx
        have hmod : 0 ≡ 1 [MOD p ^ k] := (ZMod.natCast_eq_natCast_iff 0 1 (p ^ k)).mp h01
        have : 0 % p ^ k = 1 % p ^ k := hmod
        rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < p ^ k)] at this
        omega
      have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hdvd : p ^ k ∣ (s - 1) * (s + 1) := by
        rw [← ZMod.natCast_eq_zero_iff]
        have hcast : (((s - 1) * (s + 1) : ℕ) : ZMod (p ^ k)) = (x - 1) * (x + 1) := by
          push_cast [Nat.cast_sub hs1]
          rw [ZMod.natCast_zmod_val]
        rw [hcast]
        linear_combination hx
      have hnotboth : ¬ (p ∣ s - 1 ∧ p ∣ s + 1) := by
        rintro ⟨h1, h2⟩
        have hsub : p ∣ (s + 1) - (s - 1) := Nat.dvd_sub h2 h1
        have htwo : (s + 1) - (s - 1) = 2 := by omega
        rw [htwo] at hsub
        have : p ≤ 2 := Nat.le_of_dvd (by omega) hsub
        omega
      by_cases h1 : p ∣ s - 1
      · have h2 : ¬ (p ∣ s + 1) := fun h => hnotboth ⟨h1, h⟩
        have hcop : Nat.Coprime (p ^ k) (s + 1) :=
          (hp.coprime_iff_not_dvd.mpr h2).pow_left k
        have hdvd1 : p ^ k ∣ s - 1 := hcop.dvd_of_dvd_mul_right hdvd
        left
        have h0 : ((s - 1 : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd1
        rw [Nat.cast_sub hs1, ZMod.natCast_zmod_val, Nat.cast_one] at h0
        exact sub_eq_zero.mp h0
      · have hcop : Nat.Coprime (p ^ k) (s - 1) :=
          (hp.coprime_iff_not_dvd.mpr h1).pow_left k
        have hdvd2 : p ^ k ∣ s + 1 := hcop.dvd_of_dvd_mul_left hdvd
        right
        have h0 : ((s + 1 : ℕ) : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h0
        exact eq_neg_of_add_eq_zero_left h0
    · rintro (rfl | rfl) <;> ring
  rw [hset, Finset.card_pair]
  intro h1eq
  have h2zero : ((2 : ℕ) : ZMod (p ^ k)) = 0 := by
    have h11 : (1 : ZMod (p ^ k)) + 1 = 0 := by
      calc (1 : ZMod (p ^ k)) + 1 = 1 + -1 := by rw [← h1eq]
        _ = 0 := add_neg_cancel 1
    rw [show ((2 : ℕ) : ZMod (p ^ k)) = 1 + 1 by norm_num]
    exact h11
  have hdvd2 : p ^ k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ k)).mp h2zero
  have : p ^ k ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
  omega

private lemma Q26 {k : ℕ} (hk : 3 ≤ k) : h (2 ^ k) = 4 := by
  set q := 2 ^ (k - 2) with hq_def
  have hq2 : 2 ≤ q := by
    have : 1 ≤ k - 2 := by omega
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by omega) this
  have h4q : 4 * q = 2 ^ k := by
    have hk_eq : k = 2 + (k - 2) := by omega
    conv_rhs => rw [hk_eq, pow_add]
    norm_num [hq_def]
  unfold h
  rw [← h4q]
  have hset : (Finset.Icc 1 (4 * q)).filter (fun s => s * s ≡ 1 [MOD 4 * q]) =
      {1, 2 * q - 1, 2 * q + 1, 4 * q - 1} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨⟨hs1, hs4q⟩, hsq⟩
      have hmod1 : s * s % (4 * q) = 1 := by
        change s * s % (4 * q) = 1 % (4 * q) at hsq
        rw [Nat.mod_eq_of_lt (by omega : 1 < 4 * q)] at hsq
        exact hsq
      have hdvd4q : 4 * q ∣ (s - 1) * (s + 1) := by
        have hdm := Nat.div_add_mod (s * s) (4 * q)
        rw [hmod1] at hdm
        refine ⟨s * s / (4 * q), ?_⟩
        zify [hs1] at hdm ⊢
        linarith
      have hodd : s % 2 = 1 := by
        have hdvd2 : 2 ∣ (s - 1) * (s + 1) := dvd_trans ⟨2 * q, by ring⟩ hdvd4q
        rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp hdvd2 with h1 | h2 <;> omega
      set t := (s - 1) / 2
      have hs_eq : s = 2 * t + 1 := by omega
      have ht_lt : t < 2 * q := by omega
      have hprod : (s - 1) * (s + 1) = 4 * (t * (t + 1)) := by
        have hm1 : s - 1 = 2 * t := by omega
        have hp1 : s + 1 = 2 * t + 2 := by omega
        rw [hm1, hp1]
        ring
      rw [hprod] at hdvd4q
      have hdvdq : q ∣ t * (t + 1) := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 4)).mp hdvd4q
      by_cases ht_even : 2 ∣ t
      · have hnot2 : ¬ (2 ∣ t + 1) := by omega
        have hcop : Nat.Coprime q (t + 1) := by
          rw [hq_def]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left (k - 2)
        have hqt : q ∣ t := hcop.dvd_of_dvd_mul_right hdvdq
        obtain ⟨c, hc⟩ := hqt
        have hc_lt : c < 2 := by nlinarith
        interval_cases c
        · left; omega
        · right; right; left; omega
      · have hcop : Nat.Coprime q t := by
          rw [hq_def]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr ht_even).pow_left (k - 2)
        have hqt1 : q ∣ t + 1 := hcop.dvd_of_dvd_mul_left hdvdq
        obtain ⟨c, hc⟩ := hqt1
        have hc_pos : 1 ≤ c := by nlinarith
        have hc_le : c ≤ 2 := by nlinarith
        interval_cases c
        · right; left; omega
        · right; right; right; omega
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨⟨le_rfl, by omega⟩, Nat.ModEq.refl 1⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        show (2 * q - 1) * (2 * q - 1) % (4 * q) = 1 % (4 * q)
        have hcalc : (2 * q - 1) * (2 * q - 1) = 4 * q * (q - 1) + 1 := by
          zify [show 1 ≤ 2 * q by omega, show 1 ≤ q by omega]
          ring
        rw [hcalc, Nat.mul_add_mod]
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        show (2 * q + 1) * (2 * q + 1) % (4 * q) = 1 % (4 * q)
        have hcalc : (2 * q + 1) * (2 * q + 1) = 4 * q * (q + 1) + 1 := by ring
        rw [hcalc, Nat.mul_add_mod]
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        show (4 * q - 1) * (4 * q - 1) % (4 * q) = 1 % (4 * q)
        have hcalc : (4 * q - 1) * (4 * q - 1) = 4 * q * (4 * q - 2) + 1 := by
          zify [show 1 ≤ 4 * q by omega, show 2 ≤ 4 * q by omega]
          ring
        rw [hcalc, Nat.mul_add_mod]
  rw [hset]
  rw [Finset.card_insert_of_notMem (by simp; omega)]
  rw [Finset.card_insert_of_notMem (by simp; omega)]
  rw [Finset.card_insert_of_notMem (by simp; omega)]
  simp

private lemma Q27 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    a (p ^ k) = ∑ j ∈ Finset.range (k + 1), h (p ^ j) := by
  rw [Q18 (Nat.one_le_pow k p hp.pos)]
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma Q28 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    a (p ^ k) = 2 * k + 1 := by
  rw [Q27 hp k]
  induction k with
  | zero => simp [Q22]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Q25 hp hp2 (Nat.succ_pos k)]
    omega

private lemma Q29 (k : ℕ) : a (2 ^ k) = f k := by
  rw [Q27 Nat.prime_two k]
  match k with
  | 0 => simp [f, Q22]
  | 1 => simp [Finset.sum_range_succ, f, Q22, Q23]
  | 2 => simp [Finset.sum_range_succ, f, Q22, Q23, Q24]
  | k + 3 =>
    induction k with
    | zero =>
      have h8 : h 8 = 4 := Q26 (le_rfl : 3 ≤ 3)
      simp [Finset.sum_range_succ, f, Q22, Q23, Q24, h8]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Q26 (by omega)]
      simp only [f]
      omega

/-! Part 7: Assembly via prime factorization -/

private lemma Q30 (S : Finset ℕ) (e : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime) :
    a (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, a (p ^ e p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [Q18 le_rfl]
    simp [Q22]
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ S, q ^ e q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq_prime : q.Prime := hS' q hq
      have hpq : p ≠ q := fun h => hpS (h ▸ hq)
      exact ((Nat.coprime_primes hp hq_prime).mpr hpq).pow (e p) (e q)
    have hpos1 : 1 ≤ p ^ e p := Nat.one_le_pow (e p) p hp.pos
    have hpos2 : 1 ≤ ∏ q ∈ S, q ^ e q :=
      Finset.one_le_prod' fun q hq => Nat.one_le_pow (e q) q (hS' q hq).pos
    rw [Q21 hpos1 hpos2 hcop, ih hS']

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n →
      a n = f (n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (2 * n.factorization p + 1) := by
  intro n hn
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    rwa [Finsupp.prod, Nat.support_factorization] at h
  conv_lhs => rw [← hprod]
  rw [Q30 n.primeFactors (fun p => n.factorization p)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2, Q29]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    simp only [Finset.mem_erase] at hp
    exact Q28 (Nat.prime_of_mem_primeFactors hp.2) hp.1 (n.factorization p)
  · have hf2 : n.factorization 2 = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact h2
    rw [hf2, Finset.erase_eq_of_notMem h2]
    simp only [f, one_mul]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
    exact Q28 (Nat.prime_of_mem_primeFactors hp) hp2 (n.factorization p)

end OMA.P_oeis_a092089

theorem OMA.solution : type_of% @OMA.S_oeis_a092089.main :=
  OMA.P_oeis_a092089.main_proof
