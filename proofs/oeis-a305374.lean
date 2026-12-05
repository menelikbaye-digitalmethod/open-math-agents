import OMAStatements.S_oeis_a305374

open OMA.S_oeis_a305374

namespace DSSTrib

-- =========================================================================
-- Reusable Dekking-Shallit-Sloane (2020) Greedy-Queens / Tribonacci Core
-- =========================================================================

private lemma tribWord_prefix_step : ∀ k : ℕ, tribWord k <+: tribWord (k + 1)
  | 0 => ⟨[1], rfl⟩
  | k + 1 => by
    obtain ⟨t, ht⟩ := tribWord_prefix_step k
    refine ⟨t.flatMap tribStep, ?_⟩
    change (tribWord k).flatMap tribStep ++ t.flatMap tribStep = (tribWord (k + 1)).flatMap tribStep
    rw [← List.flatMap_append, ht]

private lemma tribWord_prefix {j k : ℕ} (h : j ≤ k) : tribWord j <+: tribWord k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih => exact ih.trans (tribWord_prefix_step m)

private lemma flatMap_tribStep_length_ge (l : List (Fin 3)) :
    l.length ≤ (l.flatMap tribStep).length := by
  induction l with
  | nil => simp
  | cons c t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hc : 1 ≤ (tribStep c).length := by fin_cases c <;> decide
    omega

private lemma tribWord_length_ge : ∀ k : ℕ, k + 1 ≤ (tribWord k).length
  | 0 => by decide
  | k + 1 => by
    have hp : [0] <+: tribWord k := tribWord_prefix (Nat.zero_le k)
    obtain ⟨t, ht⟩ := hp
    have hlen : (tribWord k).length = 1 + t.length := by
      rw [← ht, List.length_append, List.length_singleton]
    have hstep : (tribWord (k + 1)).length = 2 + (t.flatMap tribStep).length := by
      change ((tribWord k).flatMap tribStep).length = _
      rw [← ht, List.flatMap_append, List.length_append]
      rfl
    have hge := flatMap_tribStep_length_ge t
    have ih := tribWord_length_ge k
    omega

private lemma getD_of_prefix {α : Type*} {l1 l2 : List α} (h : l1 <+: l2) {i : ℕ}
    (hi : i < l1.length) (d : α) : l2.getD i d = l1.getD i d := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma tribWord_getD_eq {n k : ℕ} (h : n ≤ k) : (tribWord k).getD n 0 = trib n := by
  unfold trib
  exact getD_of_prefix (tribWord_prefix h) (by have := tribWord_length_ge n; omega) 0

private def pref (m : ℕ) : List (Fin 3) :=
  List.ofFn fun i : Fin m => trib i.1

private lemma pref_length (m : ℕ) : (pref m).length = m := by
  simp [pref]

private lemma pref_eq_take {m k : ℕ} (h : m ≤ k) : pref m = (tribWord k).take m := by
  have hlen : m ≤ (tribWord k).length := by have := tribWord_length_ge k; omega
  apply List.ext_getElem
  · simp [pref, hlen]
  · intro i hi1 hi2
    have him : i < m := by simpa [pref] using hi1
    have hiw : i < (tribWord k).length := by omega
    simp only [pref, List.getElem_ofFn, List.getElem_take]
    have hget : (tribWord k).getD i 0 = (tribWord k)[i]'hiw := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw]
    rw [← hget, tribWord_getD_eq (by omega)]

private lemma pref_succ (m : ℕ) : pref (m + 1) = pref m ++ [trib m] := by
  apply List.ext_getElem
  · simp [pref]
  · intro i hi1 hi2
    simp only [pref, List.length_ofFn] at hi1
    simp only [pref, List.getElem_ofFn]
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp [him])]
      simp
    · have hieq : i = m := by omega
      subst hieq
      rw [List.getElem_append_right (by simp)]
      simp

private def L (m : ℕ) : ℕ :=
  ((pref m).flatMap tribStep).length

private lemma pref_flatMap_eq_pref_L (m : ℕ) : (pref m).flatMap tribStep = pref (L m) := by
  let k := max m (L m)
  have hmk : m ≤ k := le_max_left _ _
  have hLk : L m ≤ k := le_max_right _ _
  have hpref1 : pref m <+: tribWord k := by
    rw [pref_eq_take hmk]
    exact List.take_prefix m (tribWord k)
  obtain ⟨t, ht⟩ := hpref1
  have hpref2 : (pref m).flatMap tribStep <+: tribWord (k + 1) := by
    refine ⟨t.flatMap tribStep, ?_⟩
    change (pref m).flatMap tribStep ++ t.flatMap tribStep = (tribWord k).flatMap tribStep
    rw [← List.flatMap_append, ht]
  have htake : (pref m).flatMap tribStep = (tribWord (k + 1)).take (L m) := by
    obtain ⟨s, hs⟩ := hpref2
    rw [← hs]
    exact (List.take_left' (rfl : ((pref m).flatMap tribStep).length = L m)).symm
  rw [htake, ← pref_eq_take (by omega : L m ≤ k + 1)]

private def cnt (a : Fin 3) (m : ℕ) : ℕ :=
  (pref m).count a

private lemma cnt_zero (a : Fin 3) : cnt a 0 = 0 := rfl

private lemma cnt_succ (a : Fin 3) (m : ℕ) :
    cnt a (m + 1) = cnt a m + (if trib m = a then 1 else 0) := by
  unfold cnt
  rw [pref_succ, List.count_append, List.count_singleton]
  by_cases h : trib m = a <;> simp [h]

private lemma cnt_sum (m : ℕ) : cnt 0 m + cnt 1 m + cnt 2 m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [cnt_succ, cnt_succ, cnt_succ]
    generalize trib m = c
    fin_cases c <;> simp <;> omega

private lemma flatMap_tribStep_stats (u : List (Fin 3)) :
    (u.flatMap tribStep).length = u.length + u.count 0 + u.count 1 ∧
    (u.flatMap tribStep).count 0 = u.length ∧
    (u.flatMap tribStep).count 1 = u.count 0 ∧
    (u.flatMap tribStep).count 2 = u.count 1 := by
  induction u with
  | nil => simp
  | cons c t ih =>
    rcases ih with ⟨hlen, h0, h1, h2⟩
    have hc_len : (tribStep c).length = 1 + (if c == 0 then 1 else 0) + (if c == 1 then 1 else 0) := by
      fin_cases c <;> decide
    have hc_0 : (tribStep c).count 0 = 1 := by fin_cases c <;> decide
    have hc_1 : (tribStep c).count 1 = if c == 0 then 1 else 0 := by fin_cases c <;> decide
    have hc_2 : (tribStep c).count 2 = if c == 1 then 1 else 0 := by fin_cases c <;> decide
    simp only [List.flatMap_cons, List.length_append, List.count_append, List.length_cons,
      List.count_cons, hc_len, hc_0, hc_1, hc_2]
    omega

private lemma L_eq (m : ℕ) : L m = m + cnt 0 m + cnt 1 m := by
  have h := (flatMap_tribStep_stats (pref m)).1
  simpa [L, cnt, pref_length] using h

private lemma cnt0_L (m : ℕ) : cnt 0 (L m) = m := by
  have h := (flatMap_tribStep_stats (pref m)).2.1
  unfold cnt
  rw [← pref_flatMap_eq_pref_L, h, pref_length]

private lemma cnt1_L (m : ℕ) : cnt 1 (L m) = cnt 0 m := by
  have h := (flatMap_tribStep_stats (pref m)).2.2.1
  unfold cnt
  rw [← pref_flatMap_eq_pref_L, h]

private lemma cnt2_L (m : ℕ) : cnt 2 (L m) = cnt 1 m := by
  have h := (flatMap_tribStep_stats (pref m)).2.2.2
  unfold cnt
  rw [← pref_flatMap_eq_pref_L, h]

private lemma pref_L_succ (m : ℕ) : pref (L (m + 1)) = pref (L m) ++ tribStep (trib m) := by
  rw [← pref_flatMap_eq_pref_L, ← pref_flatMap_eq_pref_L, pref_succ, List.flatMap_append]
  simp

private lemma L_succ (m : ℕ) : L (m + 1) = L m + (tribStep (trib m)).length := by
  have h := congrArg List.length (pref_L_succ m)
  simpa [pref_length] using h

private lemma tribStep_len_pos (c : Fin 3) : 1 ≤ (tribStep c).length := by
  fin_cases c <;> decide

private lemma tribStep_len_le (c : Fin 3) : (tribStep c).length ≤ 2 := by
  fin_cases c <;> decide

private lemma tribStep_head (c : Fin 3) : (tribStep c)[0]'(by have := tribStep_len_pos c; omega) = 0 := by
  fin_cases c <;> decide

private lemma trib_L (m : ℕ) : trib (L m) = 0 := by
  have hstep : 0 < (tribStep (trib m)).length := by have := tribStep_len_pos (trib m); omega
  have hlt : L m < (pref (L (m + 1))).length := by
    rw [pref_length, L_succ]; omega
  have h1 : (pref (L (m + 1)))[L m]'hlt = trib (L m) := by simp [pref]
  have h2 : (pref (L (m + 1)))[L m]'hlt = (tribStep (trib m))[0]'hstep := by
    have hidx : (pref (L m) ++ tribStep (trib m))[L m]'(by simpa [pref_length, L_succ] using hlt) =
        (tribStep (trib m))[0]'hstep := by
      rw [List.getElem_append_right (by simp [pref_length])]
      simp [pref_length]
    rw [← hidx]
    congr 1
    exact pref_L_succ m
  rw [← h1, h2, tribStep_head]

private lemma trib_L_add_one {m : ℕ} (hne : trib m ≠ 2) :
    trib (L m + 1) = if trib m = 0 then 1 else 2 := by
  have hstep_aux : ∀ c : Fin 3, c ≠ 2 → 1 < (tribStep c).length := by
    intro c hc; fin_cases c <;> simp_all [tribStep]
  have hval_aux : ∀ (c : Fin 3) (hc : c ≠ 2),
      (tribStep c)[1]'(hstep_aux c hc) = if c = 0 then 1 else 2 := by
    intro c hc
    fin_cases c
    · rfl
    · rfl
    · exact absurd rfl hc
  have hstep : 1 < (tribStep (trib m)).length := hstep_aux (trib m) hne
  have hlt : L m + 1 < (pref (L (m + 1))).length := by
    rw [pref_length, L_succ]; omega
  have h1 : (pref (L (m + 1)))[L m + 1]'hlt = trib (L m + 1) := by simp [pref]
  have h2 : (pref (L (m + 1)))[L m + 1]'hlt = (tribStep (trib m))[1]'hstep := by
    have hidx : (pref (L m) ++ tribStep (trib m))[L m + 1]'(by
        simpa [pref_length, L_succ] using hlt) = (tribStep (trib m))[1]'hstep := by
      rw [List.getElem_append_right (by simp [pref_length])]
      simp [pref_length]
    rw [← hidx]
    congr 1
    exact pref_L_succ m
  rw [← h1, h2, hval_aux (trib m) hne]

private lemma L_zero : L 0 = 0 := rfl

private lemma L_strictMono : StrictMono L := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [L_succ]
  have := tribStep_len_pos (trib m)
  omega

private lemma le_L (m : ℕ) : m ≤ L m := by
  rw [L_eq]; omega

private lemma exists_L_interval (i : ℕ) : ∃ m : ℕ, L m ≤ i ∧ i < L (m + 1) := by
  induction i with
  | zero =>
    refine ⟨0, by simp [L_zero], ?_⟩
    have := L_strictMono (Nat.zero_lt_one)
    simpa [L_zero] using this
  | succ i ih =>
    obtain ⟨m, h1, h2⟩ := ih
    by_cases hlt : i + 1 < L (m + 1)
    · exact ⟨m, by omega, hlt⟩
    · have heq : i + 1 = L (m + 1) := by omega
      exact ⟨m + 1, by omega, by rw [heq]; exact L_strictMono (Nat.lt_succ_self (m + 1))⟩

private lemma trib_eq_zero_iff (i : ℕ) : trib i = 0 ↔ ∃ m : ℕ, i = L m := by
  constructor
  · intro h0
    obtain ⟨m, h1, h2⟩ := exists_L_interval i
    rw [L_succ] at h2
    have hlen : (tribStep (trib m)).length ≤ 2 := tribStep_len_le (trib m)
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact ⟨m, rfl⟩
    · have hieq : i = L m + 1 := by omega
      have hne2 : trib m ≠ 2 := by
        intro h2m
        rw [h2m] at h2
        simp [tribStep] at h2
        omega
      have hval := trib_L_add_one hne2
      rw [← hieq, h0] at hval
      split_ifs at hval <;> exact absurd hval (by decide)
  · rintro ⟨m, rfl⟩
    exact trib_L m

private lemma trib_eq_one_iff (i : ℕ) : trib i = 1 ↔ ∃ m : ℕ, i = L (L m) + 1 := by
  constructor
  · intro h1
    obtain ⟨k, hk1, hk2⟩ := exists_L_interval i
    rw [L_succ] at hk2
    have hlen : (tribStep (trib k)).length ≤ 2 := tribStep_len_le (trib k)
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · rw [trib_L] at h1
      exact absurd h1 (by decide)
    · have hieq : i = L k + 1 := by omega
      have hne2 : trib k ≠ 2 := by
        intro h2k
        rw [h2k] at hk2
        simp [tribStep] at hk2
        omega
      have hval := trib_L_add_one hne2
      rw [← hieq, h1] at hval
      have hk0 : trib k = 0 := by
        by_contra hne0
        rw [if_neg hne0] at hval
        exact absurd hval (by decide)
      obtain ⟨m, rfl⟩ := (trib_eq_zero_iff k).mp hk0
      exact ⟨m, hieq⟩
  · rintro ⟨m, rfl⟩
    have h0 : trib (L m) = 0 := trib_L m
    have hval := trib_L_add_one (m := L m) (by rw [h0]; decide)
    simpa [h0] using hval

-- Explicit closed-form greedy sequences X0, Y0, D0, S0
def X0 (n : ℕ) : ℕ := if n = 0 then 0 else n + cnt 0 (n - 1)
def Y0 (n : ℕ) : ℕ := if n = 0 then 0 else 2 * n + cnt 0 (n - 1) + cnt 1 (n - 1)
def D0 (n : ℕ) : ℕ := if n = 0 then 0 else n + cnt 1 (n - 1)
def S0 (n : ℕ) : ℕ := if n = 0 then 0 else 3 * n + 2 * cnt 0 (n - 1) + cnt 1 (n - 1)

private lemma X0_succ {n : ℕ} (hn : 1 ≤ n) :
    X0 (n + 1) = X0 n + (if trib (n - 1) = 0 then 2 else 1) := by
  have h1 : n ≠ 0 := by omega
  have h2 : n + 1 ≠ 0 := by omega
  simp only [X0, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub, cnt_succ]
  split_ifs <;> omega

private lemma D0_succ {n : ℕ} (hn : 1 ≤ n) :
    D0 (n + 1) = D0 n + (if trib (n - 1) = 1 then 2 else 1) := by
  have h1 : n ≠ 0 := by omega
  have h2 : n + 1 ≠ 0 := by omega
  simp only [D0, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub, cnt_succ]
  split_ifs <;> omega

private lemma Y0_sub_X0 {n : ℕ} (hn : 1 ≤ n) : Y0 n - X0 n = D0 n := by
  have h1 : n ≠ 0 := by omega
  simp only [X0, Y0, D0, h1, ↓reduceIte]
  omega

private lemma Y0_add_X0 {n : ℕ} (hn : 1 ≤ n) : Y0 n + X0 n = S0 n := by
  have h1 : n ≠ 0 := by omega
  simp only [X0, Y0, S0, h1, ↓reduceIte]
  omega

private lemma X0_lt_Y0 {n : ℕ} (hn : 1 ≤ n) : X0 n < Y0 n := by
  have h1 : n ≠ 0 := by omega
  simp only [X0, Y0, h1, ↓reduceIte]
  omega

private lemma Y0_eq_X0_skip {m : ℕ} (hm : 1 ≤ m) : Y0 m = X0 (L (m - 1) + 1) + 1 := by
  have h1 : m ≠ 0 := by omega
  have h2 : L (m - 1) + 1 ≠ 0 := by omega
  simp only [Y0, X0, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  rw [cnt0_L, L_eq]
  omega

private lemma S0_eq_D0_skip {m : ℕ} (hm : 1 ≤ m) : S0 m = D0 (L (L (m - 1)) + 2) + 1 := by
  have h1 : m ≠ 0 := by omega
  have h2 : L (L (m - 1)) + 2 ≠ 0 := by omega
  simp only [S0, D0, h1, h2, ↓reduceIte]
  have hsub : L (L (m - 1)) + 2 - 1 = L (L (m - 1)) + 1 := by omega
  rw [hsub, cnt_succ, trib_L]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, add_zero, cnt1_L, cnt0_L]
  rw [L_eq (L (m - 1)), cnt0_L, cnt1_L, L_eq (m - 1)]
  omega

-- Generic complementary skip-partition lemma
private lemma skip_strictMono {A : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hstep : ∀ n, 1 ≤ n → A (n + 1) = A n + (if P (n - 1) then 2 else 1))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : A i < A j := by
  induction j, hij using Nat.le_induction with
  | base =>
    change A i < A (i + 1)
    have := hstep i hi
    split_ifs at this <;> omega
  | succ m hm ih =>
    have h1 : 1 ≤ m := by omega
    have hs := hstep m h1
    split_ifs at hs <;> omega

private lemma skip_disjoint {A B idx : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hstep : ∀ n, 1 ≤ n → A (n + 1) = A n + (if P (n - 1) then 2 else 1))
    (hB : ∀ m, 1 ≤ m → B m = A (idx (m - 1) + 1) + 1)
    (hP : ∀ m, P (idx m))
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : A n ≠ B m := by
  rw [hB m hm]
  set k := idx (m - 1) + 1 with hk_def
  have hk : 1 ≤ k := by omega
  have hsucc : A (k + 1) = A k + 2 := by
    have := hstep k hk
    have hsub : k - 1 = idx (m - 1) := by omega
    rw [hsub, if_pos (hP (m - 1))] at this
    exact this
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · have := skip_strictMono hstep hn hlt
    omega
  · omega
  · have hle : k + 1 ≤ n := hgt
    rcases eq_or_lt_of_le hle with rfl | hgt2
    · omega
    · have := skip_strictMono hstep (by omega) hgt2
      omega

private lemma skip_cover {A B idx : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hA1 : A 1 = 1)
    (hstep : ∀ n, 1 ≤ n → A (n + 1) = A n + (if P (n - 1) then 2 else 1))
    (hB : ∀ m, 1 ≤ m → B m = A (idx (m - 1) + 1) + 1)
    (hP : ∀ i, P i → ∃ m, i = idx m)
    (hidx_ge : ∀ m, m ≤ idx m)
    {n x : ℕ} (hn : 1 ≤ n) (hx1 : 1 ≤ x) (hxA : x < A n) :
    (∃ k, 1 ≤ k ∧ k < n ∧ x = A k) ∨ (∃ m, 1 ≤ m ∧ m < n ∧ x = B m) := by
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    by_cases hlt : x < A n
    · rcases ih hlt with ⟨k, hk1, hkn, rfl⟩ | ⟨m, hm1, hmn, rfl⟩
      · exact Or.inl ⟨k, hk1, by omega, rfl⟩
      · exact Or.inr ⟨m, hm1, by omega, rfl⟩
    · rcases eq_or_lt_of_le (show A n ≤ x by omega) with rfl | hgt
      · exact Or.inl ⟨n, hn, by omega, rfl⟩
      · have hs := hstep n hn
        have hPn : P (n - 1) := by
          by_contra hnot
          rw [if_neg hnot] at hs
          omega
        rw [if_pos hPn] at hs
        have hxeq : x = A n + 1 := by omega
        obtain ⟨m0, hm0⟩ := hP (n - 1) hPn
        have hge := hidx_ge m0
        have hBm : B (m0 + 1) = A n + 1 := by
          rw [hB (m0 + 1) (by omega), Nat.add_sub_cancel]
          have : idx m0 + 1 = n := by omega
          rw [this]
        exact Or.inr ⟨m0 + 1, by omega, by omega, by omega⟩

private lemma X0_Y0_isGreedyPair : IsGreedyPair X0 Y0 := by
  refine ⟨rfl, by decide, by decide, fun n hn => ⟨?_, ?_⟩⟩
  · constructor
    · refine ⟨by simp [X0, show n ≠ 0 by omega]; omega, ?_⟩
      rintro (h0 | ⟨k, hk1, hkn, hXk | hYk⟩)
      · simp [X0, Y0, show n ≠ 0 by omega] at h0
      · have := skip_strictMono (P := fun i => trib i = 0) (fun m hm => X0_succ hm) hk1 hkn
        omega
      · exact skip_disjoint (P := fun i => trib i = 0) (idx := L)
          (fun m hm => X0_succ hm) (fun m hm => Y0_eq_X0_skip hm) trib_L (by omega) hk1 hYk
    · intro x ⟨hxpos, hnot⟩
      by_contra hlt
      push Not at hlt
      have hcov := skip_cover (P := fun i => trib i = 0) (idx := L)
        (by decide) (fun m hm => X0_succ hm) (fun m hm => Y0_eq_X0_skip hm)
        (fun i hi => (trib_eq_zero_iff i).mp hi) le_L (by omega) hxpos hlt
      rcases hcov with ⟨k, hk1, hkn, rfl⟩ | ⟨m, hm1, hmn, rfl⟩
      · exact hnot (Or.inr ⟨k, hk1, hkn, Or.inl rfl⟩)
      · exact hnot (Or.inr ⟨m, hm1, hmn, Or.inr rfl⟩)
  · constructor
    · refine ⟨X0_lt_Y0 (by omega), ?_, ?_⟩
      · rintro (h0 | ⟨k, hk1, hkn, hXk | hYk⟩)
        · simp [Y0, show n ≠ 0 by omega] at h0
        · exact (skip_disjoint (P := fun i => trib i = 0) (idx := L)
            (fun m hm => X0_succ hm) (fun m hm => Y0_eq_X0_skip hm) trib_L hk1 (by omega)) hXk.symm
        · have h1 := Y0_eq_X0_skip hk1
          have h2 := Y0_eq_X0_skip (by omega : 1 ≤ n)
          have hLlt : L (k - 1) + 1 < L (n - 1) + 1 := by
            have := L_strictMono (show k - 1 < n - 1 by omega)
            omega
          have := skip_strictMono (P := fun i => trib i = 0) (fun m hm => X0_succ hm) (by omega) hLlt
          omega
      · rintro ⟨k, hk1, hkn, hDk | hSk⟩
        · rw [Y0_sub_X0 (by omega), Y0_sub_X0 hk1] at hDk
          have := skip_strictMono (P := fun i => trib i = 1) (fun m hm => D0_succ hm) hk1 hkn
          omega
        · rw [Y0_sub_X0 (by omega), Y0_add_X0 hk1] at hSk
          have hP : ∀ m, trib (L (L m) + 1) = 1 := fun m => (trib_eq_one_iff _).mpr ⟨m, rfl⟩
          exact skip_disjoint (P := fun i => trib i = 1) (idx := fun m => L (L m) + 1)
            (fun m hm => D0_succ hm) (fun m hm => S0_eq_D0_skip hm) hP (by omega) hk1 hSk
    · intro y ⟨hygt, _, hnotF⟩
      by_contra hlt
      push Not at hlt
      have hd1 : 1 ≤ y - X0 n := by omega
      have hdlt : y - X0 n < D0 n := by
        have := Y0_sub_X0 (by omega : 1 ≤ n)
        omega
      have hidx_ge : ∀ m, m ≤ L (L m) + 1 := fun m => by
        have h1 := le_L m
        have h2 := le_L (L m)
        omega
      have hcov := skip_cover (P := fun i => trib i = 1) (idx := fun m => L (L m) + 1)
        (by decide) (fun m hm => D0_succ hm) (fun m hm => S0_eq_D0_skip hm)
        (fun i hi => (trib_eq_one_iff i).mp hi) hidx_ge (by omega) hd1 hdlt
      rcases hcov with ⟨k, hk1, hkn, hEq⟩ | ⟨m, hm1, hmn, hEq⟩
      · exact hnotF ⟨k, hk1, hkn, Or.inl (by rw [Y0_sub_X0 hk1]; exact hEq)⟩
      · exact hnotF ⟨m, hm1, hmn, Or.inr (by rw [Y0_add_X0 hm1]; exact hEq)⟩

lemma greedyPair_unique {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) :
    ∀ n : ℕ, 1 ≤ n → X n = X0 n ∧ Y n = Y0 n := by
  have h0 := X0_Y0_isGreedyPair
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact ⟨by rw [h.2.1]; decide, by rw [h.2.2.1]; decide⟩
    · have hU : ∀ m, Used X Y n m ↔ Used X0 Y0 n m := by
        intro m
        unfold Used
        rw [h.1, h0.1]
        constructor
        · rintro (rfl | ⟨k, hk1, hkn, hEq⟩)
          · exact Or.inl rfl
          · obtain ⟨hXk, hYk⟩ := ih k hkn hk1
            exact Or.inr ⟨k, hk1, hkn, by rwa [← hXk, ← hYk]⟩
        · rintro (rfl | ⟨k, hk1, hkn, hEq⟩)
          · exact Or.inl rfl
          · obtain ⟨hXk, hYk⟩ := ih k hkn hk1
            exact Or.inr ⟨k, hk1, hkn, by rwa [hXk, hYk]⟩
      have hF : ∀ d, Forbidden X Y n d ↔ Forbidden X0 Y0 n d := by
        intro d
        unfold Forbidden
        constructor
        · rintro ⟨k, hk1, hkn, hEq⟩
          obtain ⟨hXk, hYk⟩ := ih k hkn hk1
          exact ⟨k, hk1, hkn, by rwa [← hXk, ← hYk]⟩
        · rintro ⟨k, hk1, hkn, hEq⟩
          obtain ⟨hXk, hYk⟩ := ih k hkn hk1
          exact ⟨k, hk1, hkn, by rwa [hXk, hYk]⟩
      obtain ⟨hX, hY⟩ := h.2.2.2 n hn2
      obtain ⟨hX0, hY0⟩ := h0.2.2.2 n hn2
      have hXset : {x : ℕ | 0 < x ∧ ¬ Used X Y n x} = {x : ℕ | 0 < x ∧ ¬ Used X0 Y0 n x} := by
        ext x; simp [hU]
      have hXn : X n = X0 n := hX.unique (hXset ▸ hX0)
      have hYset : {y : ℕ | X n < y ∧ ¬ Used X Y n y ∧ ¬ Forbidden X Y n (y - X n)} =
          {y : ℕ | X0 n < y ∧ ¬ Used X0 Y0 n y ∧ ¬ Forbidden X0 Y0 n (y - X0 n)} := by
        ext y; simp [hXn, hU, hF]
      have hYn : Y n = Y0 n := hY.unique (hYset ▸ hY0)
      exact ⟨hXn, hYn⟩

-- =========================================================================
-- A305392-specific Dekking conjugation identity
-- =========================================================================


private theorem Y0_diff_zero : Y0 1 - Y0 0 = 2 := by
  simp [Y0, cnt, pref]

private theorem Y0_diff_succ (k : ℕ) :
    Y0 (k + 2) - Y0 (k + 1) = if trib k = 2 then 2 else 3 := by
  have h0 := cnt_succ 0 k
  have h1 := cnt_succ 1 k
  simp only [Y0, Nat.add_sub_cancel]
  generalize trib k = c at h0 h1 ⊢
  fin_cases c <;> simp_all <;> omega

private def tribStep3 (c : Fin 3) : List (Fin 3) :=
  ((tribStep c).flatMap tribStep).flatMap tribStep

private theorem tribWord_flatMap_step3 (k : ℕ) :
    (tribWord k).flatMap tribStep3 = tribWord (k + 3) := by
  simp only [tribWord]
  rw [List.flatMap_assoc, List.flatMap_assoc]
  congr 1
  funext x
  simp [tribStep3, List.flatMap_assoc]

private theorem conj_step3_letter (c : Fin 3) :
    tribStep3 c ++ [0, 1, 0] = [0, 1, 0] ++ sigma c := by
  fin_cases c <;> decide

private theorem conj_step3_list (l : List (Fin 3)) :
    l.flatMap tribStep3 ++ [0, 1, 0] = [0, 1, 0] ++ l.flatMap sigma := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.append_assoc, ih]
    rw [← List.append_assoc, conj_step3_letter, List.append_assoc]

private theorem two_cons_tribWord_eq_thetaWord (k : ℕ) :
    2 :: tribWord (3 * k + 2) = thetaWord (k + 1) ++ [2] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : (2 :: tribWord (3 * (k + 1) + 2)) ++ [0, 1, 0] =
        (thetaWord (k + 2) ++ [2]) ++ [0, 1, 0] := by
      have h3 : 3 * (k + 1) + 2 = (3 * k + 2) + 3 := by omega
      rw [h3, ← tribWord_flatMap_step3, List.cons_append, conj_step3_list]
      have hlhs : 2 :: ([0, 1, 0] ++ (tribWord (3 * k + 2)).flatMap sigma) =
          (2 :: tribWord (3 * k + 2)).flatMap sigma := by
        simp [sigma]
      rw [hlhs, ih, List.flatMap_append]
      simp [thetaWord, sigma]
    exact List.append_inj_left' h1 rfl

private theorem thetaWord_prefix (k : ℕ) : thetaWord k <+: thetaWord (k + 1) := by
  induction k with
  | zero => exact ⟨[0, 1, 0], rfl⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    exact ⟨t.flatMap sigma, by rw [thetaWord, thetaWord, ← List.flatMap_append, ht]⟩

private theorem sigma_len_ge (c : Fin 3) : 4 ≤ (sigma c).length := by
  fin_cases c <;> decide

private theorem flatMap_sigma_len_ge (l : List (Fin 3)) :
    4 * l.length ≤ (l.flatMap sigma).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := sigma_len_ge a
    omega

private theorem thetaWord_length_gt (k : ℕ) : k < (thetaWord k).length := by
  induction k with
  | zero => simp [thetaWord]
  | succ k ih =>
    have h := flatMap_sigma_len_ge (thetaWord k)
    simp only [thetaWord]
    omega

private theorem thetaWord_getD_eq (n : ℕ) :
    (thetaWord n).getD n 2 = match n with | 0 => 2 | k + 1 => trib k := by
  have hlt_n : n < (thetaWord n).length := thetaWord_length_gt n
  have hlt_s : n < (thetaWord (n + 1)).length := by
    have := thetaWord_length_gt (n + 1); omega
  have hp1 : (thetaWord n).getD n 2 = (thetaWord (n + 1)).getD n 2 :=
    (getD_of_prefix (thetaWord_prefix n) hlt_n 2).symm
  have hp2 : (thetaWord (n + 1)).getD n 2 = (thetaWord (n + 1) ++ [2]).getD n 2 :=
    (getD_of_prefix ⟨[2], rfl⟩ hlt_s 2).symm
  rw [hp1, hp2, ← two_cons_tribWord_eq_thetaWord n]
  cases n with
  | zero => rfl
  | succ k =>
    simp only [List.getD_cons_succ]
    have hlt_big : k < (tribWord (3 * (k + 1) + 2)).length := by
      have := tribWord_length_ge (3 * (k + 1) + 2); omega
    rw [List.getD_eq_getElem _ _ hlt_big, ← List.getD_eq_getElem _ (0 : Fin 3) hlt_big]
    exact tribWord_getD_eq (by omega)

private theorem theta332_eq (n : ℕ) :
    theta332 n = match n with | 0 => 2 | k + 1 => if trib k = 2 then 2 else 3 := by
  unfold theta332
  rw [thetaWord_getD_eq]
  cases n with
  | zero => rfl
  | succ k => rfl

private theorem count_trib_zero_eq_cnt (k : ℕ) :
    Nat.count (fun i => trib i = 0) k = cnt 0 k := by
  induction k with
  | zero => simp [cnt, pref]
  | succ k ih =>
    rw [Nat.count_succ, ih, cnt_succ]

private theorem nth_trib_zero_eq_L (m : ℕ) :
    Nat.nth (fun i => trib i = 0) m = L m := by
  have hc : Nat.count (fun i => trib i = 0) (L m) = m := by
    rw [count_trib_zero_eq_cnt, cnt0_L]
  calc Nat.nth (fun i => trib i = 0) m
      = Nat.nth (fun i => trib i = 0) (Nat.count (fun i => trib i = 0) (L m)) := by rw [hc]
    _ = L m := Nat.nth_count (p := fun i => trib i = 0) (trib_L m)

private theorem a003144_succ_eq (m : ℕ) : a003144 (m + 1) = L m + 1 := by
  simp [a003144, nth_trib_zero_eq_L]

private theorem a003144_diff_add_one (n : ℕ) :
    (a003144 (n + 1) - a003144 n) + 1 =
      match n with | 0 => 2 | k + 1 => if trib k = 2 then 2 else 3 := by
  cases n with
  | zero =>
    rw [a003144_succ_eq 0, L_zero]
    rfl
  | succ k =>
    dsimp only
    rw [a003144_succ_eq (k + 1), a003144_succ_eq k, L_eq (k + 1), L_eq k]
    have h0 := cnt_succ 0 k
    have h1 := cnt_succ 1 k
    generalize trib k = c at h0 h1 ⊢
    fin_cases c <;> simp_all <;> omega

end DSSTrib

theorem OMA.solution : type_of% @OMA.S_oeis_a305374.main := by
  intro X Y hXY n
  have huniq := DSSTrib.greedyPair_unique hXY
  have hY : ∀ m, Y m = DSSTrib.Y0 m := by
    intro m
    cases m with
    | zero => exact hXY.1
    | succ k => exact (huniq (k + 1) (Nat.succ_pos k)).2
  rw [hY (n + 1), hY n, DSSTrib.theta332_eq, DSSTrib.a003144_diff_add_one]
  cases n with
  | zero =>
    exact ⟨DSSTrib.Y0_diff_zero, DSSTrib.Y0_diff_zero, DSSTrib.Y0_diff_zero⟩
  | succ k =>
    have hd := DSSTrib.Y0_diff_succ k
    exact ⟨hd, hd, hd⟩
