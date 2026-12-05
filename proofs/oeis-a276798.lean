import OMAStatements.S_oeis_a276798

open OMA.S_oeis_a276798

namespace DSSTrib

-- Dekking, Shallit, and Sloane, Queens in exile, Corollary 21.
-- https://arxiv.org/abs/1907.09120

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
      have hsingle : ([0].flatMap tribStep).length = 2 := by decide
      rw [← ht, List.flatMap_append, List.length_append, hsingle]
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

private def pref (m : ℕ) : List (Fin 3) := List.ofFn fun i : Fin m => trib i.1

private lemma pref_length (m : ℕ) : (pref m).length = m := by simp [pref]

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
      subst i
      rw [List.getElem_append_right (by simp)]
      simp

private def L (m : ℕ) : ℕ := ((pref m).flatMap tribStep).length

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

private def cnt (a : Fin 3) (m : ℕ) : ℕ := (pref m).count a

private lemma cnt_zero (a : Fin 3) : cnt a 0 = 0 := rfl

private lemma cnt_succ (a : Fin 3) (m : ℕ) :
    cnt a (m + 1) = cnt a m + (if trib m = a then 1 else 0) := by
  unfold cnt
  rw [pref_succ, List.count_append, List.count_singleton]
  by_cases h : trib m = a
  · subst a
    simp
  · simp [h]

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
    fin_cases c <;>
      simp [tribStep, List.count_cons, List.count_append, hlen, h0, h1, h2] <;> omega

private lemma L_eq (m : ℕ) : L m = m + cnt 0 m + cnt 1 m := by
  simpa [L, cnt, pref_length] using (flatMap_tribStep_stats (pref m)).1

private lemma cnt0_L (m : ℕ) : cnt 0 (L m) = m := by
  have h := (flatMap_tribStep_stats (pref m)).2.1
  unfold cnt
  rw [← pref_flatMap_eq_pref_L, h, pref_length]

private lemma cnt1_L (m : ℕ) : cnt 1 (L m) = cnt 0 m := by
  have h := (flatMap_tribStep_stats (pref m)).2.2.1
  unfold cnt
  rw [← pref_flatMap_eq_pref_L, h]

private lemma pref_L_succ (m : ℕ) : pref (L (m + 1)) = pref (L m) ++ tribStep (trib m) := by
  rw [← pref_flatMap_eq_pref_L (m + 1), ← pref_flatMap_eq_pref_L m,
    pref_succ, List.flatMap_append]
  simp

private lemma L_succ (m : ℕ) : L (m + 1) = L m + (tribStep (trib m)).length := by
  have h := congrArg List.length (pref_L_succ m)
  simpa [pref_length] using h

private lemma tribStep_len_pos (c : Fin 3) : 1 ≤ (tribStep c).length := by
  fin_cases c <;> decide

private lemma tribStep_len_le (c : Fin 3) : (tribStep c).length ≤ 2 := by
  fin_cases c <;> decide

private lemma trib_block (m j : ℕ) (hj : j < (tribStep (trib m)).length) :
    trib (L m + j) = (tribStep (trib m))[j] := by
  have hlt : L m + j < (pref (L (m + 1))).length := by
    rw [pref_length, L_succ]
    omega
  have ha : L m + j < (pref (L m) ++ tribStep (trib m)).length := by
    simp only [List.length_append, pref_length]
    omega
  have he : (pref (L (m + 1)))[L m + j]'hlt =
      (pref (L m) ++ tribStep (trib m))[L m + j]'ha := by
    congr 1
    exact pref_L_succ m
  rw [List.getElem_append_right (by simp [pref_length])] at he
  simpa [pref, List.length_ofFn] using he

private lemma trib_L (m : ℕ) : trib (L m) = 0 := by
  have ht := trib_block m 0 (tribStep_len_pos (trib m))
  have hh : ∀ (c : Fin 3), (tribStep c)[0]'(tribStep_len_pos c) = 0 := by
    intro c
    fin_cases c <;> decide
  rw [hh] at ht
  simpa using ht

private lemma trib_L_add_one {m : ℕ} (hne : trib m ≠ 2) :
    trib (L m + 1) = if trib m = 0 then 1 else 2 := by
  have hlen : ∀ c : Fin 3, c ≠ 2 → 1 < (tribStep c).length := by
    intro c hc
    fin_cases c <;> simp_all [tribStep]
  have hval : ∀ (c : Fin 3) (hc : c ≠ 2),
      (tribStep c)[1]'(hlen c hc) = if c = 0 then 1 else 2 := by
    intro c hc
    fin_cases c
    · rfl
    · rfl
    · exact absurd rfl hc
  exact (trib_block m 1 (hlen _ hne)).trans (hval _ hne)

private lemma L_zero : L 0 = 0 := rfl

private lemma L_strictMono : StrictMono L := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [L_succ]
  have := tribStep_len_pos (trib m)
  omega

private lemma le_L (m : ℕ) : m ≤ L m := by rw [L_eq]; omega

private lemma exists_L_interval (i : ℕ) : ∃ m : ℕ, L m ≤ i ∧ i < L (m + 1) := by
  induction i with
  | zero =>
    refine ⟨0, by simp [L_zero], ?_⟩
    simpa [L_zero] using L_strictMono Nat.zero_lt_one
  | succ i ih =>
    obtain ⟨m, h1, h2⟩ := ih
    by_cases hlt : i + 1 < L (m + 1)
    · exact ⟨m, by omega, hlt⟩
    · have heq : i + 1 = L (m + 1) := by omega
      exact ⟨m + 1, by omega, by rw [heq]; exact L_strictMono (Nat.lt_succ_self (m + 1))⟩

private lemma trib_location (i : ℕ) :
    (∃ m, i = L m) ∨ (∃ m, i = L m + 1 ∧ trib m ≠ 2) := by
  obtain ⟨m, hlo, hhi⟩ := exists_L_interval i
  rw [L_succ] at hhi
  have hlen := tribStep_len_le (trib m)
  by_cases he : i = L m
  · exact Or.inl ⟨m, he⟩
  · refine Or.inr ⟨m, by omega, ?_⟩
    intro hc
    have hl : (tribStep (trib m)).length = 1 := by rw [hc]; rfl
    omega

private lemma trib_eq_zero_iff (i : ℕ) : trib i = 0 ↔ ∃ m : ℕ, i = L m := by
  constructor
  · intro h
    rcases trib_location i with hloc | ⟨m, rfl, hne⟩
    · exact hloc
    · rw [trib_L_add_one hne] at h
      split_ifs at h <;> exact absurd h (by decide)
  · rintro ⟨m, rfl⟩
    exact trib_L m

private lemma trib_eq_one_iff (i : ℕ) : trib i = 1 ↔ ∃ m : ℕ, i = L (L m) + 1 := by
  constructor
  · intro h
    rcases trib_location i with ⟨m, rfl⟩ | ⟨m, rfl, hne⟩
    · rw [trib_L] at h
      exact absurd h (by decide)
    · rw [trib_L_add_one hne] at h
      by_cases hm : trib m = 0
      · obtain ⟨k, rfl⟩ := (trib_eq_zero_iff m).mp hm
        exact ⟨k, rfl⟩
      · rw [if_neg hm] at h
        exact absurd h (by decide)
  · rintro ⟨m, rfl⟩
    have hh := trib_L_add_one (m := L m) (by rw [trib_L]; decide)
    simpa [trib_L] using hh

private def X0 (n : ℕ) : ℕ := if n = 0 then 0 else n + cnt 0 (n - 1)
private def Y0 (n : ℕ) : ℕ := if n = 0 then 0 else 2 * n + cnt 0 (n - 1) + cnt 1 (n - 1)
private def D0 (n : ℕ) : ℕ := if n = 0 then 0 else n + cnt 1 (n - 1)
private def S0 (n : ℕ) : ℕ := if n = 0 then 0 else 3 * n + 2 * cnt 0 (n - 1) + cnt 1 (n - 1)

private lemma cnt_step (c : Fin 3) {n : ℕ} (hn : 1 ≤ n) :
    cnt c n = cnt c (n - 1) + (if trib (n - 1) = c then 1 else 0) := by
  have h := cnt_succ c (n - 1)
  rwa [show n - 1 + 1 = n by omega] at h

private lemma X0_succ {n : ℕ} (hn : 1 ≤ n) :
    X0 (n + 1) = X0 n + (if trib (n - 1) = 0 then 2 else 1) := by
  simp only [X0, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
  rw [cnt_step 0 hn]
  split_ifs <;> omega

private lemma D0_succ {n : ℕ} (hn : 1 ≤ n) :
    D0 (n + 1) = D0 n + (if trib (n - 1) = 1 then 2 else 1) := by
  simp only [D0, show n ≠ 0 by omega, show n + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
  rw [cnt_step 1 hn]
  split_ifs <;> omega

private lemma Y0_sub_X0 {n : ℕ} (hn : 1 ≤ n) : Y0 n - X0 n = D0 n := by
  simp only [X0, Y0, D0, show n ≠ 0 by omega, if_false]
  omega

private lemma Y0_add_X0 {n : ℕ} (hn : 1 ≤ n) : Y0 n + X0 n = S0 n := by
  simp only [X0, Y0, S0, show n ≠ 0 by omega, if_false]
  omega

private lemma X0_lt_Y0 {n : ℕ} (hn : 1 ≤ n) : X0 n < Y0 n := by
  simp only [X0, Y0, show n ≠ 0 by omega, if_false]
  omega

private lemma Y0_eq_X0_skip {m : ℕ} (hm : 1 ≤ m) : Y0 m = X0 (L (m - 1) + 1) + 1 := by
  simp only [Y0, X0, show m ≠ 0 by omega, show L (m - 1) + 1 ≠ 0 by omega,
    if_false, Nat.add_sub_cancel]
  rw [cnt0_L, L_eq]
  omega

private lemma S0_eq_D0_skip {m : ℕ} (hm : 1 ≤ m) : S0 m = D0 (L (L (m - 1)) + 2) + 1 := by
  simp only [S0, D0, show m ≠ 0 by omega, show L (L (m - 1)) + 2 ≠ 0 by omega, if_false]
  rw [show L (L (m - 1)) + 2 - 1 = L (L (m - 1)) + 1 by omega, cnt_succ, trib_L]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp only [h01, if_false, add_zero, cnt1_L, cnt0_L]
  rw [L_eq (L (m - 1)), cnt0_L, cnt1_L, L_eq (m - 1)]
  omega

private lemma skip_strictMono {A : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hstep : ∀ n, 1 ≤ n → A (n + 1) = A n + (if P (n - 1) then 2 else 1))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : A i < A j := by
  induction j, hij using Nat.le_induction with
  | base =>
    change A i < A (i + 1)
    have hs := hstep i hi
    split_ifs at hs <;> omega
  | succ m hm ih =>
    have hs := hstep m (by omega)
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
    have hs := hstep k hk
    rw [show k - 1 = idx (m - 1) by omega, if_pos (hP (m - 1))] at hs
    exact hs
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
        have hp : P (n - 1) := by
          by_contra hnot
          rw [if_neg hnot] at hs
          omega
        rw [if_pos hp] at hs
        obtain ⟨m, hm⟩ := hP (n - 1) hp
        have hge := hidx_ge m
        have hBm : B (m + 1) = A n + 1 := by
          rw [hB (m + 1) (by omega), Nat.add_sub_cancel]
          rw [show idx m + 1 = n by omega]
        exact Or.inr ⟨m + 1, by omega, by omega, by omega⟩

private lemma X0_Y0_isGreedyPair : IsGreedyPair X0 Y0 := by
  refine ⟨rfl, by decide, by decide, fun n hn => ⟨?_, ?_⟩⟩
  · constructor
    · refine ⟨by simp [X0, show n ≠ 0 by omega] <;> omega, ?_⟩
      rintro (h0 | ⟨k, hk1, hkn, hXk | hYk⟩)
      · change X0 n = 0 at h0
        simp only [X0, show n ≠ 0 by omega, if_false] at h0
        omega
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
        · change Y0 n = 0 at h0
          simp only [Y0, show n ≠ 0 by omega, if_false] at h0
          omega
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
          have hp : ∀ m, trib (L (L m) + 1) = 1 := fun m => (trib_eq_one_iff _).mpr ⟨m, rfl⟩
          exact skip_disjoint (P := fun i => trib i = 1) (idx := fun m => L (L m) + 1)
            (fun m hm => D0_succ hm) (fun m hm => S0_eq_D0_skip hm) hp (by omega) hk1 hSk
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
      rcases hcov with ⟨k, hk1, hkn, he⟩ | ⟨m, hm1, hmn, he⟩
      · exact hnotF ⟨k, hk1, hkn, Or.inl (by rw [Y0_sub_X0 hk1]; exact he)⟩
      · exact hnotF ⟨m, hm1, hmn, Or.inr (by rw [Y0_add_X0 hm1]; exact he)⟩

private lemma greedyPair_unique {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) :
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
        · rintro (rfl | ⟨k, hk1, hkn, he⟩)
          · exact Or.inl rfl
          · obtain ⟨hx, hy⟩ := ih k hkn hk1
            exact Or.inr ⟨k, hk1, hkn, by simpa only [hx, hy] using he⟩
        · rintro (rfl | ⟨k, hk1, hkn, he⟩)
          · exact Or.inl rfl
          · obtain ⟨hx, hy⟩ := ih k hkn hk1
            exact Or.inr ⟨k, hk1, hkn, by simpa only [hx, hy] using he⟩
      have hF : ∀ d, Forbidden X Y n d ↔ Forbidden X0 Y0 n d := by
        intro d
        unfold Forbidden
        constructor
        · rintro ⟨k, hk1, hkn, he⟩
          obtain ⟨hx, hy⟩ := ih k hkn hk1
          exact ⟨k, hk1, hkn, by simpa only [hx, hy] using he⟩
        · rintro ⟨k, hk1, hkn, he⟩
          obtain ⟨hx, hy⟩ := ih k hkn hk1
          exact ⟨k, hk1, hkn, by simpa only [hx, hy] using he⟩
      obtain ⟨hX, hY⟩ := h.2.2.2 n hn2
      obtain ⟨hX0, hY0⟩ := h0.2.2.2 n hn2
      have hXset : {x : ℕ | 0 < x ∧ ¬ Used X Y n x} = {x : ℕ | 0 < x ∧ ¬ Used X0 Y0 n x} := by
        ext x
        simp [hU]
      rw [hXset] at hX
      have hXn : X n = X0 n := hX.unique hX0
      have hYset : {y : ℕ | X n < y ∧ ¬ Used X Y n y ∧ ¬ Forbidden X Y n (y - X n)} =
          {y : ℕ | X0 n < y ∧ ¬ Used X0 Y0 n y ∧ ¬ Forbidden X0 Y0 n (y - X0 n)} := by
        ext y
        simp [hXn, hU, hF]
      rw [hYset] at hY
      exact ⟨hXn, hY.unique hY0⟩

private lemma cnt2_eq_sum (m : ℕ) :
    cnt 2 m = ∑ k ∈ Finset.range m, if trib k = 2 then 1 else 0 := by
  induction m with
  | zero => simp [cnt_zero]
  | succ m ih => rw [cnt_succ, Finset.sum_range_succ, ih]

lemma main_proof :
    ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ n : ℕ, 1 ≤ n → 3 * n - Y n = a (n - 1) := by
  intro X Y h n hn
  have hY : Y n = Y0 n := (greedyPair_unique h n hn).2
  have hsum := cnt_sum (n - 1)
  have hcnt2 := cnt2_eq_sum (n - 1)
  rw [hY]
  simp only [Y0, show n ≠ 0 by omega, if_false, a, ← hcnt2]
  omega

end DSSTrib

theorem OMA.solution : type_of% @OMA.S_oeis_a276798.main := DSSTrib.main_proof
