import OMAStatements.S_oeis_a327883
import Mathlib.Tactic

-- Problem: A327883: a(0)=a(1)=0; thereafter a(n+1) is the index of the earliest as yet unused occurrence of a(n) if a(n) has occurred before; otherwis
-- Upstream: formal-conjectures statements/oeis-a327883.lean:0 (declaration OMA.S_oeis_a327883.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a327883

/-- Closed recursion for A132666 (with `B 0 = 0`). -/
def B : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | (n + 3) => if n % 2 = 0 then 2 * B ((n + 2) / 2) + 2 else 2 * B ((n + 1) / 2) + 1
decreasing_by all_goals omega

lemma B_odd (x : ℕ) (h : 1 ≤ x) : B (2 * x + 1) = 2 * B x + 2 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [show 2 * (y + 1) + 1 = 2 * y + 3 by ring, B, if_pos (by omega)]
  rw [show (2 * y + 2) / 2 = y + 1 by omega]

lemma B_even (x : ℕ) (h : 1 ≤ x) : B (2 * x + 2) = 2 * B x + 1 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [show 2 * (y + 1) + 2 = (2 * y + 1) + 3 by ring, B, if_neg (by omega)]
  rw [show (2 * y + 1 + 1) / 2 = y + 1 by omega]

lemma B0 : B 0 = 0 := by rw [B]
lemma B1 : B 1 = 1 := by rw [B]
lemma B2 : B 2 = 2 := by rw [B]

lemma cases_nat (n : ℕ) (h : 3 ≤ n) : (∃ x, 1 ≤ x ∧ n = 2 * x + 1) ∨ ∃ x, 1 ≤ x ∧ n = 2 * x + 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h' | h'
  · exact Or.inr ⟨n / 2 - 1, by omega, by omega⟩
  · exact Or.inl ⟨n / 2, by omega, by omega⟩

lemma B_bounds (n : ℕ) : 1 ≤ n → 1 ≤ B n ∧ B n < 2 * n ∧ B (B n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · interval_cases n
      · rw [B1, B1]; omega
      · rw [B2, B2]; omega
    · rcases cases_nat n h3 with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨i1, i2, i3⟩ := ih x (by omega) hx
        rw [B_odd x hx, B_even (B x) i1, i3]; omega
      · obtain ⟨i1, i2, i3⟩ := ih x (by omega) hx
        rw [B_even x hx, B_odd (B x) i1, i3]; omega

lemma B_pos {n : ℕ} (h : 1 ≤ n) : 1 ≤ B n := (B_bounds n h).1
lemma B_lt {n : ℕ} (h : 1 ≤ n) : B n < 2 * n := (B_bounds n h).2.1
lemma B_inv {n : ℕ} (h : 1 ≤ n) : B (B n) = n := (B_bounds n h).2.2

/-- The explicit solution. -/
def A (n : ℕ) : ℕ :=
  if n ≤ 2 then 0
  else if n % 2 = 1 then B (n / 2)
  else if n % 4 = 0 then n / 4 - 1
  else A (n / 4 - 1)
termination_by n
decreasing_by omega

lemma A_le2 (n : ℕ) (h : n ≤ 2) : A n = 0 := by rw [A, if_pos h]
lemma A_odd (k : ℕ) : A (2 * k + 1) = B k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [A_le2 _ (by omega), B0]
  · rw [A, if_neg (by omega), if_pos (by omega), show (2 * k + 1) / 2 = k by omega]
lemma A_four (k : ℕ) (h : 1 ≤ k) : A (4 * k) = k - 1 := by
  rw [A, if_neg (by omega), if_neg (by omega), if_pos (by omega), show 4 * k / 4 = k by omega]
lemma A_six (k : ℕ) (h : 1 ≤ k) : A (4 * k + 2) = A (k - 1) := by
  rw [A, if_neg (by omega), if_neg (by omega), if_neg (by omega), show (4 * k + 2) / 4 = k by omega]

lemma A_le (n : ℕ) : A n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [A]
    split_ifs with h1 h2 h3
    · omega
    · have := B_lt (show 1 ≤ n / 2 by omega); omega
    · omega
    · have := ih (n / 4 - 1) (by omega); omega

lemma A_even_le (n : ℕ) (h : n % 2 = 0) : A n ≤ n / 4 := by
  rw [A]
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · have := A_le (n / 4 - 1); omega

/-- An odd position is the first occurrence of its value. -/
lemma odd_first (k i : ℕ) (hk : 1 ≤ k) (hi : i < 2 * k + 1) : A i ≠ B k := by
  intro h
  have h1 := B_pos hk
  have h2 := B_lt h1
  rw [B_inv hk] at h2
  rcases Nat.mod_two_eq_zero_or_one i with h' | h'
  · have := A_even_le i h'; omega
  · rw [show i = 2 * (i / 2) + 1 by omega, A_odd] at h
    rcases Nat.eq_zero_or_pos (i / 2) with h0 | h0
    · rw [h0, B0] at h; omega
    · have := congrArg B h
      rw [B_inv h0, B_inv hk] at this; omega

lemma E (k : ℕ) : 1 ≤ k → A (2 * k + 2) = A (B k - 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.lt_or_ge k 3 with h3 | h3
    · interval_cases k
      · rw [B1, show 2 * 1 + 2 = 4 * 1 by norm_num, A_four 1 le_rfl, A_le2 _ (by omega)]
      · rw [B2, show 2 * 2 + 2 = 4 * 1 + 2 by norm_num, A_six 1 le_rfl, A_le2 _ (by omega),
          A_le2 _ (by omega)]
    · rcases cases_nat k h3 with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [B_odd x hx, show 2 * (2 * x + 1) + 2 = 4 * (x + 1) by ring, A_four _ (by omega),
          show 2 * B x + 2 - 1 = 2 * B x + 1 by omega, A_odd, B_inv hx]; omega
      · rw [B_even x hx, show 2 * (2 * x + 2) + 2 = 4 * (x + 1) + 2 by ring, A_six _ (by omega),
          Nat.add_sub_cancel, Nat.add_sub_cancel]
        have hc := B_pos hx
        have hcx := B_inv hx
        have hxl := B_lt hx
        rcases (by omega : B x = 1 ∨ B x = 2 ∨ 3 ≤ B x) with h | h | h
        · rw [h, B1] at hcx; subst hcx; rw [h, A_le2 _ (by omega), A_le2 _ (by omega)]
        · rw [h, B2] at hcx; subst hcx
          rw [h, A_le2 _ (by omega), show 2 * 2 = 4 * 1 by norm_num, A_four 1 le_rfl]
        · rcases cases_nat _ h with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
          · rw [e, B_odd i hi] at hcx
            rw [e, show 2 * (2 * i + 1) = 4 * i + 2 by ring, A_six i hi, ← hcx,
              ih (B i) (by omega) (B_pos hi), B_inv hi]
          · rw [e, B_even i hi] at hcx
            rw [e, show 2 * (2 * i + 2) = 4 * (i + 1) by ring, A_four _ (by omega), ← hcx, A_odd,
              B_inv hi]; omega

lemma cls1 (n : ℕ) (he : n % 2 = 0) : n ≤ 2 ∨ (∃ i, 1 ≤ i ∧ n = 4 * i) ∨ ∃ i, 1 ≤ i ∧ n = 4 * i + 2 := by
  by_cases h : n ≤ 2
  · exact Or.inl h
  · rcases (by omega : n % 4 = 0 ∨ n % 4 = 2) with h' | h'
    · exact Or.inr (Or.inl ⟨n / 4, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨n / 4, by omega, by omega⟩)

lemma cls2 (n : ℕ) (he : n % 2 = 0) : n ≤ 2 ∨ n = 4 ∨ (∃ y, 1 ≤ y ∧ n = 4 * (y + 1)) ∨
    ∃ i, 1 ≤ i ∧ n = 4 * i + 2 := by
  rcases cls1 n he with h | ⟨i, hi, rfl⟩ | h
  · exact Or.inl h
  · rcases Nat.lt_or_ge i 2 with h | h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl ⟨i - 1, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr h))

/-- At an even position the previous occurrence is `B (n / 2)`. -/
lemma even_prev (n : ℕ) : 2 ≤ n → n % 2 = 0 → B (n / 2) < n ∧ A (B (n / 2)) = A n ∧
    ∀ j, j < n → A j = A n → j ≤ B (n / 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn he
    have hlt : B (n / 2) < n := by have := B_lt (show 1 ≤ n / 2 by omega); omega
    refine ⟨hlt, ?_⟩
    rcases (cls2 n he).imp_left (fun h => (by omega : n = 2)) with rfl | rfl | ⟨x, hx, rfl⟩ | ⟨k, hk, rfl⟩
    · rw [show 2 / 2 = 1 by norm_num, B1]
      exact ⟨by rw [A_le2 _ (by omega), A_le2 _ (by omega)], fun j hj _ => by omega⟩
    · rw [show 4 / 2 = 2 by norm_num, B2]
      have h4 : A 4 = 0 := by rw [show 4 = 4 * 1 by norm_num, A_four 1 le_rfl]
      refine ⟨by rw [h4, A_le2 _ (by omega)], fun j hj h => ?_⟩
      rw [h4] at h
      by_contra hc
      have : j = 2 * 1 + 1 := by omega
      rw [this, A_odd, B1] at h; omega
    · rw [show 4 * (x + 1) / 2 = 2 * x + 2 by omega, B_even x hx, A_four _ (by omega),
        Nat.add_sub_cancel]
      refine ⟨by rw [A_odd, B_inv hx], fun j hj h => ?_⟩
      rcases Nat.mod_two_eq_zero_or_one j with h' | h'
      · have := A_even_le j h'
        rcases cls1 j h' with h0 | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · rw [A_le2 _ h0] at h; omega
        · rw [A_four i hi] at h; omega
        · rw [A_six i hi] at h
          have := A_le (i - 1); omega
      · rw [show j = 2 * (j / 2) + 1 by omega, A_odd] at h
        rw [← h, B_inv]
        · omega
        · rcases Nat.eq_zero_or_pos (j / 2) with h0 | h0
          · rw [h0, B0] at h; omega
          · exact h0
    · have hBk := B_pos hk
      rw [show (4 * k + 2) / 2 = 2 * k + 1 by omega] at hlt ⊢
      rw [B_odd k hk] at hlt ⊢
      rw [A_six k hk]
      have hp : A (2 * B k + 2) = A (k - 1) := by rw [E _ hBk, B_inv hk]
      refine ⟨hp, fun j hj h => ?_⟩
      rcases Nat.mod_two_eq_zero_or_one j with h' | h'
      · rcases cls2 j h' with h0 | h0 | ⟨y, hy, rfl⟩ | ⟨i, hi, rfl⟩
        · omega
        · omega
        · by_contra hc
          have hA : A (4 * (y + 1)) = y := by rw [A_four _ (by omega)]; omega
          have h3 := (ih (4 * (y + 1)) hj (by omega) (by omega)).2.2 (2 * B k + 2) (by omega)
            (by rw [hp, ← h])
          rw [show 4 * (y + 1) / 2 = 2 * y + 2 by omega, B_even y hy] at h3
          exact odd_first (B y) (2 * B k + 2) (B_pos hy) (by omega) (by rw [hp, ← h, hA, B_inv hy])
        · rw [A_six i hi] at h
          rcases Nat.mod_two_eq_zero_or_one (k - 1) with hk' | hk'
          · have h3 := (ih (k - 1) (by omega) (by omega) hk').2.2 (i - 1) (by omega) h
            have : k = 2 * ((k - 1) / 2) + 1 := by omega
            have h4 := B_odd ((k - 1) / 2) (by omega)
            rw [← this] at h4
            omega
          · rcases Nat.eq_zero_or_pos ((k - 1) / 2) with h0 | h0
            · have : k = 2 := by omega
              subst this; rw [B2]; omega
            · exfalso
              rw [show k - 1 = 2 * ((k - 1) / 2) + 1 by omega, A_odd] at h
              exact odd_first _ (i - 1) h0 (by omega) h
      · by_contra hc
        rcases Nat.eq_zero_or_pos (j / 2) with h0 | h0
        · omega
        · rw [show j = 2 * (j / 2) + 1 by omega, A_odd] at h
          exact odd_first (j / 2) (2 * B k + 2) h0 (by omega) (by rw [hp, ← h])

def As (k : ℕ) : List ℕ := (List.range (k + 2)).map A

lemma As_getD (k i : ℕ) (h : i < k + 2) : (As k).getD i 0 = A i := by
  unfold As
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

lemma As_len (k : ℕ) : (As k).length = k + 2 := by simp [As]

lemma As_succ (k : ℕ) : As (k + 1) = As k ++ [A (k + 2)] := by
  unfold As
  rw [show k + 1 + 2 = (k + 2) + 1 by ring, List.range_succ, List.map_append]
  rfl

lemma state_eq (k : ℕ) : (state k).1 = As k ∧
    ∀ i, i ∈ (state k).2 ↔ ∃ j, i < j ∧ j ≤ k ∧ A j = A i := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · unfold As
      simp only [state]
      rw [show (List.range (0 + 2)) = [0, 1] by rfl]
      simp [A_le2]
    · intro i
      simp only [state, List.not_mem_nil, false_iff]
      rintro ⟨j, h1, h2, _⟩; omega
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs : state (k + 1) = step (state k) := rfl
    have hv : (As k).getD ((As k).length - 1) 0 = A (k + 1) := by
      rw [As_len, show k + 2 - 1 = k + 1 by omega, As_getD _ _ (by omega)]
    -- the unused earlier occurrences
    have hmem : ∀ i, i ∈ (List.range ((As k).length - 1)).filter
        (fun i => (As k).getD i 0 = A (k + 1) ∧ i ∉ (state k).2) ↔
        i < k + 1 ∧ A i = A (k + 1) ∧ ∀ j, i < j → j ≤ k → A j ≠ A i := by
      intro i
      rw [List.mem_filter, List.mem_range, As_len]
      constructor
      · rintro ⟨hi, hd⟩
        have hd := of_decide_eq_true hd
        rw [As_getD _ _ (by omega)] at hd
        exact ⟨by omega, hd.1, fun j hj hjk e => hd.2 ((h2 i).mpr ⟨j, hj, hjk, e⟩)⟩
      · rintro ⟨hi, hA, hno⟩
        refine ⟨by omega, decide_eq_true ⟨by rw [As_getD _ _ (by omega)]; exact hA, ?_⟩⟩
        intro hin
        obtain ⟨j, hj, hjk, e⟩ := (h2 i).mp hin
        exact hno j hj hjk e
    by_cases hex : ∃ p, p < k + 1 ∧ A p = A (k + 1) ∧ (∀ j, j < k + 1 → A j = A (k + 1) → j ≤ p) ∧
        A (k + 2) = p
    · obtain ⟨p, hp1, hp2, hp3, hp4⟩ := hex
      have hpm := (hmem p).mpr ⟨hp1, hp2, fun j hj hjk e => by
        have := hp3 j (by omega) (by rw [e, hp2]); omega⟩
      have hall : ∀ i ∈ (List.range ((As k).length - 1)).filter
          (fun i => (As k).getD i 0 = A (k + 1) ∧ i ∉ (state k).2), i = p := by
        intro i hi
        obtain ⟨g1, g2, g3⟩ := (hmem i).mp hi
        have := hp3 i g1 g2
        by_contra hne
        exact g3 p (by omega) (by omega) (by rw [hp2, g2])
      have hst : step (state k) = (As k ++ [p], p :: (state k).2) := by
        unfold step
        simp only [h1, hv]
        cases hl : (List.range ((As k).length - 1)).filter
          (fun i => decide ((As k).getD i 0 = A (k + 1) ∧ i ∉ (state k).2)) with
        | nil => rw [hl] at hpm; simp at hpm
        | cons x xs =>
          have : x = p := hall x (by rw [hl]; simp)
          simp [this]
      rw [hs, hst]
      refine ⟨by rw [As_succ, hp4], ?_⟩
      intro i
      simp only [List.mem_cons, h2]
      constructor
      · rintro (rfl | ⟨j, hj, hjk, e⟩)
        · exact ⟨k + 1, hp1, le_rfl, hp2.symm⟩
        · exact ⟨j, hj, by omega, e⟩
      · rintro ⟨j, hj, hjk, e⟩
        by_cases hjk' : j ≤ k
        · exact Or.inr ⟨j, hj, hjk', e⟩
        · have hj' : j = k + 1 := by omega
          subst hj'
          have hip := hp3 i hj e.symm
          rcases Nat.lt_or_ge i p with h | h
          · exact Or.inr ⟨p, h, by omega, by rw [hp2, e]⟩
          · exact Or.inl (by omega)
    · -- no earlier occurrence
      have hodd : ∃ m, 1 ≤ m ∧ k + 1 = 2 * m + 1 := by
        rcases Nat.mod_two_eq_zero_or_one (k + 1) with h | h
        · exfalso
          obtain ⟨e1, e2, e3⟩ := even_prev (k + 1) (by omega) h
          exact hex ⟨_, e1, e2, e3, by
            rw [show k + 2 = 2 * ((k + 1) / 2) + 1 by omega, A_odd]⟩
        · rcases Nat.eq_zero_or_pos k with rfl | hk
          · exfalso
            exact hex ⟨0, by omega, by rw [A_le2 _ (by omega), A_le2 _ (by omega)],
              fun j hj _ => by omega, A_le2 _ (by omega)⟩
          · exact ⟨k / 2, by omega, by omega⟩
      obtain ⟨m, hm, hkm⟩ := hodd
      have hAk : A (k + 1) = B m := by rw [hkm, A_odd]
      have hno : ∀ i, i < k + 1 → A i ≠ A (k + 1) := by
        intro i hi; rw [hAk]; exact odd_first m i hm (by omega)
      have hst : step (state k) = (As k ++ [A (k + 2)], (state k).2) := by
        unfold step
        simp only [h1, hv]
        cases hl : (List.range ((As k).length - 1)).filter
          (fun i => decide ((As k).getD i 0 = A (k + 1) ∧ i ∉ (state k).2)) with
        | nil =>
          have hb := B_lt hm
          simp only
          rw [As_getD _ _ (by rw [hAk]; omega), hAk, ← E m hm, show 2 * m + 2 = k + 2 by omega]
        | cons x xs =>
          exfalso
          have hx := (hmem x).mp (by rw [hl]; simp)
          exact hno x hx.1 hx.2.1
      rw [hs, hst]
      refine ⟨(As_succ k).symm, ?_⟩
      intro i
      rw [h2]
      constructor
      · rintro ⟨j, hj, hjk, e⟩; exact ⟨j, hj, by omega, e⟩
      · rintro ⟨j, hj, hjk, e⟩
        by_cases hjk' : j ≤ k
        · exact ⟨j, hj, hjk', e⟩
        · have hj' : j = k + 1 := by omega
          subst hj'
          exact absurd e.symm (hno i hj)

lemma a_eq (n : ℕ) : a n = A n := by
  unfold a; rw [(state_eq n).1, As_getD _ _ (by omega)]

lemma B_next (n : ℕ) : 1 ≤ n → B (n + 1) + 1 = B n ∨
    (B (n + 1) = 2 * B n ∧ ∀ v, 1 ≤ v → v ≤ B n → B v ≤ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · interval_cases n
      · right; refine ⟨by rw [B1, B2], fun v h1 h2 => ?_⟩
        rw [B1] at h2
        have : v = 1 := by omega
        rw [this, B1]
      · right
        refine ⟨by rw [B2, show 2 + 1 = 2 * 1 + 1 by norm_num, B_odd 1 le_rfl, B1], fun v h1 h2 => ?_⟩
        rw [B2] at h2
        rcases (by omega : v = 1 ∨ v = 2) with rfl | rfl
        · rw [B1]; omega
        · rw [B2]
    · rcases cases_nat n h3 with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · left; rw [show 2 * x + 1 + 1 = 2 * x + 2 by ring, B_even x hx, B_odd x hx]
      · rw [show 2 * x + 2 + 1 = 2 * (x + 1) + 1 by ring, B_odd _ (by omega), B_even x hx]
        rcases ih x (by omega) hx with h | ⟨h, hv⟩
        · left; omega
        · right
          refine ⟨by omega, fun v h1 h2 => ?_⟩
          rcases Nat.lt_or_ge v 3 with h3' | h3'
          · interval_cases v
            · rw [B1]; omega
            · rw [B2]; omega
          · rcases cases_nat v h3' with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
            · rw [B_odd y hy]; have := hv y hy (by omega); omega
            · rw [B_even y hy]; have := hv y hy (by omega); omega

lemma bl_eq (k : ℕ) : (bl k).headD 0 = B (k + 1) ∧
    ∀ v, v ∈ bl k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ B i = v := by
  induction k with
  | zero =>
    refine ⟨by simp [bl, B1], fun v => ?_⟩
    simp only [bl, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨1, le_rfl, le_rfl, B1⟩
    · rintro ⟨i, h1, h2, h3⟩
      have : i = 1 := by omega
      rw [this, B1] at h3; exact h3.symm
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hbl : bl (k + 1) = (if (bl k).headD 0 < mex (bl k) then 2 * (bl k).headD 0
      else (bl k).headD 0 - 1) :: bl k := rfl
    have hval : (if (bl k).headD 0 < mex (bl k) then 2 * (bl k).headD 0
      else (bl k).headD 0 - 1) = B (k + 2) := by
      rw [h1]
      rcases B_next (k + 1) (by omega) with h | ⟨h, hv⟩
      · rw [if_neg, show k + 2 = k + 1 + 1 by ring]
        · omega
        · have hm : mex (bl k) ≤ B (k + 2) := by
            apply Nat.sInf_le
            refine ⟨B_pos (by omega), fun hin => ?_⟩
            obtain ⟨i, i1, i2, i3⟩ := (h2 _).mp hin
            have := congrArg B i3
            rw [B_inv i1, B_inv (by omega)] at this
            omega
          rw [show k + 2 = k + 1 + 1 by ring] at hm
          omega
      · rw [if_pos]
        · rw [← h]
        · have hne : ({m : ℕ | 0 < m ∧ m ∉ bl k}).Nonempty := by
            refine ⟨B (k + 2), B_pos (by omega), fun hin => ?_⟩
            obtain ⟨i, i1, i2, i3⟩ := (h2 _).mp hin
            have := congrArg B i3
            rw [B_inv i1, B_inv (by omega)] at this
            omega
          have hin := Nat.sInf_mem hne
          by_contra hc
          have hm : mex (bl k) ≤ B (k + 1) := by omega
          exact hin.2 ((h2 _).mpr ⟨B (mex (bl k)), B_pos hin.1, hv _ hin.1 hm, B_inv hin.1⟩)
    rw [hbl, hval]
    refine ⟨rfl, fun v => ?_⟩
    rw [List.mem_cons, h2]
    constructor
    · rintro (rfl | ⟨i, i1, i2, i3⟩)
      · exact ⟨k + 2, by omega, by omega, rfl⟩
      · exact ⟨i, i1, by omega, i3⟩
    · rintro ⟨i, i1, i2, i3⟩
      by_cases h : i ≤ k + 1
      · exact Or.inr ⟨i, i1, h, i3⟩
      · have : i = k + 2 := by omega
        rw [this] at i3; exact Or.inl i3.symm

lemma pow_shift (m x : ℕ) : A (4 ^ m * (x + 2) - 2) = A x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ≤ 4 ^ m * (x + 2) := by nlinarith
    have : 4 ^ (m + 1) * (x + 2) - 2 = 4 * (4 ^ m * (x + 2) - 2 + 1) + 2 := by
      have : 4 ^ (m + 1) * (x + 2) = 4 * (4 ^ m * (x + 2)) := by ring
      omega
    rw [this, A_six _ (by omega), Nat.add_sub_cancel, ih]

lemma two_shift (c v k : ℕ) (h2 : 2 ≤ c) (h0 : A (c - 2) = v) (h1 : A (2 * c - 2) = v) :
    A (c * 2 ^ k - 2) = v := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have := pow_shift m (c - 2)
    rw [Nat.sub_add_cancel h2] at this
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm, this, h0]
  · have := pow_shift m (2 * c - 2)
    rw [Nat.sub_add_cancel (by omega)] at this
    rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num,
      show c * (4 ^ m * 2) = 4 ^ m * (2 * c) by ring, this, h1]

lemma even_shift (c v k : ℕ) (h2 : 2 ≤ c) (h0 : A (c - 2) = v) : A (c * 2 ^ (2 * k) - 2) = v := by
  have := pow_shift k (c - 2)
  rw [Nat.sub_add_cancel h2] at this
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm, this, h0]

lemma odd_shift (c v k : ℕ) (h2 : 2 ≤ c) (h1 : A (2 * c - 2) = v) :
    A (c * 2 ^ (2 * k + 1) - 2) = v := by
  have := even_shift (2 * c) v k (by omega) h1
  rw [← this]; congr 2; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a327883.main := by
  have A3 : A 3 = 1 := by rw [show 3 = 2 * 1 + 1 by norm_num, A_odd, B1]
  have A4 : A 4 = 0 := by rw [show 4 = 4 * 1 by norm_num, A_four 1 le_rfl]
  have A5 : A 5 = 2 := by rw [show 5 = 2 * 2 + 1 by norm_num, A_odd, B2]
  have B3 : B 3 = 4 := by rw [show 3 = 2 * 1 + 1 by norm_num, B_odd 1 le_rfl, B1]
  have B4 : B 4 = 3 := by rw [show 4 = 2 * 1 + 2 by norm_num, B_even 1 le_rfl, B1]
  have A7 : A 7 = 4 := by rw [show 7 = 2 * 3 + 1 by norm_num, A_odd, B3]
  have A9 : A 9 = 3 := by rw [show 9 = 2 * 4 + 1 by norm_num, A_odd, B4]
  have A8 : A 8 = 1 := by rw [show 8 = 4 * 2 by norm_num, A_four 2 (by omega)]
  have A12 : A 12 = 2 := by rw [show 12 = 4 * 3 by norm_num, A_four 3 (by omega)]
  have A16 : A 16 = 3 := by rw [show 16 = 4 * 4 by norm_num, A_four 4 (by omega)]
  have A20 : A 20 = 4 := by rw [show 20 = 4 * 5 by norm_num, A_four 5 (by omega)]
  simp only [a_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := two_shift 2 0 j le_rfl (A_le2 _ (by omega)) (A_le2 _ (by omega))
    rw [← this]; congr 2; ring
  · exact fun k => two_shift 3 0 k (by omega) (A_le2 _ (by omega)) A4
  · exact fun k => two_shift 5 1 k (by omega) A3 A8
  · exact fun k => two_shift 7 2 k (by omega) A5 A12
  · exact fun k => ⟨even_shift 11 3 k (by omega) A9, odd_shift 9 3 k (by omega) A16⟩
  · exact fun k => ⟨odd_shift 11 4 k (by omega) A20, even_shift 9 4 k (by omega) A7⟩
  · intro k hk
    unfold b
    rw [A_odd, (bl_eq (k - 1)).1, Nat.sub_add_cancel hk]
  · intro k hk
    rw [A_four k hk]; omega
  · intro k hk
    rw [A_six k hk]
  · intro m k hm
    exact (pow_shift m k).symm
