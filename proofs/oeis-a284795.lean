import OMAStatements.S_oeis_a284795
import Mathlib

/-! Proof. Every block `sigma y` has as many `0`s as `1`s, so a prefix of the fixed point has
`0 ≤ 2 #0 - length ≤ 2`, and `≥ 1` when the next letter is `1` (the excess is `0` only at a block
boundary, where the next letter is `0`). Equal neighbours never straddle two blocks (each block
ends with `1` and starts with `0`); inside a block they occur only in `0011`, at offsets `0` and
`2`. So the `n`-th equal pair sits at offset `1` or `3` after `σ(u)`, `u` a prefix with
`#1(u) = ⌊(n - 1)/2⌋` followed by a `1`, and counting gives `3n - 1 ≤ a(n) ≤ 3n + 2`. -/

namespace OMA.P284795

open OMA.S_oeis_a284795

def S (v : List ℕ) : List ℕ := v.flatMap sigma

lemma sigma_ne {y : ℕ} (h : y ≠ 0) : sigma y = [0, 0, 1, 1] := by
  cases y with
  | zero => exact absurd rfl h
  | succ y => rfl

lemma S_cons (y : ℕ) (v : List ℕ) : S (y :: v) = sigma y ++ S v := by
  simp [S, List.flatMap_cons]

lemma S_append (u v : List ℕ) : S (u ++ v) = S u ++ S v := by
  simp [S, List.flatMap_append]

lemma iter_succ (k : ℕ) : iter (k + 1) = S (iter k) := by
  simp only [iter, S]
  rw [Function.iterate_succ_apply']

lemma counts_S (v : List ℕ) :
    2 * (S v).count 0 = (S v).length ∧ (S v).length + 2 * v.count 0 = 4 * v.length := by
  induction v with
  | nil => simp [S]
  | cons y v ih =>
    rw [S_cons]
    by_cases hy : y = 0
    · subst hy
      simp only [sigma, List.count_append, List.length_append, List.count_cons,
        List.length_cons, List.count_nil, List.length_nil]
      simp
      omega
    · rw [sigma_ne hy]
      simp only [List.count_append, List.length_append, List.count_cons,
        List.length_cons, List.count_nil, List.length_nil]
      simp [hy]
      omega

lemma decomp (v : List ℕ) (j : ℕ) (hj : j < (S v).length) :
    ∃ m r, m < v.length ∧ r < (sigma (v.getD m 0)).length ∧
      (S v).take j = S (v.take m) ++ (sigma (v.getD m 0)).take r ∧
      (S v).getD j 0 = (sigma (v.getD m 0)).getD r 0 := by
  induction v generalizing j with
  | nil => simp [S] at hj
  | cons y v ih =>
    rw [S_cons] at hj ⊢
    by_cases hsmall : j < (sigma y).length
    · refine ⟨0, j, by simp, by simpa using hsmall, ?_, ?_⟩
      · rw [List.take_append_of_le_length hsmall.le]
        simp [S]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hsmall]
    · push Not at hsmall
      obtain ⟨j', rfl⟩ : ∃ j', j = (sigma y).length + j' := ⟨j - (sigma y).length, by omega⟩
      have hj' : j' < (S v).length := by rw [List.length_append] at hj; omega
      obtain ⟨m, r, h1, h2, h3, h4⟩ := ih j' hj'
      refine ⟨m + 1, r, by simp; omega, by simpa using h2, ?_, ?_⟩
      · rw [List.take_append, List.take_of_length_le (l := sigma y) (by omega),
          Nat.add_sub_cancel_left, h3]
        simp [S_cons, List.append_assoc]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, h4]
        simp

lemma length_S (v : List ℕ) : 2 * v.length ≤ (S v).length := by
  have := (counts_S v).2
  have := List.count_le_length (a := 0) (l := v)
  omega

lemma length_iter (k : ℕ) : k + 1 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter_succ]
    have := length_S (iter k)
    omega

lemma iter_prefix (k : ℕ) : iter k <+: iter (k + 1) := by
  induction k with
  | zero => exact ⟨[1], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨S t, ?_⟩
    rw [show iter (k + 1 + 1) = S (iter (k + 1)) from iter_succ (k + 1)]
    conv_rhs => rw [← ht]
    rw [S_append, ← iter_succ k]

lemma iter_prefix_le {i K : ℕ} (h : i ≤ K) : iter i <+: iter K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (iter_prefix K)

lemma getD_of_prefix {u w : List ℕ} (h : u <+: w) {j : ℕ} (hj : j < u.length) :
    u.getD j 0 = w.getD j 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

lemma A_eq {i K : ℕ} (h1 : 1 ≤ i) (h2 : i - 1 < (iter K).length) :
    A284775 i = (iter K).getD (i - 1) 0 := by
  unfold A284775
  rcases le_total i K with h | h
  · exact getD_of_prefix (iter_prefix_le h) (by have := length_iter i; omega)
  · exact (getD_of_prefix (iter_prefix_le h) h2).symm

lemma T_iff {i K : ℕ} (h1 : 1 ≤ i) (hK : i < (iter K).length) :
    A284793 i = 0 ↔ (iter K).getD (i - 1) 0 = (iter K).getD i 0 := by
  unfold A284793
  rw [A_eq (i := i + 1) (K := K) (by omega) (by omega), A_eq (K := K) h1 (by omega),
    Nat.add_sub_cancel, sub_eq_zero, Nat.cast_inj, eq_comm]

lemma getD_app (l₁ l₂ : List ℕ) (i : ℕ) : (l₁ ++ l₂).getD (l₁.length + i) 0 = l₂.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD]

lemma getD_take_lt (l : List ℕ) {N i : ℕ} (h : i < N) : (l.take N).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

/-! ### Counting equal neighbours -/

def eqc : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = b then 1 else 0) + eqc (b :: t)

lemma eqc_snoc2 (u : List ℕ) (a b : ℕ) :
    eqc (u ++ [a, b]) = eqc (u ++ [a]) + (if a = b then 1 else 0) := by
  induction u with
  | nil => simp [eqc]
  | cons c u ih =>
    cases u with
    | nil => simp [eqc]
    | cons d u =>
      simp only [List.cons_append] at ih ⊢
      simp only [eqc]
      rw [ih]
      omega

lemma take_succ_getD (l : List ℕ) (n : ℕ) (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

lemma count_eq (K : ℕ) : ∀ N, N ≤ (iter K).length →
    Nat.count (fun i => 1 ≤ i ∧ A284793 i = 0) N = eqc ((iter K).take N) := by
  intro N
  induction N with
  | zero => intro _; simp [eqc]
  | succ N ih =>
    intro hN
    rw [Nat.count_succ, ih (by omega)]
    cases N with
    | zero =>
      rw [take_succ_getD _ 0 (by omega)]
      simp [eqc]
    | succ N =>
      rw [take_succ_getD _ (N + 1) (by omega), take_succ_getD _ N (by omega),
        List.append_assoc, List.singleton_append, eqc_snoc2]
      congr 1
      have hT := T_iff (i := N + 1) (K := K) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hT
      by_cases hc : (iter K).getD N 0 = (iter K).getD (N + 1) 0
      · rw [if_pos hc, if_pos ⟨by omega, hT.mpr hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc (hT.mp h.2))]

lemma S_head (u t : List ℕ) : ∃ t', S u ++ 0 :: t = 0 :: t' := by
  cases u with
  | nil => exact ⟨t, by simp [S]⟩
  | cons y u =>
    rw [S_cons]
    by_cases hy : y = 0
    · subst hy; exact ⟨1 :: (S u ++ 0 :: t), by simp [sigma]⟩
    · rw [sigma_ne hy]; exact ⟨0 :: 1 :: 1 :: (S u ++ 0 :: t), by simp⟩

lemma eqc_S (u t : List ℕ) :
    eqc (S u ++ 0 :: t) + 2 * u.count 0 = 2 * u.length + eqc (0 :: t) := by
  induction u with
  | nil => simp [S]
  | cons y u ih =>
    obtain ⟨t', ht'⟩ := S_head u t
    rw [S_cons, List.append_assoc, ht']
    rw [ht'] at ih
    by_cases hy : y = 0
    · subst hy
      simp only [sigma, List.cons_append, List.nil_append, eqc, List.length_cons,
        List.count_cons]
      simp
      omega
    · rw [sigma_ne hy]
      simp only [List.cons_append, List.nil_append, eqc, List.length_cons, List.count_cons]
      simp [hy]
      omega

lemma S_last (u : List ℕ) (hu : u ≠ []) : ∃ s, S u = s ++ [1] := by
  induction u with
  | nil => exact absurd rfl hu
  | cons y u ih =>
    rw [S_cons]
    by_cases hu' : u = []
    · subst hu'
      by_cases hy : y = 0
      · subst hy; exact ⟨[0], by simp [sigma, S]⟩
      · rw [sigma_ne hy]; exact ⟨[0, 0, 1], by simp [S]⟩
    · obtain ⟨s, hs⟩ := ih hu'
      exact ⟨sigma y ++ s, by rw [hs, List.append_assoc]⟩

/-! ### Balance of prefixes -/

lemma bal (v : List ℕ) (j : ℕ) (hj : j < (S v).length) :
    j ≤ 2 * ((S v).take j).count 0 ∧ 2 * ((S v).take j).count 0 ≤ j + 2 ∧
      ((S v).getD j 0 ≠ 0 → j + 1 ≤ 2 * ((S v).take j).count 0) := by
  obtain ⟨m, r, -, hr, htake, hget⟩ := decomp v j hj
  have hlen : ((S v).take j).length = j := List.length_take_of_le hj.le
  rw [htake] at hlen ⊢
  rw [hget, List.count_append]
  rw [List.length_append] at hlen
  have h0 := (counts_S (v.take m)).1
  generalize v.getD m 0 = z at hr hlen ⊢
  by_cases hz : z = 0
  · subst hz
    simp only [sigma, List.length_cons, List.length_nil] at hr
    interval_cases r <;> simp [sigma] at hlen ⊢ <;> omega
  · rw [sigma_ne hz] at hr hlen ⊢
    simp only [List.length_cons, List.length_nil] at hr
    interval_cases r <;> simp at hlen ⊢ <;> omega

/-! ### Infinitely many positions -/

lemma infinite_T : {i | 1 ≤ i ∧ A284793 i = 0}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  have hBlen := length_iter (B + 1)
  have hne : iter B ≠ [] := by
    intro h; have := length_iter B; rw [h] at this; simp at this
  obtain ⟨s, hs⟩ := S_last (iter B) hne
  have hV : iter (B + 1) = s ++ [1] := by rw [iter_succ, hs]
  have hW : iter (B + 2) = S s ++ [0, 0, 1, 1] := by
    rw [show B + 2 = (B + 1) + 1 by omega, iter_succ, hV, S_append]
    simp [S, sigma]
  have hslen : s.length + 1 = (iter (B + 1)).length := by rw [hV]; simp
  have hSs := length_S s
  have hWlen : (S s).length + 1 < (iter (B + 2)).length := by
    rw [hW, List.length_append]; simp
  have hmem : 1 ≤ (S s).length + 1 ∧ A284793 ((S s).length + 1) = 0 := by
    refine ⟨by omega, (T_iff (K := B + 2) (by omega) hWlen).mpr ?_⟩
    rw [Nat.add_sub_cancel, hW]
    have e0 := getD_app (S s) [0, 0, 1, 1] 0
    have e1 := getD_app (S s) [0, 0, 1, 1] 1
    rw [Nat.add_zero] at e0
    rw [e0, e1]
    rfl
  have := hB hmem
  omega

end OMA.P284795

open OMA.S_oeis_a284795 OMA.P284795 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284795.main := by
  intro n hn
  unfold a
  have hinf := infinite_T
  have hPp := Nat.nth_mem_of_infinite hinf (n - 1)
  have hcnt := Nat.count_nth_of_infinite hinf (n - 1)
  set p := Nat.nth (fun i => 1 ≤ i ∧ A284793 i = 0) (n - 1) with hp
  obtain ⟨hp1, hpT⟩ := hPp
  have hlenp := length_iter (p + 1)
  have hT := (T_iff (K := p + 1) hp1 (by omega)).mp hpT
  have hc := count_eq (p + 1) p (by omega)
  rw [hcnt] at hc
  set V := iter p with hV
  have hW : iter (p + 1) = S V := iter_succ p
  rw [hW] at hT hc hlenp
  obtain ⟨m, r, hm, hr, htake, hget⟩ := decomp V p (by omega)
  rw [htake] at hc
  have hplen : ((S V).take p).length = p := List.length_take_of_le (by omega)
  rw [htake, List.length_append, List.length_take_of_le hr.le] at hplen
  have hmV : (V.take m).length = m := List.length_take_of_le hm.le
  -- the pair cannot sit across a block boundary
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hm0 : V.take m ≠ [] := by
      intro h
      rw [h] at hplen
      simp [S] at hplen
      omega
    obtain ⟨s, hs⟩ := S_last (V.take m) hm0
    have hsl : s.length + 1 = p := by
      have := congrArg List.length hs
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    have h1 : (S V).getD (p - 1) 0 = 1 := by
      rw [← getD_take_lt (S V) (N := p) (by omega), htake, hs, List.take_zero, List.append_nil,
        show p - 1 = s.length + 0 by omega, getD_app]
      rfl
    have h2 : (S V).getD p 0 = 0 := by
      rw [hget]
      generalize V.getD m 0 = z
      by_cases hz : z = 0
      · rw [hz]; rfl
      · rw [sigma_ne hz]; rfl
    rw [h1, h2] at hT
    exact absurd hT (by norm_num)
  have hprev : (S V).getD (p - 1) 0 = (sigma (V.getD m 0)).getD (r - 1) 0 := by
    rw [← getD_take_lt (S V) (N := p) (by omega), htake, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), List.getElem?_take_of_lt (by omega),
      ← List.getD_eq_getElem?_getD]
    congr 1
    omega
  rw [hprev, hget] at hT
  have hVq : V = S (iter (p - 1)) := by
    rw [hV, ← iter_succ]; congr 1; omega
  have hbal := bal (iter (p - 1)) m (by rw [← hVq]; exact hm)
  rw [← hVq] at hbal
  have hcS := (counts_S (V.take m)).2
  rw [hmV] at hcS
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hz : V.getD m 0 = 0
  · rw [hz] at hr hT
    simp only [sigma, List.length_cons, List.length_nil] at hr
    interval_cases r
    · exact absurd rfl hr0
    · simp [sigma] at hT
  · have hb3 := hbal.2.2 hz
    rw [sigma_ne hz] at hr hT hc
    simp only [List.length_cons, List.length_nil] at hr
    interval_cases r
    · exact absurd rfl hr0
    · have e := eqc_S (V.take m) []
      simp only [eqc, hmV] at e
      rw [show ([0, 0, 1, 1] : List ℕ).take 1 = [0] from rfl] at hc
      omega
    · simp at hT
    · have e := eqc_S (V.take m) [0, 1]
      have e3 : eqc [0, 0, 1] = 1 := rfl
      rw [e3, hmV] at e
      rw [show ([0, 0, 1, 1] : List ℕ).take 3 = [0, 0, 1] from rfl] at hc
      omega
