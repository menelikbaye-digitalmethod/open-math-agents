import OMAStatements.S_oeis_a284884
import Mathlib

/-! Proof. Every block `sigma y` has as many `0`s as `1`s, so a prefix of the fixed point has
`|2 #0 - length| ≤ 1`. A factor `0 1` never straddles two blocks (each block starts with `0`)
and occurs exactly once inside each block, at its start. So the `n`-th position `p` of `1` in the
difference sequence is `|σ(u)| + 1` with `u` the prefix of length `n - 1`, and
`|σ(u)| = 4 (n - 1) - 2 #0(u)` lies in `[3n - 4, 3n - 2]`. -/

namespace OMA.P284884

open OMA.S_oeis_a284884

def S (v : List ℕ) : List ℕ := v.flatMap sigma

lemma sigma_ne {y : ℕ} (h : y ≠ 0) : sigma y = [0, 1, 1, 0] := by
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
    A284878 i = (iter K).getD (i - 1) 0 := by
  unfold A284878
  rcases le_total i K with h | h
  · exact getD_of_prefix (iter_prefix_le h) (by have := length_iter i; omega)
  · exact (getD_of_prefix (iter_prefix_le h) h2).symm

lemma letters (k : ℕ) : ∀ x ∈ iter k, x = 0 ∨ x = 1 := by
  cases k with
  | zero => intro x hx; simp [iter] at hx; left; exact hx
  | succ k =>
    rw [iter_succ]
    intro x hx
    simp only [S, List.mem_flatMap] at hx
    obtain ⟨y, -, hy⟩ := hx
    by_cases h0 : y = 0
    · subst h0; simp [sigma] at hy; omega
    · rw [sigma_ne h0] at hy; simp at hy; omega

lemma getD01 (k j : ℕ) : (iter k).getD j 0 = 0 ∨ (iter k).getD j 0 = 1 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < (iter k).length
  · rw [List.getElem?_eq_getElem hj]
    exact letters k _ (List.getElem_mem hj)
  · rw [List.getElem?_eq_none (by omega)]
    simp

lemma T_iff {i K : ℕ} (h1 : 1 ≤ i) (hK : i < (iter K).length) :
    A284881 i = 1 ↔ ((iter K).getD (i - 1) 0 = 0 ∧ (iter K).getD i 0 = 1) := by
  unfold A284881
  rw [A_eq (i := i + 1) (K := K) (by omega) (by omega), A_eq (K := K) h1 (by omega),
    Nat.add_sub_cancel]
  rcases getD01 K (i - 1) with h | h <;> rcases getD01 K i with h' | h' <;> rw [h, h'] <;> decide

/-! ### Counting the factors `0 1` -/

def occ : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = 0 ∧ b = 1 then 1 else 0) + occ (b :: t)

lemma occ_snoc2 (u : List ℕ) (a b : ℕ) :
    occ (u ++ [a, b]) = occ (u ++ [a]) + (if a = 0 ∧ b = 1 then 1 else 0) := by
  induction u with
  | nil => simp [occ]
  | cons c u ih =>
    cases u with
    | nil => simp [occ]
    | cons d u =>
      simp only [List.cons_append] at ih ⊢
      simp only [occ]
      rw [ih]
      omega

lemma getD_app (l₁ l₂ : List ℕ) (i : ℕ) : (l₁ ++ l₂).getD (l₁.length + i) 0 = l₂.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD]

lemma take_succ_getD (l : List ℕ) (n : ℕ) (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

lemma count_eq (K : ℕ) : ∀ N, N ≤ (iter K).length →
    Nat.count (fun i => 1 ≤ i ∧ A284881 i = 1) N = occ ((iter K).take N) := by
  intro N
  induction N with
  | zero => intro _; simp [occ]
  | succ N ih =>
    intro hN
    rw [Nat.count_succ, ih (by omega)]
    cases N with
    | zero =>
      rw [take_succ_getD _ 0 (by omega)]
      simp [occ]
    | succ N =>
      rw [take_succ_getD _ (N + 1) (by omega), take_succ_getD _ N (by omega),
        List.append_assoc, List.singleton_append, occ_snoc2]
      congr 1
      have hT := T_iff (i := N + 1) (K := K) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hT
      by_cases hc : (iter K).getD N 0 = 0 ∧ (iter K).getD (N + 1) 0 = 1
      · rw [if_pos hc, if_pos ⟨by omega, hT.mpr hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc (hT.mp h.2))]

lemma S_head (u t : List ℕ) : ∃ t', S u ++ 0 :: t = 0 :: t' := by
  cases u with
  | nil => exact ⟨t, by simp [S]⟩
  | cons y u =>
    rw [S_cons]
    by_cases hy : y = 0
    · subst hy; exact ⟨1 :: (S u ++ 0 :: t), by simp [sigma]⟩
    · rw [sigma_ne hy]; exact ⟨1 :: 1 :: 0 :: (S u ++ 0 :: t), by simp⟩

lemma occ_S (u t : List ℕ) : occ (S u ++ 0 :: t) = u.length + occ (0 :: t) := by
  induction u with
  | nil => simp [S]
  | cons y u ih =>
    obtain ⟨t', ht'⟩ := S_head u t
    rw [S_cons, List.append_assoc, ht']
    rw [ht'] at ih
    by_cases hy : y = 0
    · subst hy
      simp only [sigma, List.cons_append, List.nil_append, occ, List.length_cons]
      simp
      omega
    · rw [sigma_ne hy]
      simp only [List.cons_append, List.nil_append, occ, List.length_cons]
      simp
      omega

/-! ### Balance of prefixes -/

lemma bal (v : List ℕ) (j : ℕ) (hj : j < (S v).length) :
    j ≤ 2 * ((S v).take j).count 0 + 1 ∧ 2 * ((S v).take j).count 0 ≤ j + 1 := by
  obtain ⟨m, r, -, hr, htake, -⟩ := decomp v j hj
  have hlen : ((S v).take j).length = j := List.length_take_of_le hj.le
  rw [htake] at hlen ⊢
  rw [List.count_append]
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

lemma infinite_T : {i | 1 ≤ i ∧ A284881 i = 1}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  set V := iter (B + 1) with hV
  have hVlen := length_iter (B + 1)
  rw [← hV] at hVlen
  have hne : V ≠ [] := by intro h; rw [h] at hVlen; simp at hVlen
  have hsplit := List.dropLast_append_getLast hne
  set s := V.dropLast
  set y := V.getLast hne
  have hW : iter (B + 2) = S s ++ sigma y := by
    rw [show B + 2 = (B + 1) + 1 by omega, iter_succ, ← hV, ← hsplit, S_append]
    simp [S]
  have hslen : s.length + 1 = V.length := by
    rw [← hsplit, List.length_append]; simp
  have hSs := length_S s
  have hy0 : (sigma y).getD 0 0 = 0 ∧ (sigma y).getD 1 0 = 1 := by
    by_cases hy : y = 0
    · rw [hy]; simp [sigma]
    · rw [sigma_ne hy]; simp
  have hylen : 2 ≤ (sigma y).length := by
    by_cases hy : y = 0
    · rw [hy]; simp [sigma]
    · rw [sigma_ne hy]; simp
  have hWlen : (S s).length + 1 < (iter (B + 2)).length := by
    rw [hW, List.length_append]; omega
  have hmem : 1 ≤ (S s).length + 1 ∧ A284881 ((S s).length + 1) = 1 := by
    refine ⟨by omega, (T_iff (K := B + 2) (by omega) hWlen).mpr ?_⟩
    rw [Nat.add_sub_cancel, hW]
    have e0 := getD_app (S s) (sigma y) 0
    have e1 := getD_app (S s) (sigma y) 1
    rw [Nat.add_zero] at e0
    rw [e0, e1]
    exact hy0
  have := hB hmem
  omega

end OMA.P284884

open OMA.S_oeis_a284884 OMA.P284884 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284884.main := by
  intro n hn
  unfold a
  have hinf := infinite_T
  have hPp := Nat.nth_mem_of_infinite hinf (n - 1)
  have hcnt := Nat.count_nth_of_infinite hinf (n - 1)
  set p := Nat.nth (fun i => 1 ≤ i ∧ A284881 i = 1) (n - 1) with hp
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
  have hprev : (S V).getD (p - 1) 0 = (sigma (V.getD m 0)).getD (r - 1) 0 := by
    have h1 : (S V).getD (p - 1) 0 = ((S V).take p).getD (p - 1) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega)]
    rw [h1, htake]
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [hT.2] at hget
      generalize V.getD m 0 = z at hget
      by_cases hz : z = 0
      · rw [hz] at hget; simp [sigma] at hget
      · rw [sigma_ne hz] at hget; simp at hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
    congr 1
    omega
  rw [hT.1] at hprev
  rw [hT.2] at hget
  have hr1 : r = 1 := by
    generalize V.getD m 0 = z at hr hprev hget
    by_cases hz : z = 0
    · subst hz
      simp only [sigma, List.length_cons, List.length_nil] at hr
      interval_cases r <;> simp [sigma] at hprev hget ⊢
    · rw [sigma_ne hz] at hr hprev hget
      simp only [List.length_cons, List.length_nil] at hr
      interval_cases r <;> simp at hprev hget ⊢
  subst hr1
  have htk : (sigma (V.getD m 0)).take 1 = [0] := by
    generalize V.getD m 0 = z
    by_cases hz : z = 0
    · rw [hz]; simp [sigma]
    · rw [sigma_ne hz]; simp
  rw [htk, occ_S] at hc
  simp only [occ, List.length_take_of_le hm.le] at hc
  -- now `n - 1 = m` and `p = |S (take m V)| + 1`
  have hcS := (counts_S (V.take m)).2
  rw [List.length_take_of_le hm.le] at hcS
  have hb : m ≤ 2 * (V.take m).count 0 + 1 ∧ 2 * (V.take m).count 0 ≤ m + 1 := by
    have hVq : V = S (iter (p - 1)) := by
      rw [hV, ← iter_succ]; congr 1; omega
    have := bal (iter (p - 1)) m (by rw [← hVq]; exact hm)
    rw [← hVq] at this
    exact this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
