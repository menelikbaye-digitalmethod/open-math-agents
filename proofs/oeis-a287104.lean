import OMAStatements.S_oeis_a287104
import Mathlib

/-!
Proof of the gap conjecture of A287104. The limit word is read by a window automaton whose
states are the reversed factors of length 6; the table sim_table shows that the substitution
maps accepted words to accepted words, so every window of 6 letters is one of 13 factors, and
the gaps are read off these factors. The theorem stable shows that the letter a n does not
depend on the iterate chosen.
-/

namespace OMA.P_oeis_a287104

open OMA.S_oeis_a287104

/-- The substitution on words. -/
def sg (l : List ℕ) : List ℕ := l.flatMap sub

/-- Iterates of the substitution on an arbitrary word. -/
def itl : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k + 1, l => sg (itl k l)

theorem sg_append (l1 l2 : List ℕ) : sg (l1 ++ l2) = sg l1 ++ sg l2 := by
  simp [sg]

theorem itl_append (k : ℕ) (l1 l2 : List ℕ) : itl k (l1 ++ l2) = itl k l1 ++ itl k l2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [itl, ih, sg_append]

theorem itl_succ' (k : ℕ) (l : List ℕ) : itl (k + 1) l = itl k (sg l) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show sg (itl (k + 1) l) = sg (itl k (sg l))
    rw [ih]

theorem iter_eq (k : ℕ) : iter k = itl k [0] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iter, itl, ih, sg]

theorem sub_len (c : ℕ) : 1 ≤ (sub c).length := by
  rcases c with _ | _ | c <;> simp [sub]

theorem sg_len (l : List ℕ) : l.length ≤ (sg l).length := by
  induction l with
  | nil => simp [sg]
  | cons c l ih =>
    have h : sg (c :: l) = sub c ++ sg l := by simp [sg]
    rw [h, List.length_append, List.length_cons]
    have := sub_len c
    omega

theorem itl_len (k : ℕ) (l : List ℕ) : l.length ≤ (itl k l).length := by
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact le_trans ih (sg_len _)

/-- The iterates of the letter 1; they are prefixes of each other. -/
def P (k : ℕ) : List ℕ := itl k [1]

theorem P_succ (k : ℕ) : P (k + 1) = P k ++ itl k [2] := by
  show itl (k + 1) [1] = _
  rw [itl_succ']
  exact itl_append k [1] [2]

theorem iter_succ (k : ℕ) : iter (k + 1) = P k ++ iter k := by
  rw [iter_eq, iter_eq, itl_succ']
  exact itl_append k [1] [0]

theorem P_len (k : ℕ) : k + 1 ≤ (P k).length := by
  induction k with
  | zero => simp [P, itl]
  | succ k ih =>
    rw [P_succ, List.length_append]
    have := itl_len k [2]
    simp at this
    omega

theorem P_prefix (k d : ℕ) : P k <+: P (k + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    refine ih.trans ?_
    show P (k + d) <+: P (k + d + 1)
    rw [P_succ]
    exact List.prefix_append _ _

theorem P_getD (j d : ℕ) : (P (j + d)).getD j 0 = (P j).getD j 0 := by
  obtain ⟨t, ht⟩ := P_prefix j d
  rw [← ht]
  exact List.getD_append _ _ _ _ (P_len j)

/-- Stability: the (j+1)-th letter of every iterate from the (j+1)-th on is the same. -/
theorem iter_getD (j d : ℕ) : (iter (j + d + 1)).getD j 0 = (P j).getD j 0 := by
  rw [iter_succ, List.getD_append _ _ _ _ (lt_of_lt_of_le (by omega) (P_len (j + d)))]
  exact P_getD j d

theorem a_eq (j d : ℕ) : a (j + 1) = (P (j + d)).getD j 0 := by
  rw [P_getD]
  have := iter_getD j 0
  simpa [a] using this

/-- Well-definedness of the limit word: for k ≥ n ≥ 1 the n-th letter of `iter k` is `a n`. -/
theorem stable (n k : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ k) : (iter k).getD (n - 1) 0 = a n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d + 1 := ⟨k - (j + 1), by omega⟩
  rw [a_eq j 0]
  simpa using iter_getD j d

/-- The reversed factors of length 6 of the limit word, and the reversed prefixes of length < 6. -/
def F : List (List ℕ) :=
  [[], [1], [2, 1], [0, 2, 1], [1, 0, 2, 1], [0, 1, 0, 2, 1], [1, 0, 1, 0, 2, 1],
   [2, 1, 0, 1, 0, 2], [1, 2, 1, 0, 1, 0], [0, 1, 2, 1, 0, 1], [1, 0, 1, 2, 1, 0],
   [2, 1, 0, 1, 2, 1], [0, 2, 1, 0, 1, 2], [1, 0, 2, 1, 0, 1], [2, 1, 0, 2, 1, 0],
   [1, 2, 1, 0, 2, 1], [0, 1, 2, 1, 0, 2], [0, 1, 0, 2, 1, 0], [0, 2, 1, 0, 1, 0]]

/-- One step of the window automaton: the state is the reversed window of the last 6 letters. -/
def step (s : List ℕ) (c : ℕ) : Option (List ℕ) :=
  if c < 3 ∧ (c :: s).take 6 ∈ F then some ((c :: s).take 6) else none

def run : List ℕ → List ℕ → Option (List ℕ)
  | s, [] => some s
  | s, c :: l => (step s c).bind (fun t => run t l)

/-- The state reached after the image of a word, from the state reached after the word. -/
def phi (s : List ℕ) : List ℕ := ((sg s.reverse).reverse).take 6

theorem run_append (l1 l2 s : List ℕ) :
    run s (l1 ++ l2) = (run s l1).bind (fun t => run t l2) := by
  induction l1 generalizing s with
  | nil => simp [run]
  | cons c l ih =>
    simp only [List.cons_append, run]
    cases step s c with
    | none => simp
    | some t => simp [ih]

theorem step_spec {s t : List ℕ} {c : ℕ} (h : step s c = some t) :
    c < 3 ∧ t ∈ F ∧ t = (c :: s).take 6 := by
  unfold step at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨hc.1, hc.2, rfl⟩

theorem sim_table : ∀ s ∈ F, ∀ c ∈ [0, 1, 2], ∀ t ∈ F,
    step s c = some t → run (phi s) (sub c) = some (phi t) := by
  decide +kernel

theorem sim (l : List ℕ) : ∀ s t : List ℕ, s ∈ F → run s l = some t →
    run (phi s) (sg l) = some (phi t) ∧ t ∈ F := by
  induction l with
  | nil =>
    intro s t hs h
    simp only [run, Option.some.injEq] at h
    subst h
    exact ⟨by simp [sg, run], hs⟩
  | cons c l ih =>
    intro s t hs h
    simp only [run] at h
    cases h1 : step s c with
    | none => simp [h1] at h
    | some s1 =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      obtain ⟨hc, hs1, -⟩ := step_spec h1
      have hcm : c ∈ [0, 1, 2] := by
        interval_cases c <;> simp
      have h2 := sim_table s hs c hcm s1 hs1 h1
      obtain ⟨h3, h4⟩ := ih s1 t hs1 h
      refine ⟨?_, h4⟩
      have e : sg (c :: l) = sub c ++ sg l := by simp [sg]
      rw [e, run_append, h2]
      simpa using h3

theorem run_P (k : ℕ) : ∃ t, t ∈ F ∧ run [] (P k) = some t := by
  induction k with
  | zero => exact ⟨[1], by decide +kernel, by decide +kernel⟩
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := ih
    have h0 : ([] : List ℕ) ∈ F := by decide +kernel
    obtain ⟨h1, -⟩ := sim (P k) [] t h0 h
    have hphi : phi [] = [] := by decide +kernel
    rw [hphi] at h1
    have hphiF : ∀ t ∈ F, phi t ∈ F := by decide +kernel
    exact ⟨phi t, hphiF t ht, h1⟩

theorem run_six {s t : List ℕ} {x1 x2 x3 x4 x5 x6 : ℕ}
    (h : run s [x1, x2, x3, x4, x5, x6] = some t) : [x6, x5, x4, x3, x2, x1] ∈ F := by
  simp only [run, Option.bind_eq_some_iff] at h
  obtain ⟨t1, h1, t2, h2, t3, h3, t4, h4, t5, h5, t6, h6, h7⟩ := h
  obtain ⟨-, -, e1⟩ := step_spec h1
  obtain ⟨-, -, e2⟩ := step_spec h2
  obtain ⟨-, -, e3⟩ := step_spec h3
  obtain ⟨-, -, e4⟩ := step_spec h4
  obtain ⟨-, -, e5⟩ := step_spec h5
  obtain ⟨-, m6, e6⟩ := step_spec h6
  subst e1 e2 e3 e4 e5
  have : t6 = [x6, x5, x4, x3, x2, x1] := by
    rw [e6]; simp
  rw [← this]
  exact m6

theorem split6 (l : List ℕ) (i : ℕ) (h : i + 6 ≤ l.length) :
    ∃ l2, l = l.take i ++ [l.getD i 0, l.getD (i + 1) 0, l.getD (i + 2) 0, l.getD (i + 3) 0,
      l.getD (i + 4) 0, l.getD (i + 5) 0] ++ l2 := by
  refine ⟨l.drop (i + 6), ?_⟩
  apply List.ext_getElem?
  intro n
  rcases lt_or_ge n i with hn | hn
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
    simp [hn]
  · rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
    have hl : (l.take i).length = i := by simp; omega
    rw [hl]
    obtain ⟨m, rfl⟩ : ∃ m, n = i + m := ⟨n - i, by omega⟩
    simp only [Nat.add_sub_cancel_left]
    rcases m with _ | _ | _ | _ | _ | _ | m
    all_goals simp [List.getD_eq_getElem?_getD]
    all_goals first
      | (rw [List.getElem?_eq_getElem (by omega)]; simp)
      | (congr 1; omega)

/-- Every reversed window of 6 consecutive letters of the limit word is in F. -/
theorem window (i : ℕ) :
    [a (i + 6), a (i + 5), a (i + 4), a (i + 3), a (i + 2), a (i + 1)] ∈ F := by
  obtain ⟨t, -, ht⟩ := run_P (i + 5)
  have hlen := P_len (i + 5)
  obtain ⟨l2, hl⟩ := split6 (P (i + 5)) i (by omega)
  have e1 : a (i + 1) = (P (i + 5)).getD i 0 := a_eq i 5
  have e2 : a (i + 2) = (P (i + 5)).getD (i + 1) 0 := a_eq (i + 1) 4
  have e3 : a (i + 3) = (P (i + 5)).getD (i + 2) 0 := a_eq (i + 2) 3
  have e4 : a (i + 4) = (P (i + 5)).getD (i + 3) 0 := a_eq (i + 3) 2
  have e5 : a (i + 5) = (P (i + 5)).getD (i + 4) 0 := a_eq (i + 4) 1
  have e6 : a (i + 6) = (P (i + 5)).getD (i + 5) 0 := a_eq (i + 5) 0
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6] at hl
  rw [hl, List.append_assoc, run_append] at ht
  obtain ⟨s1, -, h1⟩ := Option.bind_eq_some_iff.mp ht
  rw [run_append] at h1
  obtain ⟨s2, h2, -⟩ := Option.bind_eq_some_iff.mp h1
  exact run_six h2

theorem facts : ∀ t ∈ F, t.length = 6 →
    (t.getD 5 9 = 0 → t.getD 4 9 ≠ 0 ∧ (t.getD 3 9 = 0 ∨ t.getD 2 9 = 0 ∨ t.getD 1 9 = 0)) ∧
    (t.getD 5 9 = 1 → t.getD 4 9 ≠ 1 ∧ (t.getD 3 9 = 1 ∨ t.getD 2 9 = 1)) ∧
    (t.getD 5 9 = 2 → t.getD 4 9 ≠ 2 ∧ t.getD 3 9 ≠ 2 ∧
      (t.getD 2 9 = 2 ∨ t.getD 1 9 = 2 ∨ t.getD 0 9 = 2)) := by
  decide +kernel

theorem facts_a (i : ℕ) :
    (a (i + 1) = 0 → a (i + 2) ≠ 0 ∧ (a (i + 3) = 0 ∨ a (i + 4) = 0 ∨ a (i + 5) = 0)) ∧
    (a (i + 1) = 1 → a (i + 2) ≠ 1 ∧ (a (i + 3) = 1 ∨ a (i + 4) = 1)) ∧
    (a (i + 1) = 2 → a (i + 2) ≠ 2 ∧ a (i + 3) ≠ 2 ∧
      (a (i + 4) = 2 ∨ a (i + 5) = 2 ∨ a (i + 6) = 2)) := by
  have := facts _ (window i) (by simp)
  simpa using this

/-- Gaps of the enumeration of a predicate with locally bounded gaps. -/
theorem gap (p : ℕ → Prop) (lo hi : ℕ) (h0 : ∃ m, p m)
    (hlo : ∀ m j, p m → 0 < j → j < lo → ¬ p (m + j))
    (hhi : ∀ m, p m → ∃ j, 0 < j ∧ j ≤ hi ∧ p (m + j)) (k : ℕ) :
    lo ≤ Nat.nth p (k + 1) - Nat.nth p k ∧ Nat.nth p (k + 1) - Nat.nth p k ≤ hi := by
  classical
  have inf : {m | p m}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    induction N with
    | zero =>
      obtain ⟨m, hm⟩ := h0
      obtain ⟨j, hj, -, hp⟩ := hhi m hm
      exact ⟨m + j, hp, by omega⟩
    | succ N ih =>
      obtain ⟨b, hb, hlt⟩ := ih
      obtain ⟨j, hj, -, hp⟩ := hhi b hb
      exact ⟨b + j, hp, by omega⟩
  have hm : p (Nat.nth p k) := Nat.nth_mem_of_infinite inf k
  have hm' : p (Nat.nth p (k + 1)) := Nat.nth_mem_of_infinite inf (k + 1)
  have hlt : Nat.nth p k < Nat.nth p (k + 1) := Nat.nth_strictMono inf (Nat.lt_succ_self k)
  obtain ⟨j, hj0, hjhi, hpj⟩ := hhi _ hm
  have hle : Nat.nth p (k + 1) ≤ Nat.nth p k + j := by
    by_contra hcon
    have hc := Nat.nth_count hpj
    have h1 : Nat.nth p (Nat.count p (Nat.nth p k + j)) < Nat.nth p (k + 1) := by
      rw [hc]; omega
    have h2 : Nat.count p (Nat.nth p k + j) < k + 1 := (Nat.nth_strictMono inf).lt_iff_lt.mp h1
    have h3 : Nat.nth p (Nat.count p (Nat.nth p k + j)) ≤ Nat.nth p k :=
      (Nat.nth_strictMono inf).monotone (by omega)
    rw [hc] at h3
    omega
  refine ⟨?_, by omega⟩
  by_contra hcon
  have := hlo (Nat.nth p k) (Nat.nth p (k + 1) - Nat.nth p k) hm (by omega) (by omega)
  apply this
  have e : Nat.nth p k + (Nat.nth p (k + 1) - Nat.nth p k) = Nat.nth p (k + 1) := by omega
  rw [e]
  exact hm'

theorem a3 : a 3 = 0 := by decide +kernel
theorem a1 : a 1 = 1 := by decide +kernel
theorem a2 : a 2 = 2 := by decide +kernel

theorem gap0 (k : ℕ) :
    2 ≤ Nat.nth (fun m => 0 < m ∧ a m = 0) (k + 1) - Nat.nth (fun m => 0 < m ∧ a m = 0) k ∧
    Nat.nth (fun m => 0 < m ∧ a m = 0) (k + 1) - Nat.nth (fun m => 0 < m ∧ a m = 0) k ≤ 4 := by
  apply gap _ 2 4 ⟨3, by norm_num, a3⟩
  · rintro m j ⟨hm, h⟩ hj0 hj2 ⟨-, h'⟩
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    obtain rfl : j = 1 := by omega
    exact ((facts_a i).1 h).1 h'
  · rintro m ⟨hm, h⟩
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    rcases ((facts_a i).1 h).2 with h' | h' | h'
    · exact ⟨2, by norm_num, by norm_num, by omega, h'⟩
    · exact ⟨3, by norm_num, by norm_num, by omega, h'⟩
    · exact ⟨4, by norm_num, by norm_num, by omega, h'⟩

theorem gap1 (k : ℕ) :
    2 ≤ Nat.nth (fun m => 0 < m ∧ a m = 1) (k + 1) - Nat.nth (fun m => 0 < m ∧ a m = 1) k ∧
    Nat.nth (fun m => 0 < m ∧ a m = 1) (k + 1) - Nat.nth (fun m => 0 < m ∧ a m = 1) k ≤ 3 := by
  apply gap _ 2 3 ⟨1, by norm_num, a1⟩
  · rintro m j ⟨hm, h⟩ hj0 hj2 ⟨-, h'⟩
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    obtain rfl : j = 1 := by omega
    exact ((facts_a i).2.1 h).1 h'
  · rintro m ⟨hm, h⟩
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    rcases ((facts_a i).2.1 h).2 with h' | h'
    · exact ⟨2, by norm_num, by norm_num, by omega, h'⟩
    · exact ⟨3, by norm_num, by norm_num, by omega, h'⟩

theorem gap2 (k : ℕ) :
    3 ≤ Nat.nth (fun m => 0 < m ∧ a m = 2) (k + 1) - Nat.nth (fun m => 0 < m ∧ a m = 2) k ∧
    Nat.nth (fun m => 0 < m ∧ a m = 2) (k + 1) - Nat.nth (fun m => 0 < m ∧ a m = 2) k ≤ 5 := by
  apply gap _ 3 5 ⟨2, by norm_num, a2⟩
  · rintro m j ⟨hm, h⟩ hj0 hj2 ⟨-, h'⟩
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · exact ((facts_a i).2.2 h).1 h'
    · exact ((facts_a i).2.2 h).2.1 h'
  · rintro m ⟨hm, h⟩
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    rcases ((facts_a i).2.2 h).2.2 with h' | h' | h'
    · exact ⟨3, by norm_num, by norm_num, by omega, h'⟩
    · exact ⟨4, by norm_num, by norm_num, by omega, h'⟩
    · exact ⟨5, by norm_num, by norm_num, by omega, h'⟩

end OMA.P_oeis_a287104

theorem OMA.solution : type_of% @OMA.S_oeis_a287104.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h0 := OMA.P_oeis_a287104.gap0 k
  have h1 := OMA.P_oeis_a287104.gap1 k
  have h2 := OMA.P_oeis_a287104.gap2 k
  simp only [OMA.S_oeis_a287104.u, OMA.S_oeis_a287104.v, OMA.S_oeis_a287104.w,
    Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_, ?_⟩ <;> omega
