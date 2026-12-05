import OMAStatements.S_oeis_a352110

namespace OMA.A352110

open S_oeis_a352110

private def Hits (w : List ℕ) (k x : ℕ) : Prop :=
  ∀ j < 5, (k + (w[j]?).getD 0) ∣ x + j

private theorem equal_bound {a x i j : ℕ} (h : i < j)
    (hi : a ∣ x + i) (hj : a ∣ x + j) : a ≤ j - i := by
  have hd := Nat.dvd_sub hj hi
  rw [show x + j - (x + i) = j - i by omega] at hd
  exact Nat.le_of_dvd (by omega) hd

private theorem even_index {a b : ℕ} (h : a ∣ b) :
    a % 2 = 0 → b % 2 = 0 := by
  intro ha
  exact Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr ha) h)

-- Equal divisors divide the gap between their indices. Even divisors force even indices.
private def constraints (a b c d e x : ℕ) : Prop :=
  (a = b → a ≤ 1) ∧
  (a = c → a ≤ 2) ∧
  (a = d → a ≤ 3) ∧
  (a = e → a ≤ 4) ∧
  (b = c → b ≤ 1) ∧
  (b = d → b ≤ 2) ∧
  (b = e → b ≤ 3) ∧
  (c = d → c ≤ 1) ∧
  (c = e → c ≤ 2) ∧
  (d = e → d ≤ 1) ∧
  (a % 2 = 0 → (x + 0) % 2 = 0) ∧
  (b % 2 = 0 → (x + 1) % 2 = 0) ∧
  (c % 2 = 0 → (x + 2) % 2 = 0) ∧
  (d % 2 = 0 → (x + 3) % 2 = 0) ∧
  (e % 2 = 0 → (x + 4) % 2 = 0)

private theorem hits_constraints {w : List ℕ} {k x : ℕ} (h : Hits w k x) :
    constraints
      (k + (w[0]?).getD 0) (k + (w[1]?).getD 0) (k + (w[2]?).getD 0)
      (k + (w[3]?).getD 0) (k + (w[4]?).getD 0) x := by
  unfold constraints
  refine ⟨fun he => equal_bound (i := 0) (j := 1) (by decide) (h 0 (by decide)) (he.symm ▸ h 1 (by decide)),
    fun he => equal_bound (i := 0) (j := 2) (by decide) (h 0 (by decide)) (he.symm ▸ h 2 (by decide)),
    fun he => equal_bound (i := 0) (j := 3) (by decide) (h 0 (by decide)) (he.symm ▸ h 3 (by decide)),
    fun he => equal_bound (i := 0) (j := 4) (by decide) (h 0 (by decide)) (he.symm ▸ h 4 (by decide)),
    fun he => equal_bound (i := 1) (j := 2) (by decide) (h 1 (by decide)) (he.symm ▸ h 2 (by decide)),
    fun he => equal_bound (i := 1) (j := 3) (by decide) (h 1 (by decide)) (he.symm ▸ h 3 (by decide)),
    fun he => equal_bound (i := 1) (j := 4) (by decide) (h 1 (by decide)) (he.symm ▸ h 4 (by decide)),
    fun he => equal_bound (i := 2) (j := 3) (by decide) (h 2 (by decide)) (he.symm ▸ h 3 (by decide)),
    fun he => equal_bound (i := 2) (j := 4) (by decide) (h 2 (by decide)) (he.symm ▸ h 4 (by decide)),
    fun he => equal_bound (i := 3) (j := 4) (by decide) (h 3 (by decide)) (he.symm ▸ h 4 (by decide)),
    even_index (h 0 (by decide)),
    even_index (h 1 (by decide)),
    even_index (h 2 (by decide)),
    even_index (h 3 (by decide)),
    even_index (h 4 (by decide))⟩

-- A block carries a common digit-sum offset k and starts at integer x.
private def Good (l : List ℕ) (k x : ℕ) : Prop :=
  ∀ i, i + 5 ≤ l.length → ¬ Hits ((l.drop i).take 5) k (x + i)

private theorem good_map {l : List ℕ} {k x t : ℕ} (h : Good l (k + t) x) :
    Good (l.map (t + ·)) k x := by
  intro i hi hit
  simp only [List.length_map] at hi
  apply h i hi
  intro j hj
  have hh := hit j hj
  rw [← List.map_drop, ← List.map_take, List.getElem?_map] at hh
  have hlen : j < ((l.drop i).take 5).length := by
    simp only [List.length_take, List.length_drop]
    omega
  rw [List.getElem?_eq_getElem hlen] at hh ⊢
  simpa [Nat.add_assoc] using hh

private def tail4 (l : List ℕ) := l.drop (l.length - 4)

private def Boundary (a b : List ℕ) (k : ℕ) : Prop :=
  ∀ j < 4, ∀ x, ¬ Hits (((a ++ b).drop j).take 5) k x

private theorem good_append {a b : List ℕ} {k x : ℕ}
    (ha : 4 ≤ a.length)
    (ga : Good a k x) (gb : Good b k (x + a.length))
    (gc : Boundary (tail4 a) (b.take 4) k) : Good (a ++ b) k x := by
  intro i hi hit
  simp only [List.length_append] at hi
  by_cases hleft : i + 5 ≤ a.length
  · apply ga i hleft
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)] at hit
    exact hit
  by_cases hright : a.length ≤ i
  · have hd : i = a.length + (i - a.length) := by omega
    rw [hd, ← List.drop_drop, List.drop_append_length] at hit
    exact gb (i - a.length) (by omega) (by simpa [Nat.add_assoc] using hit)
  · let j := i - (a.length - 4)
    have hj : j < 4 := by dsimp [j]; omega
    have he : a.length - 4 + j = i := by dsimp [j]; omega
    apply gc j hj (x + i)
    unfold tail4
    have ht : 5 - ((a.drop (a.length - 4)).drop j).length ≤ 4 := by
      simp only [List.length_drop]
      omega
    rw [List.drop_append_of_le_length (by simp; omega), List.take_append, List.take_take,
      Nat.min_eq_left ht, List.drop_drop, he]
    rw [List.drop_append_of_le_length (by omega), List.take_append] at hit
    simpa only [List.drop_drop, he] using hit

private theorem tail_append {a b : List ℕ} (h : 4 ≤ b.length) :
    tail4 (a ++ b) = tail4 b := by
  unfold tail4
  rw [List.length_append, show a.length + b.length - 4 = a.length + (b.length - 4) by omega,
    ← List.drop_drop, List.drop_append_length]

private theorem tail_map (t : ℕ) (a : List ℕ) :
    tail4 (a.map (t + ·)) = (tail4 a).map (t + ·) := by
  simp only [tail4, List.length_map, List.map_drop]

private theorem lw3 (m : ℕ) : lazyWeights (m + 3) =
    (lazyWeights m ++ lazyWeights (m + 1) ++ lazyWeights (m + 2)).map (1 + ·) := rfl

private theorem lw_length (n : ℕ) : n + 1 ≤ (lazyWeights n).length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n, ih with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | m + 3, ih =>
      have h1 := ih m (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih (m + 2) (by omega)
      rw [lw3]
      simp only [List.length_map, List.length_append]
      omega

private theorem four_le (m : ℕ) (hm : 2 ≤ m) : 4 ≤ (lazyWeights m).length := by
  by_cases h : m = 2
  · subst h
    decide
  · have := lw_length m
    omega

-- The last block of width m + 1 is the whole width m block with one more one.
private theorem tail_step (m : ℕ) (hm : 2 ≤ m) :
    tail4 (lazyWeights (m + 1)) = (tail4 (lazyWeights m)).map (1 + ·) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  rw [show r + 2 + 1 = r + 3 by omega, lw3, tail_map, tail_append (four_le _ hm)]

private theorem tail_iter (t : ℕ) :
    tail4 (lazyWeights (2 + t)) = [0, 1, 1, 2].map (t + ·) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 2 + (t + 1) = (2 + t) + 1 by omega, tail_step _ (by omega), ih, List.map_map]
    congr 1
    funext v
    simp only [Function.comp_apply]
    omega

-- The first block of width m + 3 is the whole width m block with one more one.
private theorem head_step (m : ℕ) (hm : 2 ≤ m) :
    (lazyWeights (m + 3)).take 4 = ((lazyWeights m).take 4).map (1 + ·) := by
  rw [lw3, ← List.map_take, List.append_assoc,
    List.take_append_of_le_length (four_le m hm)]

private theorem head_iter (r t : ℕ) (hr : 2 ≤ r) :
    (lazyWeights (r + 3 * t)).take 4 = ((lazyWeights r).take 4).map (t + ·) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show r + 3 * (t + 1) = (r + 3 * t) + 3 by omega, head_step _ (by omega), ih,
      List.map_map]
    congr 1
    funext v
    simp only [Function.comp_apply]
    omega

-- At the join of widths m and m + 1 the suffix has three shapes and the prefix one shape,
-- each with its own shift.
private theorem boundary (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    Boundary (tail4 (lazyWeights m)) ((lazyWeights (m + 1)).take 4) k := by
  obtain ⟨a, rfl⟩ : ∃ a, m = 2 + a := ⟨m - 2, by omega⟩
  rw [tail_iter]
  obtain ⟨t, h | h | h⟩ : ∃ t, a + 1 = 3 * t ∨ a = 3 * t ∨ a = 3 * t + 1 :=
    ⟨(a + 1) / 3, by omega⟩
  · rw [show 2 + a + 1 = 2 + 3 * t by omega, head_iter 2 t le_rfl,
      show (lazyWeights 2).take 4 = [0, 1, 1, 2] from rfl]
    intro j hj x hit
    have hc := hits_constraints hit
    interval_cases j <;> simp [constraints] at hc <;> omega
  · rw [show 2 + a + 1 = 3 + 3 * t by omega, head_iter 3 t (by norm_num),
      show (lazyWeights 3).take 4 = [1, 1, 2, 1] from rfl]
    intro j hj x hit
    have hc := hits_constraints hit
    interval_cases j <;> simp [constraints] at hc <;> omega
  · rw [show 2 + a + 1 = 4 + 3 * t by omega, head_iter 4 t (by norm_num),
      show (lazyWeights 4).take 4 = [1, 2, 1, 2] from rfl]
    intro j hj x hit
    have hc := hits_constraints hit
    interval_cases j <;> simp [constraints] at hc <;> omega

private theorem good_small (n k x : ℕ) (hn : n ≤ 4) (hk : 1 ≤ k) :
    Good (lazyWeights n) k x := by
  intro i hi hit
  have hc := hits_constraints hit
  interval_cases n
  · change i + 5 ≤ 1 at hi
    omega
  · change i + 5 ≤ 2 at hi
    omega
  · change i + 5 ≤ 4 at hi
    omega
  · change i + 5 ≤ 7 at hi
    have hi' : i < 3 := by omega
    rw [show lazyWeights 3 = [1, 1, 2, 1, 2, 2, 3] from rfl] at hc
    interval_cases i <;> simp [constraints] at hc <;> omega
  · change i + 5 ≤ 13 at hi
    have hi' : i < 9 := by omega
    rw [show lazyWeights 4 = [1, 2, 1, 2, 2, 3, 2, 2, 3, 2, 3, 3, 4] from rfl] at hc
    interval_cases i <;> simp [constraints] at hc

private theorem good_lw (n : ℕ) : ∀ k x, 1 ≤ k → Good (lazyWeights n) k x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k x hk
    by_cases hn : n ≤ 4
    · exact good_small n k x hn hk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have ha := four_le m (by omega)
    have hb := four_le (m + 1) (by omega)
    rw [lw3]
    apply good_map
    apply good_append (by simp only [List.length_append]; omega)
    · apply good_append ha
      · exact ih m (by omega) _ _ (by omega)
      · exact ih (m + 1) (by omega) _ _ (by omega)
      · exact boundary m (k + 1) (by omega) (by omega)
    · exact ih (m + 2) (by omega) _ _ (by omega)
    · rw [tail_append hb]
      exact boundary (m + 1) (k + 1) (by omega) (by omega)

-- The blocks of the digit-sum sequence, before adding the leading one.
private def Q (m : ℕ) : List ℕ := (List.range (m + 1)).flatMap lazyWeights

private theorem q_succ (m : ℕ) : Q (m + 1) = Q m ++ lazyWeights (m + 1) := by
  unfold Q
  rw [List.range_succ (n := m + 1), List.flatMap_append, List.flatMap_singleton]

private theorem q_length (m : ℕ) : m + 1 ≤ (Q m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [q_succ, List.length_append]
    have := lw_length (m + 1)
    omega

private theorem q_four (m : ℕ) (hm : 2 ≤ m) : 4 ≤ (Q m).length := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [q_succ, List.length_append]
  have := four_le (r + 1) hm
  omega

private theorem q_tail (m : ℕ) (hm : 2 ≤ m) : tail4 (Q m) = tail4 (lazyWeights m) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [q_succ, tail_append (four_le _ hm)]

private theorem q_prefix {m n : ℕ} (h : m ≤ n) : Q m <+: Q n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact List.prefix_rfl
  | succ n ih =>
    by_cases hn : m ≤ n
    · exact (ih hn).trans (by rw [q_succ]; exact List.prefix_append _ _)
    · obtain rfl : m = n + 1 := by omega
      exact List.prefix_rfl

private theorem good_q (m : ℕ) : Good (Q m) 1 1 := by
  induction m with
  | zero =>
    intro i hi
    change i + 5 ≤ 1 at hi
    omega
  | succ m ih =>
    by_cases hm : m ≤ 1
    · interval_cases m
      · intro i hi
        change i + 5 ≤ 3 at hi
        omega
      · intro i hi hit
        change i + 5 ≤ 7 at hi
        have hi' : i < 3 := by omega
        have hc := hits_constraints hit
        rw [show Q (1 + 1) = [0, 0, 1, 0, 1, 1, 2] from rfl] at hc
        interval_cases i <;> simp [constraints] at hc
    · rw [q_succ]
      apply good_append (q_four m (by omega)) ih (good_lw (m + 1) 1 _ le_rfl)
      rw [q_tail m (by omega)]
      exact boundary m 1 (by omega) le_rfl

private theorem digitSum_eq {i N : ℕ} (h : i + 1 ≤ N) :
    digitSum (i + 1) = 1 + ((Q N)[i]?).getD 0 := by
  have hq := q_length (i + 1)
  obtain ⟨l, hp⟩ := q_prefix h
  change ((0 :: (Q (i + 1)).map (1 + ·))[i + 1]?).getD 0 = _
  rw [← hp, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_append_left (by omega),
    List.getElem?_eq_getElem (by omega)]
  rfl

private theorem solve : NoFive := by
  intro n hn h
  have hl := q_length (n + 5)
  refine good_q (n + 5) (n - 1) (by omega) ?_
  intro j hj
  have hd := h j hj
  rw [show n + j = (n - 1 + j) + 1 by omega, digitSum_eq (N := n + 5) (by omega)] at hd
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop,
    show 1 + (n - 1) + j = n - 1 + j + 1 by omega]
  exact hd

end OMA.A352110

theorem OMA.solution : type_of% @OMA.S_oeis_a352110.main :=
  OMA.A352110.solve
