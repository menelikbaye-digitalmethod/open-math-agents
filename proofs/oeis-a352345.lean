import OMAStatements.S_oeis_a352345

namespace OMA.A352345

open S_oeis_a352345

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

private theorem ev2 (m : ℕ) : evenW (m + 2) =
    (oddW m).map (2 + ·) ++ (evenW (m + 1)).map (1 + ·) ++ (oddW (m + 1)).map (2 + ·) := rfl

private theorem od2 (m : ℕ) : oddW (m + 2) =
    (oddW m).map (2 + ·) ++ (evenW (m + 1)).map (1 + ·) ++ (evenW (m + 1)).map (2 + ·) := rfl

private theorem len_ge (n : ℕ) : n ≤ (oddW n).length ∧ n + 1 ≤ (evenW n).length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n, ih with
    | 0, _ => decide
    | 1, _ => decide
    | m + 2, ih =>
      have h1 := ih m (by omega)
      have h2 := ih (m + 1) (by omega)
      rw [ev2, od2]
      simp only [List.length_map, List.length_append]
      omega

private theorem four_le (m : ℕ) (hm : 2 ≤ m) :
    4 ≤ (oddW m).length ∧ 4 ≤ (evenW m).length := by
  by_cases h2 : m = 2
  · subst h2
    decide
  by_cases h3 : m = 3
  · subst h3
    decide
  have := len_ge m
  omega

private theorem tail_E (m : ℕ) (hm : 1 ≤ m) :
    tail4 (evenW (m + 2)) = (tail4 (oddW (m + 1))).map (2 + ·) := by
  have h : 4 ≤ ((oddW (m + 1)).map (2 + ·)).length := by
    simpa using (four_le (m + 1) (by omega)).1
  rw [ev2, tail_append h, tail_map]

private theorem tail_F (m : ℕ) (hm : 1 ≤ m) :
    tail4 (oddW (m + 2)) = (tail4 (evenW (m + 1))).map (2 + ·) := by
  have h : 4 ≤ ((evenW (m + 1)).map (2 + ·)).length := by
    simpa using (four_le (m + 1) (by omega)).2
  rw [od2, tail_append h, tail_map]

private theorem map_two (l : List ℕ) :
    (l.map (2 + ·)).map (2 + ·) = l.map (4 + ·) := by
  rw [List.map_map]
  congr 1
  funext v
  simp only [Function.comp_apply]
  omega

private theorem tail_EE (m : ℕ) (hm : 2 ≤ m) :
    tail4 (evenW (m + 2)) = (tail4 (evenW m)).map (4 + ·) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [tail_E _ (by omega), tail_F _ (by omega), map_two]

private theorem tail_FF (m : ℕ) (hm : 2 ≤ m) :
    tail4 (oddW (m + 2)) = (tail4 (oddW m)).map (4 + ·) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [tail_F _ (by omega), tail_E _ (by omega), map_two]

private theorem map_add (a b : ℕ) (l : List ℕ) :
    (l.map (a + ·)).map (b + ·) = l.map ((a + b) + ·) := by
  rw [List.map_map]
  congr 1
  funext v
  simp only [Function.comp_apply]
  omega

private theorem tail_iter (r t : ℕ) (hr : 2 ≤ r) :
    tail4 (evenW (r + 2 * t)) = (tail4 (evenW r)).map (4 * t + ·) ∧
    tail4 (oddW (r + 2 * t)) = (tail4 (oddW r)).map (4 * t + ·) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show r + 2 * (t + 1) = (r + 2 * t) + 2 by omega, tail_EE _ (by omega),
      tail_FF _ (by omega), ih.1, ih.2, map_add, map_add,
      show 4 * t + 4 = 4 * (t + 1) by omega]
    exact ⟨rfl, rfl⟩

private theorem head_E (m : ℕ) (hm : 2 ≤ m) :
    (evenW (m + 2)).take 4 = ((oddW m).take 4).map (2 + ·) := by
  have h : 4 ≤ ((oddW m).map (2 + ·)).length := by simpa using (four_le m hm).1
  rw [ev2, List.append_assoc, List.take_append_of_le_length h, List.map_take]

private theorem head_F (m : ℕ) (hm : 2 ≤ m) :
    (oddW (m + 2)).take 4 = ((oddW m).take 4).map (2 + ·) := by
  have h : 4 ≤ ((oddW m).map (2 + ·)).length := by simpa using (four_le m hm).1
  rw [od2, List.append_assoc, List.take_append_of_le_length h, List.map_take]

private theorem head_iter (r t : ℕ) (hr : 2 ≤ r) :
    (oddW (r + 2 * t)).take 4 = ((oddW r).take 4).map (2 * t + ·) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show r + 2 * (t + 1) = (r + 2 * t) + 2 by omega, head_F _ (by omega), ih, map_add,
      show 2 * t + 2 = 2 * (t + 1) by omega]

private theorem head_EF (m : ℕ) (hm : 2 ≤ m) : (evenW m).take 4 = (oddW m).take 4 := by
  by_cases h2 : m = 2
  · subst h2
    decide
  by_cases h3 : m = 3
  · subst h3
    decide
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  rw [head_E _ (by omega), head_F _ (by omega)]

private theorem shapes (m : ℕ) (hm : 2 ≤ m) : ∃ t,
    (m = 2 + 2 * t ∧ tail4 (evenW m) = [2, 2, 3, 4].map (4 * t + ·) ∧
      tail4 (oddW m) = [1, 2, 2, 3].map (4 * t + ·) ∧
      (oddW m).take 4 = [1, 2, 2, 3].map (2 * t + ·)) ∨
    (m = 3 + 2 * t ∧ tail4 (evenW m) = [3, 4, 4, 5].map (4 * t + ·) ∧
      tail4 (oddW m) = [4, 4, 5, 6].map (4 * t + ·) ∧
      (oddW m).take 4 = [2, 3, 4, 2].map (2 * t + ·)) := by
  obtain ⟨t, h | h⟩ : ∃ t, m = 2 + 2 * t ∨ m = 3 + 2 * t := ⟨(m - 2) / 2, by omega⟩
  · refine ⟨t, Or.inl ⟨h, ?_, ?_, ?_⟩⟩
    · rw [h, (tail_iter 2 t le_rfl).1]
      rfl
    · rw [h, (tail_iter 2 t le_rfl).2]
      rfl
    · rw [h, head_iter 2 t le_rfl]
      rfl
  · refine ⟨t, Or.inr ⟨h, ?_, ?_, ?_⟩⟩
    · rw [h, (tail_iter 3 t (by norm_num)).1]
      rfl
    · rw [h, (tail_iter 3 t (by norm_num)).2]
      rfl
    · rw [h, head_iter 3 t (by norm_num)]
      rfl

-- Odd block of width m, then even block of width m + 1.
private theorem boundary1 (m k : ℕ) (hm : 2 ≤ m) :
    Boundary (tail4 ((oddW m).map (2 + ·))) (((evenW (m + 1)).map (1 + ·)).take 4) k := by
  rw [tail_map, ← List.map_take, head_EF (m + 1) (by omega)]
  obtain ⟨t, ⟨h, -, h2, -⟩ | ⟨h, -, h2, -⟩⟩ := shapes m hm
  · obtain ⟨t', ⟨h', -, -, h3⟩ | ⟨h', -, -, h3⟩⟩ := shapes (m + 1) (by omega)
    · omega
    · rw [h2, h3]
      have ht : t' = t := by omega
      intro j hj x hit
      have hc := hits_constraints hit
      interval_cases j <;> simp [constraints] at hc <;> omega
  · obtain ⟨t', ⟨h', -, -, h3⟩ | ⟨h', -, -, h3⟩⟩ := shapes (m + 1) (by omega)
    · rw [h2, h3]
      have ht : t' = t + 1 := by omega
      intro j hj x hit
      have hc := hits_constraints hit
      interval_cases j <;> simp [constraints] at hc <;> omega
    · omega

-- Even block of width m, then odd block of width m.
private theorem boundary2 (m k : ℕ) (hm : 2 ≤ m) :
    Boundary (tail4 ((evenW m).map (1 + ·))) (((oddW m).map (2 + ·)).take 4) k := by
  rw [tail_map, ← List.map_take]
  obtain ⟨t, ⟨h, h1, -, h3⟩ | ⟨h, h1, -, h3⟩⟩ := shapes m hm
  all_goals
    rw [h1, h3]
    intro j hj x hit
    have hc := hits_constraints hit
    interval_cases j <;> simp [constraints] at hc <;> omega

-- Even block of width m, then the same block shifted by two.
private theorem boundary3 (m k : ℕ) (hm : 2 ≤ m) :
    Boundary (tail4 ((evenW m).map (1 + ·))) (((evenW m).map (2 + ·)).take 4) k := by
  rw [tail_map, ← List.map_take, head_EF _ hm]
  obtain ⟨t, ⟨h, h1, -, h3⟩ | ⟨h, h1, -, h3⟩⟩ := shapes m hm
  all_goals
    rw [h1, h3]
    intro j hj x hit
    have hc := hits_constraints hit
    interval_cases j <;> simp [constraints] at hc <;> omega

private theorem good_small (n k x : ℕ) (hn : n ≤ 3) (hk : 1 ≤ k) :
    Good (evenW n) k x ∧ Good (oddW n) k x := by
  constructor
  all_goals
    intro i hi hit
    have hc := hits_constraints hit
    interval_cases n
  · change i + 5 ≤ 1 at hi
    omega
  · change i + 5 ≤ 2 at hi
    omega
  · change i + 5 ≤ 5 at hi
    have hi' : i = 0 := by omega
    subst hi'
    rw [show evenW 2 = [1, 2, 2, 3, 4] from rfl] at hc
    simp [constraints] at hc
  · change i + 5 ≤ 12 at hi
    have hi' : i < 8 := by omega
    rw [show evenW 3 = [2, 3, 4, 2, 3, 3, 4, 5, 3, 4, 4, 5] from rfl] at hc
    interval_cases i <;> simp [constraints] at hc <;> omega
  · change i + 5 ≤ 0 at hi
    omega
  · change i + 5 ≤ 3 at hi
    omega
  · change i + 5 ≤ 4 at hi
    omega
  · change i + 5 ≤ 13 at hi
    have hi' : i < 9 := by omega
    rw [show oddW 3 = [2, 3, 4, 2, 3, 3, 4, 5, 3, 4, 4, 5, 6] from rfl] at hc
    interval_cases i <;> simp [constraints] at hc <;> omega

private theorem good_ew (n : ℕ) : ∀ k x, 1 ≤ k → Good (evenW n) k x ∧ Good (oddW n) k x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k x hk
    by_cases hn : n ≤ 3
    · exact good_small n k x hn hk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have ha := four_le m (by omega)
    have hb := four_le (m + 1) (by omega)
    have hlen : 4 ≤ ((oddW m).map (2 + ·) ++ (evenW (m + 1)).map (1 + ·)).length := by
      simp only [List.length_append, List.length_map]
      omega
    have hA : Good ((oddW m).map (2 + ·) ++ (evenW (m + 1)).map (1 + ·)) k x := by
      apply good_append (by simpa using ha.1)
      · exact good_map (ih m (by omega) _ _ (by omega)).2
      · exact good_map (ih (m + 1) (by omega) _ _ (by omega)).1
      · exact boundary1 m k (by omega)
    have hB : 4 ≤ ((evenW (m + 1)).map (1 + ·)).length := by simpa using hb.2
    constructor
    · rw [ev2]
      apply good_append hlen hA
      · exact good_map (ih (m + 1) (by omega) _ _ (by omega)).2
      · rw [tail_append hB]
        exact boundary2 (m + 1) k (by omega)
    · rw [od2]
      apply good_append hlen hA
      · exact good_map (ih (m + 1) (by omega) _ _ (by omega)).1
      · rw [tail_append hB]
        exact boundary3 (m + 1) k (by omega)

private theorem good_block (m x : ℕ) : Good (block m) 0 x := by
  by_cases hm : 2 ≤ m
  · have h : 4 ≤ ((evenW m).map (1 + ·)).length := by simpa using (four_le m hm).2
    unfold block
    apply good_append h
    · exact good_map (good_ew m 1 _ le_rfl).1
    · exact good_map (good_ew m 2 _ (by norm_num)).2
    · exact boundary2 m 0 hm
  · intro i hi
    have hm' : m < 2 := by omega
    interval_cases m
    · change i + 5 ≤ 1 at hi
      omega
    · change i + 5 ≤ 5 at hi
      have hi' : i = 0 := by omega
      subst hi'
      intro hit
      have hc := hits_constraints hit
      rw [show (List.drop 0 (block 1)).take 5 = [1, 2, 2, 3, 4] from rfl] at hc
      simp [constraints] at hc

-- The blocks of the digit-sum sequence after the leading zero.
private def Q (m : ℕ) : List ℕ := (List.range (m + 1)).flatMap block

private theorem q_succ (m : ℕ) : Q (m + 1) = Q m ++ block (m + 1) := by
  unfold Q
  rw [List.range_succ (n := m + 1), List.flatMap_append, List.flatMap_singleton]

private theorem block_length (m : ℕ) : 1 ≤ (block m).length := by
  have := (len_ge m).2
  simp only [block, List.length_append, List.length_map]
  omega

private theorem q_length (m : ℕ) : m + 1 ≤ (Q m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [q_succ, List.length_append]
    have := block_length (m + 1)
    omega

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

private theorem block_four (m : ℕ) (hm : 2 ≤ m) : 4 ≤ (block m).length := by
  have := (four_le m hm).2
  simp only [block, List.length_append, List.length_map]
  omega

private theorem tail_block (m : ℕ) (hm : 2 ≤ m) :
    tail4 (block m) = tail4 ((oddW m).map (2 + ·)) := by
  have h : 4 ≤ ((oddW m).map (2 + ·)).length := by simpa using (four_le m hm).1
  unfold block
  rw [tail_append h]

private theorem head_block (m : ℕ) (hm : 2 ≤ m) :
    (block m).take 4 = ((evenW m).map (1 + ·)).take 4 := by
  have h : 4 ≤ ((evenW m).map (1 + ·)).length := by simpa using (four_le m hm).2
  unfold block
  rw [List.take_append_of_le_length h]

private theorem q_tail (m : ℕ) (hm : 2 ≤ m) : tail4 (Q m) = tail4 (block m) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [q_succ, tail_append (block_four _ hm)]

private theorem q_four (m : ℕ) (hm : 2 ≤ m) : 4 ≤ (Q m).length := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [q_succ, List.length_append]
  have := block_four _ hm
  omega

private theorem good_q (m : ℕ) : Good (Q m) 0 1 := by
  induction m with
  | zero =>
    intro i hi
    change i + 5 ≤ 1 at hi
    omega
  | succ m ih =>
    by_cases hm : m ≤ 1
    · intro i hi hit
      have hc := hits_constraints hit
      interval_cases m
      · change i + 5 ≤ 6 at hi
        have hi' : i < 2 := by omega
        rw [show Q (0 + 1) = [1, 1, 2, 2, 3, 4] from rfl] at hc
        interval_cases i <;> simp [constraints] at hc
      · change i + 5 ≤ 15 at hi
        have hi' : i < 11 := by omega
        rw [show Q (1 + 1) = [1, 1, 2, 2, 3, 4, 2, 3, 3, 4, 5, 3, 4, 4, 5] from rfl] at hc
        interval_cases i <;> simp [constraints] at hc
    · have hm2 : 2 ≤ m := by omega
      rw [q_succ]
      refine good_append (q_four m hm2) ih (good_block _ _) ?_
      rw [q_tail m hm2, tail_block m hm2, head_block (m + 1) (by omega)]
      exact boundary1 m 0 hm2

private theorem digitSum_eq {i N : ℕ} (h : i + 1 ≤ N) :
    digitSum (i + 1) = ((Q N)[i]?).getD 0 := by
  have hq := q_length (i + 1)
  obtain ⟨l, hp⟩ := q_prefix h
  change ((0 :: Q (i + 1))[i + 1]?).getD 0 = _
  rw [← hp, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]

private theorem solve : NoFive := by
  intro n hn h
  have hl := q_length (n + 5)
  refine good_q (n + 5) (n - 1) (by omega) ?_
  intro j hj
  have hd := h j hj
  rw [show n + j = (n - 1 + j) + 1 by omega, digitSum_eq (N := n + 5) (by omega)] at hd
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop, Nat.zero_add,
    show 1 + (n - 1) + j = n - 1 + j + 1 by omega]
  exact hd

end OMA.A352345

theorem OMA.solution : type_of% @OMA.S_oeis_a352345.main :=
  OMA.A352345.solve

