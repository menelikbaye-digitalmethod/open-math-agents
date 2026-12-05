import OMAStatements.S_oeis_a352092

namespace OMA.A352092

open S_oeis_a352092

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

private theorem rep_prefix (n : ℕ) : repWeights n <+: repWeights (n + 1) := by
  cases n with
  | zero => exact ⟨[1], rfl⟩
  | succ n =>
    cases n with
    | zero => exact ⟨[1, 2], rfl⟩
    | succ n =>
      change repWeights (n + 2) <+: repWeights (n + 3)
      rw [repWeights, List.append_assoc]
      exact List.prefix_append _ _

private theorem rep_prefix_of_le {m n : ℕ} (h : m ≤ n) : repWeights m <+: repWeights n := by
  induction n with
  | zero => have : m = 0 := by omega
            subst m
            exact List.prefix_rfl
  | succ n ih =>
    by_cases hn : m ≤ n
    · exact (ih hn).trans (rep_prefix n)
    · have : m = n + 1 := by omega
      subst m
      exact List.prefix_rfl

private theorem rep_length (n : ℕ) : n + 1 ≤ (repWeights n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        have hp := (rep_prefix_of_le (Nat.zero_le n)).length_le
        change 1 ≤ (repWeights n).length at hp
        change n + 2 + 1 ≤ (repWeights (n + 2)).length at ih
        change n + 3 + 1 ≤ (repWeights (n + 3)).length
        rw [repWeights]
        simp only [List.length_append, List.length_map]
        omega

private theorem first4 {n : ℕ} (h : 2 ≤ n) : (repWeights n).take 4 = [0, 1, 1, 2] := by
  obtain ⟨l, hl⟩ := rep_prefix_of_le h
  rw [← hl, List.take_append_of_le_length (by decide)]
  rfl

private theorem tail_append {a b : List ℕ} (h : 4 ≤ b.length) :
    tail4 (a ++ b) = tail4 b := by
  unfold tail4
  rw [List.length_append, show a.length + b.length - 4 = a.length + (b.length - 4) by omega,
    ← List.drop_drop, List.drop_append_length]

private theorem tail_map (t : ℕ) (a : List ℕ) :
    tail4 (a.map (t + ·)) = (tail4 a).map (t + ·) := by
  simp only [tail4, List.length_map, List.map_drop]

-- The last block supplies the last four entries and adds two ones.
private theorem tail_step (n : ℕ) (hn : 3 ≤ n) :
    tail4 (repWeights (n + 3)) = (tail4 (repWeights n)).map (2 + ·) := by
  rw [repWeights, tail_append, tail_map]
  simpa using (show 4 ≤ (repWeights n).length from by have := rep_length n; omega)

private theorem tail_iter (n t : ℕ) (hn : 3 ≤ n) :
    tail4 (repWeights (n + 3 * t)) = (tail4 (repWeights n)).map (2 * t + ·) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n + 3 * (t + 1) = (n + 3 * t) + 3 by omega,
      tail_step _ (by omega), ih, List.map_map]
    congr 1
    funext v
    simp only [Function.comp_apply]
    omega

private theorem good_prefix {a b : List ℕ} {k x : ℕ} (h : a <+: b)
    (g : Good b k x) : Good a k x := by
  obtain ⟨c, rfl⟩ := h
  intro i hi
  have hg := g i (by simp; omega)
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)] at hg
  exact hg

-- Width six contains all smaller widths as prefixes. Only an unshifted block
-- needs its absolute index fixed to zero.
private theorem good_six (k x : ℕ) (hx : k = 0 → x = 0) :
    Good (repWeights 6) k x := by
  intro i hi hit
  have hc := hits_constraints hit
  have hi' : i < 40 := by
    change i + 5 ≤ 44 at hi
    omega
  interval_cases i <;> simp [repWeights, constraints] at hc <;> omega

-- At each join, the suffix has three possible shapes with a common even shift.
-- The prefix is fixed. A crossing window uses between one and four suffix entries.
private theorem boundary_first (m k : ℕ) (hm : 4 ≤ m) :
    Boundary (tail4 (repWeights (m + 2))) (((repWeights (m + 1)).map (1 + ·)).take 4) k := by
  rw [← List.map_take, first4 (by omega)]
  let t := (m - 4) / 3
  have h : m = 4 + 3 * t ∨ m = 5 + 3 * t ∨ m = 6 + 3 * t := by dsimp [t]; omega
  rcases h with h | h | h
  all_goals
    rw [show m + 2 = (m - 4 - 3 * t + 6) + 3 * t by omega, tail_iter _ _ (by omega)]
    first
    | rw [show m - 4 - 3 * t + 6 = 6 by omega]
    | rw [show m - 4 - 3 * t + 6 = 7 by omega]
    | rw [show m - 4 - 3 * t + 6 = 8 by omega]
    intro j hj x hit
    have hc := hits_constraints hit
    interval_cases j <;> simp [tail4, repWeights, constraints] at hc <;> omega

private theorem boundary_second (m k : ℕ) (hm : 4 ≤ m) :
    Boundary (tail4 ((repWeights (m + 1)).map (1 + ·)))
      (((repWeights m).map (2 + ·)).take 4) k := by
  rw [tail_map, ← List.map_take, first4 (by omega)]
  let t := (m - 4) / 3
  have h : m = 4 + 3 * t ∨ m = 5 + 3 * t ∨ m = 6 + 3 * t := by dsimp [t]; omega
  rcases h with h | h | h
  all_goals
    rw [show m + 1 = (m - 4 - 3 * t + 5) + 3 * t by omega, tail_iter _ _ (by omega)]
    first
    | rw [show m - 4 - 3 * t + 5 = 5 by omega]
    | rw [show m - 4 - 3 * t + 5 = 6 by omega]
    | rw [show m - 4 - 3 * t + 5 = 7 by omega]
    intro j hj x hit
    have hc := hits_constraints hit
    interval_cases j <;> simp [tail4, repWeights, constraints] at hc <;> omega

private theorem good_rep (n : ℕ) : ∀ k x, (k = 0 → x = 0) → Good (repWeights n) k x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k x hx
    by_cases hn : n ≤ 6
    · exact good_prefix (rep_prefix_of_le hn) (good_six k x hx)
    let m := n - 3
    have hm : 4 ≤ m := by dsimp [m]; omega
    have he : n = m + 3 := by dsimp [m]; omega
    have ha : 4 ≤ (repWeights (m + 2)).length := by
      have := rep_length (m + 2)
      omega
    have hb : 4 ≤ ((repWeights (m + 1)).map (1 + ·)).length := by
      simp only [List.length_map]
      have := rep_length (m + 1)
      omega
    rw [he, repWeights]
    apply good_append (by simp only [List.length_append]; omega)
    · apply good_append ha
      · exact ih (m + 2) (by omega) k x hx
      · exact good_map (ih (m + 1) (by omega) (k + 1) _ (by omega))
      · exact boundary_first m k hm
    · exact good_map (ih m (by omega) (k + 2) _ (by omega))
    · rw [tail_append hb]
      exact boundary_second m k hm

private theorem solve : NoFive := by
  intro n _ h
  have hl := rep_length (n + 5)
  refine good_rep (n + 5) 0 0 (by simp) n (by omega) ?_
  intro j hj
  have hn : n + j < (repWeights (n + 5)).length := by omega
  obtain ⟨l, hp⟩ := rep_prefix_of_le (show n + 5 ≤ n + j + 5 by omega)
  have hd := h j hj
  unfold digitSum at hd
  rw [← hp, List.getElem?_append_left hn] at hd
  simpa only [Nat.zero_add, List.getElem?_take_of_lt hj, List.getElem?_drop] using hd

end OMA.A352092

theorem OMA.solution : type_of% @OMA.S_oeis_a352092.main :=
  OMA.A352092.solve
