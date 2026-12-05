import OMAStatements.S_oeis_a358386

/-!
The seven frequencies indexed by 1 through 7 eventually exceed 41 and strictly
increase. A larger label can receive at most one copy from each of those seven
frequencies. The invariant bounds the number of copies already received by the
number of frequencies that have strictly passed that label.
-/

namespace OMA.A358386Proof

open OMA.S_oeis_a358386

private def core : Finset ℕ := Finset.Icc 1 7

private def witness : ℕ → ℕ
  | 1 => 19
  | 2 => 29
  | 3 => 15
  | 4 => 9
  | 5 => 16
  | 6 => 11
  | 7 => 8
  | _ => 0

private lemma witness_bounds (j : ℕ) (hj : j ∈ core) :
    8 ≤ witness j ∧ witness j < 42 := by
  simp only [core, Finset.mem_Icc] at hj
  obtain ⟨hlo, hhi⟩ := hj
  interval_cases j <;> decide

private def passed (l : List ℕ) (x : ℕ) : Finset ℕ := core.filter fun j => x < l.count j

private structure Stable (l : List ℕ) : Prop where
  zero : 0 ∉ l
  missing : 41 ∉ l
  large : ∀ j ∈ core, 42 ≤ l.count j
  witnesses : ∀ j ∈ core, l.count (witness j) = j
  middle : ∀ x, 8 ≤ x → x < 42 → l.count x ≤ 7
  high : ∀ x, 42 ≤ x → l.count x ≤ (passed l x).card

private def labels (l : List ℕ) : List ℕ := l.dedup.insertionSort (· ≤ ·)

private def emissions (l : List ℕ) : List ℕ := (labels l).map fun j => l.count j

private def next (l : List ℕ) : List ℕ := l ++ emissions l

private lemma mem_labels {l : List ℕ} {x : ℕ} : x ∈ labels l ↔ x ∈ l := by
  simp [labels]

private lemma labels_nodup (l : List ℕ) : (labels l).Nodup :=
  (List.perm_insertionSort (· ≤ ·) l.dedup).nodup_iff.mpr (List.nodup_dedup l)

/- The list order does not affect the frequency updates. For the finite replay,
   store only the positive frequencies, paired with their labels. -/

private abbrev Table := List (ℕ × ℕ)

private def frequency (p : Table) (x : ℕ) : ℕ := (p.lookup x).getD 0

private def tableOf (l : List ℕ) : Table := (labels l).map fun x => (x, l.count x)

private lemma eraseDups_loop_nodup (xs acc : List ℕ) (h : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih _ h
    · apply ih
      simp_all [List.nodup_cons, beq_iff_eq]
      grind

private lemma eraseDups_nodup (xs : List ℕ) : xs.eraseDups.Nodup :=
  eraseDups_loop_nodup xs [] List.nodup_nil

private def advance (p : Table) : Table :=
  let values := p.map Prod.snd
  ((p.map Prod.fst ++ values).eraseDups).map fun x => (x, frequency p x + values.count x)

private lemma table_frequency {p : Table} {l : List ℕ} (h : p.Perm (tableOf l)) (x : ℕ) :
    frequency p x = l.count x := by
  unfold frequency
  cases he : p.lookup x with
  | none =>
    apply (List.count_eq_zero.mpr ?_).symm
    intro hx
    have hm : (x, l.count x) ∈ p := h.mem_iff.mpr
      (List.mem_map.mpr ⟨x, mem_labels.mpr hx, rfl⟩)
    simpa using (List.lookup_eq_none_iff.mp he) (x, l.count x) hm
  | some c =>
    obtain ⟨a, b, hp, _⟩ := List.lookup_eq_some_iff.mp he
    have hm : (x, c) ∈ tableOf l := h.mem_iff.mp (by rw [hp]; simp)
    obtain ⟨j, _, eq⟩ := List.mem_map.mp hm
    cases eq
    rfl

private lemma advance_correct {p : Table} {l : List ℕ} (h : p.Perm (tableOf l)) :
    (advance p).Perm (tableOf (next l)) := by
  have hkeys : (p.map Prod.fst).Perm (labels l) := by
    simpa [tableOf, List.map_map, Function.comp_def] using h.map Prod.fst
  have hvalues : (p.map Prod.snd).Perm (emissions l) := by
    simpa [tableOf, List.map_map, Function.comp_def, emissions] using h.map Prod.snd
  have hlabels : ((p.map Prod.fst ++ p.map Prod.snd).eraseDups).Perm (labels (next l)) := by
    apply (List.perm_ext_iff_of_nodup (eraseDups_nodup _) (labels_nodup _)).mpr
    intro x
    simp only [List.mem_eraseDups, List.mem_append, mem_labels, next]
    rw [hkeys.mem_iff, hvalues.mem_iff, mem_labels]
  have hcount (x : ℕ) : frequency p x + (p.map Prod.snd).count x = (next l).count x := by
    rw [table_frequency h, hvalues.count_eq x, next, List.count_append]
  simpa only [advance, tableOf, hcount] using hlabels.map (fun x => (x, (next l).count x))

private def tablePassed (p : Table) (x : ℕ) : Finset ℕ :=
  core.filter fun j => x < frequency p j

private def prefixCheck (p : Table) : Bool :=
  decide (frequency p 0 = 0 ∧ frequency p 41 = 0) &&
    ((List.range' 1 7).all fun j => decide (42 ≤ frequency p j ∧ frequency p (witness j) = j)) &&
    ((p.map Prod.fst).all fun x =>
      if 42 ≤ x then decide (frequency p x ≤ (tablePassed p x).card)
      else if 8 ≤ x then decide (frequency p x ≤ 7) else true)

private lemma mem_core_range {j : ℕ} (hj : j ∈ core) : j ∈ List.range' 1 7 := by
  simp only [core, Finset.mem_Icc] at hj
  exact List.mem_range'.2 ⟨j - 1, by omega, by omega⟩

private lemma stable_of_check {p : Table} {l : List ℕ}
    (hp : p.Perm (tableOf l)) (h : prefixCheck p = true) : Stable l := by
  have hkeys : (p.map Prod.fst).Perm (labels l) := by
    simpa [tableOf, List.map_map, Function.comp_def] using hp.map Prod.fst
  simp only [prefixCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    tablePassed, table_frequency hp] at h
  obtain ⟨⟨⟨hzero, hmissing⟩, hcore⟩, hcounts⟩ := h
  refine ⟨List.count_eq_zero.mp hzero, List.count_eq_zero.mp hmissing,
    fun j hj => (hcore j (mem_core_range hj)).1,
    fun j hj => (hcore j (mem_core_range hj)).2, ?_, ?_⟩
  · intro x hlo hhi
    by_cases hx : x ∈ l
    · have hk := hkeys.mem_iff.mpr (mem_labels.mpr hx)
      simpa [hlo, not_le.mpr hhi] using hcounts x hk
    · simp [List.count_eq_zero.mpr hx]
  · intro x hx
    by_cases hm : x ∈ l
    · have hk := hkeys.mem_iff.mpr (mem_labels.mpr hm)
      simpa [hx, passed] using hcounts x hk
    · simp [List.count_eq_zero.mpr hm]

private lemma outside_count {l : List ℕ} (s : Stable l) {j : ℕ} (hj : j ∉ core) :
    l.count j ≤ 7 := by
  by_cases hz : j = 0
  · subst j
    simp [List.count_eq_zero.mpr s.zero]
  have hlo : 8 ≤ j := by simp only [core, Finset.mem_Icc] at hj; omega
  by_cases hh : 42 ≤ j
  · calc
      l.count j ≤ (passed l j).card := s.high j hh
      _ ≤ core.card := Finset.card_filter_le _ _
      _ = 7 := by decide
  · exact s.middle j hlo (by omega)

private lemma emissions_gap {l : List ℕ} (s : Stable l) {x : ℕ} (hlo : 8 ≤ x) (hhi : x < 42) :
    x ∉ emissions l := by
  intro hm
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
  by_cases hj : j ∈ core
  · exact (not_le.mpr hhi) (s.large j hj)
  · have := outside_count s hj
    omega

private lemma emissions_count {l : List ℕ} (s : Stable l) {x : ℕ} (hx : 8 ≤ x) :
    (emissions l).count x = (core.filter fun j => l.count j = x).card := by
  let hit : ℕ → Bool := fun j => l.count j == x
  have hf : ((labels l).filter hit).toFinset = core.filter (fun j => l.count j = x) := by
    ext j
    simp only [List.toFinset_filter, Finset.mem_filter, List.mem_toFinset, mem_labels,
      hit, beq_iff_eq]
    constructor
    · rintro ⟨_, he⟩
      refine ⟨?_, he⟩
      by_contra hj
      have hb := outside_count s hj
      omega
    · rintro ⟨_, rfl⟩
      exact ⟨List.count_pos_iff.mp (by omega), rfl⟩
  change ((labels l).map _).count x = _
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  change ((labels l).filter hit).length = _
  rw [← List.toFinset_card_of_nodup ((labels_nodup l).filter hit)]
  exact congrArg Finset.card hf

private lemma next_stable {l : List ℕ} (s : Stable l) : Stable (next l) := by
  have unchanged (x : ℕ) (hlo : 8 ≤ x) (hhi : x < 42) : (next l).count x = l.count x := by
    rw [next, List.count_append, List.count_eq_zero.mpr (emissions_gap s hlo hhi), add_zero]
  have grows (j : ℕ) (hj : j ∈ core) : l.count j < (next l).count j := by
    have hjp : 0 < j := by simp only [core, Finset.mem_Icc] at hj; omega
    have hw := s.witnesses j hj
    have hm : witness j ∈ labels l := by
      rw [mem_labels, ← List.count_pos_iff, hw]
      exact hjp
    have he : j ∈ emissions l := List.mem_map.mpr ⟨witness j, hm, hw⟩
    rw [next, List.count_append]
    exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr he)
  constructor
  · simp only [next, List.mem_append, not_or]
    refine ⟨s.zero, ?_⟩
    rintro hm
    obtain ⟨j, hj, hz⟩ := List.mem_map.mp hm
    exact List.count_eq_zero.mp hz (mem_labels.mp hj)
  · simp only [next, List.mem_append, not_or]
    exact ⟨s.missing, emissions_gap s (by decide) (by decide)⟩
  · intro j hj
    exact (s.large j hj).trans (grows j hj).le
  · intro j hj
    rw [unchanged _ (witness_bounds j hj).1 (witness_bounds j hj).2]
    exact s.witnesses j hj
  · intro x hlo hhi
    rw [unchanged x hlo hhi]
    exact s.middle x hlo hhi
  · intro x hx
    let hits := core.filter fun j => l.count j = x
    have hd : Disjoint (passed l x) hits := by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      have hlt := (Finset.mem_filter.mp hj).2
      have he := (Finset.mem_filter.mp hk).2
      omega
    have hu : passed l x ∪ hits ⊆ passed (next l) x := by
      intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · obtain ⟨hj, hlt⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hj, hlt.trans (grows j hj)⟩
      · obtain ⟨hj, he⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨hj, he ▸ grows j hj⟩
    calc
      (next l).count x = l.count x + hits.card := by
        rw [next, List.count_append, emissions_count s (by omega)]
      _ ≤ (passed l x).card + hits.card := Nat.add_le_add_right (s.high x hx) _
      _ = (passed l x ∪ hits).card := (Finset.card_union_of_disjoint hd).symm
      _ ≤ (passed (next l) x).card := Finset.card_le_card hu

private lemma stage_sublist {m n : ℕ} (h : m ≤ n) : (stage m).Sublist (stage n) := by
  induction n, h using Nat.le_induction with
  | base => exact List.Sublist.refl _
  | succ n _ ih => exact ih.trans (List.sublist_append_left _ _)

/- The following tables give the positive frequencies for stages 0 through 46.
   Each update and the final invariant are checked by kernel reduction. -/

private lemma replay_step {n : ℕ} {p q : Table} (hp : p.Perm (tableOf (stage n)))
    (h : advance p = q) : q.Perm (tableOf (stage (n + 1))) := by
  rw [← h]
  exact advance_correct hp

private def snapshot0 : Table :=
  [(1, 1)]

private lemma replay0 : snapshot0.Perm (tableOf (stage 0)) := List.Perm.refl _

private def snapshot1 : Table :=
  [(1, 2)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay1 : snapshot1.Perm (tableOf (stage 1)) :=
  replay_step replay0 (by decide +kernel)

private def snapshot2 : Table :=
  [(1, 2), (2, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay2 : snapshot2.Perm (tableOf (stage 2)) :=
  replay_step replay1 (by decide +kernel)

private def snapshot3 : Table :=
  [(1, 3), (2, 2)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay3 : snapshot3.Perm (tableOf (stage 3)) :=
  replay_step replay2 (by decide +kernel)

private def snapshot4 : Table :=
  [(1, 3), (2, 3), (3, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay4 : snapshot4.Perm (tableOf (stage 4)) :=
  replay_step replay3 (by decide +kernel)

private def snapshot5 : Table :=
  [(1, 4), (2, 3), (3, 3)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay5 : snapshot5.Perm (tableOf (stage 5)) :=
  replay_step replay4 (by decide +kernel)

private def snapshot6 : Table :=
  [(1, 4), (2, 3), (3, 5), (4, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay6 : snapshot6.Perm (tableOf (stage 6)) :=
  replay_step replay5 (by decide +kernel)

private def snapshot7 : Table :=
  [(1, 5), (2, 3), (3, 6), (4, 2), (5, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay7 : snapshot7.Perm (tableOf (stage 7)) :=
  replay_step replay6 (by decide +kernel)

private def snapshot8 : Table :=
  [(1, 6), (2, 4), (3, 7), (4, 2), (5, 2), (6, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay8 : snapshot8.Perm (tableOf (stage 8)) :=
  replay_step replay7 (by decide +kernel)

private def snapshot9 : Table :=
  [(1, 7), (2, 6), (3, 7), (4, 3), (5, 2), (6, 2), (7, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay9 : snapshot9.Perm (tableOf (stage 9)) :=
  replay_step replay8 (by decide +kernel)

private def snapshot10 : Table :=
  [(1, 8), (2, 8), (3, 8), (4, 3), (5, 2), (6, 3), (7, 3)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay10 : snapshot10.Perm (tableOf (stage 10)) :=
  replay_step replay9 (by decide +kernel)

private def snapshot11 : Table :=
  [(1, 8), (2, 9), (3, 11), (4, 3), (5, 2), (6, 3), (7, 3), (8, 3)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay11 : snapshot11.Perm (tableOf (stage 11)) :=
  replay_step replay10 (by decide +kernel)

private def snapshot12 : Table :=
  [(1, 8), (2, 10), (3, 15), (4, 3), (5, 2), (6, 3), (7, 3), (8, 4), (9, 1), (11, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay12 : snapshot12.Perm (tableOf (stage 12)) :=
  replay_step replay11 (by decide +kernel)

private def snapshot13 : Table :=
  [(1, 10), (2, 11), (3, 18), (4, 4), (5, 2), (6, 3), (7, 3), (8, 5), (9, 1), (11, 1),
   (10, 1), (15, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay13 : snapshot13.Perm (tableOf (stage 13)) :=
  replay_step replay12 (by decide +kernel)

private def snapshot14 : Table :=
  [(1, 14), (2, 12), (3, 20), (4, 5), (5, 3), (6, 3), (7, 3), (8, 5), (9, 1), (11, 2),
   (10, 2), (15, 1), (18, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay14 : snapshot14.Perm (tableOf (stage 14)) :=
  replay_step replay13 (by decide +kernel)

private def snapshot15 : Table :=
  [(1, 17), (2, 14), (3, 23), (4, 5), (5, 5), (6, 3), (7, 3), (8, 5), (9, 1), (11, 2),
   (10, 2), (15, 1), (18, 1), (14, 1), (12, 1), (20, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay15 : snapshot15.Perm (tableOf (stage 15)) :=
  replay_step replay14 (by decide +kernel)

private def snapshot16 : Table :=
  [(1, 23), (2, 16), (3, 25), (4, 5), (5, 8), (6, 3), (7, 3), (8, 5), (9, 1), (11, 2),
   (10, 2), (15, 1), (18, 1), (14, 2), (12, 1), (20, 1), (17, 1), (23, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay16 : snapshot16.Perm (tableOf (stage 16)) :=
  replay_step replay15 (by decide +kernel)

private def snapshot17 : Table :=
  [(1, 30), (2, 19), (3, 27), (4, 5), (5, 10), (6, 3), (7, 3), (8, 6), (9, 1), (11, 2),
   (10, 2), (15, 1), (18, 1), (14, 2), (12, 1), (20, 1), (17, 1), (23, 2), (16, 1), (25, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay17 : snapshot17.Perm (tableOf (stage 17)) :=
  replay_step replay16 (by decide +kernel)

private def snapshot18 : Table :=
  [(1, 38), (2, 23), (3, 29), (4, 5), (5, 11), (6, 4), (7, 3), (8, 6), (9, 1), (11, 2),
   (10, 3), (15, 1), (18, 1), (14, 2), (12, 1), (20, 1), (17, 1), (23, 2), (16, 1), (25, 1),
   (30, 1), (19, 1), (27, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay18 : snapshot18.Perm (tableOf (stage 18)) :=
  replay_step replay17 (by decide +kernel)

private def snapshot19 : Table :=
  [(1, 49), (2, 26), (3, 31), (4, 6), (5, 12), (6, 5), (7, 3), (8, 6), (9, 1), (11, 3),
   (10, 3), (15, 1), (18, 1), (14, 2), (12, 1), (20, 1), (17, 1), (23, 3), (16, 1), (25, 1),
   (30, 1), (19, 1), (27, 1), (38, 1), (29, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay19 : snapshot19.Perm (tableOf (stage 19)) :=
  replay_step replay18 (by decide +kernel)

private def snapshot20 : Table :=
  [(1, 62), (2, 27), (3, 35), (4, 6), (5, 13), (6, 7), (7, 3), (8, 6), (9, 1), (11, 3),
   (10, 3), (15, 1), (18, 1), (14, 2), (12, 2), (20, 1), (17, 1), (23, 3), (16, 1), (25, 1),
   (30, 1), (19, 1), (27, 1), (38, 1), (29, 1), (49, 1), (26, 1), (31, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay20 : snapshot20.Perm (tableOf (stage 20)) :=
  replay_step replay19 (by decide +kernel)

private def snapshot21 : Table :=
  [(1, 77), (2, 29), (3, 39), (4, 6), (5, 13), (6, 9), (7, 4), (8, 6), (9, 1), (11, 3),
   (10, 3), (15, 1), (18, 1), (14, 2), (12, 2), (20, 1), (17, 1), (23, 3), (16, 1), (25, 1),
   (30, 1), (19, 1), (27, 2), (38, 1), (29, 1), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay21 : snapshot21.Perm (tableOf (stage 21)) :=
  replay_step replay20 (by decide +kernel)

private def snapshot22 : Table :=
  [(1, 94), (2, 32), (3, 42), (4, 7), (5, 13), (6, 11), (7, 4), (8, 6), (9, 2), (11, 3),
   (10, 3), (15, 1), (18, 1), (14, 2), (12, 2), (20, 1), (17, 1), (23, 3), (16, 1), (25, 1),
   (30, 1), (19, 1), (27, 2), (38, 1), (29, 2), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 2), (77, 1), (39, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay22 : snapshot22.Perm (tableOf (stage 22)) :=
  replay_step replay21 (by decide +kernel)

private def snapshot23 : Table :=
  [(1, 110), (2, 38), (3, 45), (4, 8), (5, 13), (6, 12), (7, 5), (8, 6), (9, 2), (11, 4),
   (10, 3), (15, 1), (18, 1), (14, 2), (12, 2), (20, 1), (17, 1), (23, 3), (16, 1), (25, 1),
   (30, 1), (19, 1), (27, 2), (38, 1), (29, 2), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 3), (77, 1), (39, 1), (94, 1), (32, 1), (42, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay23 : snapshot23.Perm (tableOf (stage 23)) :=
  replay_step replay22 (by decide +kernel)

private def snapshot24 : Table :=
  [(1, 129), (2, 43), (3, 48), (4, 9), (5, 14), (6, 13), (7, 5), (8, 7), (9, 2), (11, 4),
   (10, 3), (15, 1), (18, 1), (14, 2), (12, 3), (20, 1), (17, 1), (23, 3), (16, 1), (25, 1),
   (30, 1), (19, 1), (27, 2), (38, 2), (29, 2), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 4), (77, 1), (39, 1), (94, 1), (32, 1), (42, 1), (110, 1), (45, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay24 : snapshot24.Perm (tableOf (stage 24)) :=
  replay_step replay23 (by decide +kernel)

private def snapshot25 : Table :=
  [(1, 149), (2, 48), (3, 51), (4, 11), (5, 15), (6, 13), (7, 6), (8, 7), (9, 3), (11, 4),
   (10, 3), (15, 1), (18, 1), (14, 3), (12, 3), (20, 1), (17, 1), (23, 3), (16, 1), (25, 1),
   (30, 1), (19, 1), (27, 2), (38, 2), (29, 2), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 5), (77, 1), (39, 1), (94, 1), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay25 : snapshot25.Perm (tableOf (stage 25)) :=
  replay_step replay24 (by decide +kernel)

private def snapshot26 : Table :=
  [(1, 172), (2, 51), (3, 56), (4, 12), (5, 16), (6, 14), (7, 7), (8, 7), (9, 3), (11, 5),
   (10, 3), (15, 2), (18, 1), (14, 3), (12, 3), (20, 1), (17, 1), (23, 3), (16, 1), (25, 1),
   (30, 1), (19, 1), (27, 2), (38, 2), (29, 2), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 6), (77, 1), (39, 1), (94, 1), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay26 : snapshot26.Perm (tableOf (stage 26)) :=
  replay_step replay25 (by decide +kernel)

private def snapshot27 : Table :=
  [(1, 195), (2, 56), (3, 61), (4, 12), (5, 17), (6, 15), (7, 9), (8, 7), (9, 3), (11, 5),
   (10, 3), (15, 2), (18, 1), (14, 4), (12, 4), (20, 1), (17, 1), (23, 3), (16, 2), (25, 1),
   (30, 1), (19, 1), (27, 2), (38, 2), (29, 2), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 6), (77, 1), (39, 1), (94, 1), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay27 : snapshot27.Perm (tableOf (stage 27)) :=
  replay_step replay26 (by decide +kernel)

private def snapshot28 : Table :=
  [(1, 218), (2, 63), (3, 64), (4, 14), (5, 18), (6, 16), (7, 10), (8, 7), (9, 4), (11, 5),
   (10, 3), (15, 3), (18, 1), (14, 4), (12, 5), (20, 1), (17, 2), (23, 3), (16, 2), (25, 1),
   (30, 1), (19, 1), (27, 2), (38, 2), (29, 2), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 6), (77, 1), (39, 1), (94, 1), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay28 : snapshot28.Perm (tableOf (stage 28)) :=
  replay_step replay27 (by decide +kernel)

private def snapshot29 : Table :=
  [(1, 241), (2, 71), (3, 67), (4, 16), (5, 20), (6, 17), (7, 11), (8, 7), (9, 4), (11, 5),
   (10, 4), (15, 3), (18, 2), (14, 5), (12, 5), (20, 1), (17, 2), (23, 3), (16, 3), (25, 1),
   (30, 1), (19, 1), (27, 2), (38, 2), (29, 2), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 6), (77, 1), (39, 1), (94, 1), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay29 : snapshot29.Perm (tableOf (stage 29)) :=
  replay_step replay28 (by decide +kernel)

private def snapshot30 : Table :=
  [(1, 266), (2, 79), (3, 70), (4, 18), (5, 23), (6, 18), (7, 12), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 2), (14, 5), (12, 5), (20, 2), (17, 3), (23, 3), (16, 4), (25, 1),
   (30, 1), (19, 1), (27, 2), (38, 2), (29, 2), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 6), (77, 1), (39, 1), (94, 1), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay30 : snapshot30.Perm (tableOf (stage 30)) :=
  replay_step replay29 (by decide +kernel)

private def snapshot31 : Table :=
  [(1, 293), (2, 87), (3, 73), (4, 21), (5, 25), (6, 20), (7, 13), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 4), (14, 5), (12, 6), (20, 2), (17, 3), (23, 4), (16, 4), (25, 1),
   (30, 1), (19, 1), (27, 2), (38, 2), (29, 2), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 6), (77, 1), (39, 1), (94, 1), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay31 : snapshot31.Perm (tableOf (stage 31)) :=
  replay_step replay30 (by decide +kernel)

private def snapshot32 : Table :=
  [(1, 323), (2, 94), (3, 75), (4, 26), (5, 26), (6, 23), (7, 14), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 4), (14, 5), (12, 6), (20, 3), (17, 3), (23, 4), (16, 4), (25, 2),
   (30, 1), (19, 1), (27, 2), (38, 2), (29, 2), (49, 1), (26, 1), (31, 1), (62, 1), (35, 1),
   (13, 7), (77, 1), (39, 1), (94, 1), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay32 : snapshot32.Perm (tableOf (stage 32)) :=
  replay_step replay31 (by decide +kernel)

private def snapshot33 : Table :=
  [(1, 356), (2, 101), (3, 78), (4, 31), (5, 27), (6, 25), (7, 16), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 4), (14, 6), (12, 6), (20, 3), (17, 3), (23, 5), (16, 4), (25, 2),
   (30, 1), (19, 1), (27, 2), (38, 2), (29, 2), (49, 1), (26, 3), (31, 1), (62, 1), (35, 1),
   (13, 7), (77, 1), (39, 1), (94, 2), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay33 : snapshot33.Perm (tableOf (stage 33)) :=
  replay_step replay32 (by decide +kernel)

private def snapshot34 : Table :=
  [(1, 389), (2, 109), (3, 82), (4, 35), (5, 28), (6, 28), (7, 18), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 4), (14, 6), (12, 6), (20, 3), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 1), (19, 1), (27, 3), (38, 2), (29, 2), (49, 1), (26, 3), (31, 2), (62, 1), (35, 1),
   (13, 7), (77, 1), (39, 1), (94, 2), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 1), (78, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay34 : snapshot34.Perm (tableOf (stage 34)) :=
  replay_step replay33 (by decide +kernel)

private def snapshot35 : Table :=
  [(1, 424), (2, 116), (3, 88), (4, 38), (5, 30), (6, 31), (7, 20), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 3), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 1), (19, 1), (27, 3), (38, 2), (29, 2), (49, 1), (26, 3), (31, 2), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 1), (94, 2), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 1), (78, 1), (389, 1), (109, 1), (82, 1), (28, 2)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay35 : snapshot35.Perm (tableOf (stage 35)) :=
  replay_step replay34 (by decide +kernel)

private def snapshot36 : Table :=
  [(1, 461), (2, 125), (3, 94), (4, 40), (5, 33), (6, 34), (7, 22), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 4), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 2), (19, 1), (27, 3), (38, 3), (29, 2), (49, 1), (26, 3), (31, 3), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 1), (94, 2), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 1), (78, 1), (389, 1), (109, 1), (82, 1), (28, 2), (424, 1),
   (116, 1), (88, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay36 : snapshot36.Perm (tableOf (stage 36)) :=
  replay_step replay35 (by decide +kernel)

private def snapshot37 : Table :=
  [(1, 500), (2, 133), (3, 101), (4, 43), (5, 36), (6, 37), (7, 24), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 4), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 2), (19, 1), (27, 3), (38, 3), (29, 2), (49, 1), (26, 3), (31, 3), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 1), (94, 3), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 1),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 1), (78, 1), (389, 1), (109, 1), (82, 1), (28, 2), (424, 1),
   (116, 1), (88, 1), (461, 1), (125, 1), (40, 1), (33, 1), (34, 1), (22, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay37 : snapshot37.Perm (tableOf (stage 37)) :=
  replay_step replay36 (by decide +kernel)

private def snapshot38 : Table :=
  [(1, 545), (2, 140), (3, 109), (4, 46), (5, 39), (6, 40), (7, 26), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 4), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 2), (19, 1), (27, 3), (38, 3), (29, 2), (49, 1), (26, 3), (31, 3), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 1), (94, 3), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 2),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 2), (78, 1), (389, 1), (109, 1), (82, 1), (28, 2), (424, 1),
   (116, 1), (88, 1), (461, 1), (125, 1), (40, 1), (33, 1), (34, 1), (22, 1), (500, 1), (133, 1),
   (36, 1), (37, 1), (24, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay38 : snapshot38.Perm (tableOf (stage 38)) :=
  replay_step replay37 (by decide +kernel)

private def snapshot39 : Table :=
  [(1, 593), (2, 149), (3, 117), (4, 49), (5, 42), (6, 43), (7, 28), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 4), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 2), (19, 1), (27, 3), (38, 3), (29, 2), (49, 1), (26, 4), (31, 3), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 2), (94, 3), (32, 1), (42, 1), (110, 1), (45, 1), (129, 1), (43, 2),
   (48, 2), (149, 1), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 2), (78, 1), (389, 1), (109, 2), (82, 1), (28, 2), (424, 1),
   (116, 1), (88, 1), (461, 1), (125, 1), (40, 2), (33, 1), (34, 1), (22, 1), (500, 1), (133, 1),
   (36, 1), (37, 1), (24, 1), (545, 1), (140, 1), (46, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay39 : snapshot39.Perm (tableOf (stage 39)) :=
  replay_step replay38 (by decide +kernel)

private def snapshot40 : Table :=
  [(1, 641), (2, 161), (3, 124), (4, 53), (5, 45), (6, 46), (7, 30), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 4), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 2), (19, 1), (27, 3), (38, 3), (29, 2), (49, 2), (26, 4), (31, 3), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 2), (94, 3), (32, 1), (42, 2), (110, 1), (45, 1), (129, 1), (43, 3),
   (48, 2), (149, 2), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 2), (78, 1), (389, 1), (109, 2), (82, 1), (28, 3), (424, 1),
   (116, 1), (88, 1), (461, 1), (125, 1), (40, 2), (33, 1), (34, 1), (22, 1), (500, 1), (133, 1),
   (36, 1), (37, 1), (24, 1), (545, 1), (140, 1), (46, 1), (593, 1), (117, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay40 : snapshot40.Perm (tableOf (stage 40)) :=
  replay_step replay39 (by decide +kernel)

private def snapshot41 : Table :=
  [(1, 688), (2, 174), (3, 133), (4, 57), (5, 48), (6, 49), (7, 32), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 4), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 3), (19, 1), (27, 3), (38, 3), (29, 2), (49, 2), (26, 4), (31, 3), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 2), (94, 3), (32, 1), (42, 2), (110, 1), (45, 2), (129, 1), (43, 3),
   (48, 2), (149, 2), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 2), (78, 1), (389, 1), (109, 2), (82, 1), (28, 3), (424, 1),
   (116, 1), (88, 1), (461, 1), (125, 1), (40, 2), (33, 1), (34, 1), (22, 1), (500, 1), (133, 1),
   (36, 1), (37, 1), (24, 1), (545, 1), (140, 1), (46, 2), (593, 1), (117, 1), (641, 1), (161, 1),
   (124, 1), (53, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay41 : snapshot41.Perm (tableOf (stage 41)) :=
  replay_step replay40 (by decide +kernel)

private def snapshot42 : Table :=
  [(1, 737), (2, 188), (3, 143), (4, 61), (5, 51), (6, 52), (7, 34), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 4), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 3), (19, 1), (27, 3), (38, 3), (29, 2), (49, 3), (26, 4), (31, 3), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 2), (94, 3), (32, 2), (42, 2), (110, 1), (45, 2), (129, 1), (43, 3),
   (48, 3), (149, 2), (51, 2), (172, 1), (56, 2), (195, 1), (61, 1), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 2), (78, 1), (389, 1), (109, 2), (82, 1), (28, 3), (424, 1),
   (116, 1), (88, 1), (461, 1), (125, 1), (40, 2), (33, 1), (34, 1), (22, 1), (500, 1), (133, 2),
   (36, 1), (37, 1), (24, 1), (545, 1), (140, 1), (46, 2), (593, 1), (117, 1), (641, 1), (161, 1),
   (124, 1), (53, 1), (688, 1), (174, 1), (57, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay42 : snapshot42.Perm (tableOf (stage 42)) :=
  replay_step replay41 (by decide +kernel)

private def snapshot43 : Table :=
  [(1, 787), (2, 202), (3, 155), (4, 65), (5, 54), (6, 55), (7, 36), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 4), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 3), (19, 1), (27, 3), (38, 3), (29, 2), (49, 3), (26, 4), (31, 3), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 2), (94, 3), (32, 2), (42, 2), (110, 1), (45, 2), (129, 1), (43, 3),
   (48, 3), (149, 2), (51, 3), (172, 1), (56, 2), (195, 1), (61, 2), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 2), (78, 1), (389, 1), (109, 2), (82, 1), (28, 3), (424, 1),
   (116, 1), (88, 1), (461, 1), (125, 1), (40, 2), (33, 1), (34, 2), (22, 1), (500, 1), (133, 2),
   (36, 1), (37, 1), (24, 1), (545, 1), (140, 1), (46, 2), (593, 1), (117, 1), (641, 1), (161, 1),
   (124, 1), (53, 1), (688, 1), (174, 1), (57, 1), (737, 1), (188, 1), (143, 1), (52, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay43 : snapshot43.Perm (tableOf (stage 43)) :=
  replay_step replay42 (by decide +kernel)

private def snapshot44 : Table :=
  [(1, 839), (2, 217), (3, 168), (4, 69), (5, 57), (6, 58), (7, 38), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 4), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 3), (19, 1), (27, 3), (38, 3), (29, 2), (49, 3), (26, 4), (31, 3), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 2), (94, 3), (32, 2), (42, 2), (110, 1), (45, 2), (129, 1), (43, 3),
   (48, 3), (149, 2), (51, 3), (172, 1), (56, 2), (195, 1), (61, 2), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 2), (78, 1), (389, 1), (109, 2), (82, 1), (28, 3), (424, 1),
   (116, 1), (88, 1), (461, 1), (125, 1), (40, 2), (33, 1), (34, 2), (22, 1), (500, 1), (133, 2),
   (36, 2), (37, 1), (24, 1), (545, 1), (140, 1), (46, 2), (593, 1), (117, 1), (641, 1), (161, 1),
   (124, 1), (53, 1), (688, 1), (174, 1), (57, 1), (737, 1), (188, 1), (143, 1), (52, 1), (787, 1),
   (202, 1), (155, 1), (65, 1), (54, 1), (55, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay44 : snapshot44.Perm (tableOf (stage 44)) :=
  replay_step replay43 (by decide +kernel)

private def snapshot45 : Table :=
  [(1, 896), (2, 233), (3, 181), (4, 73), (5, 60), (6, 61), (7, 40), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 4), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 3), (19, 1), (27, 3), (38, 4), (29, 2), (49, 3), (26, 4), (31, 3), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 2), (94, 3), (32, 2), (42, 2), (110, 1), (45, 2), (129, 1), (43, 3),
   (48, 3), (149, 2), (51, 3), (172, 1), (56, 2), (195, 1), (61, 2), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 1), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 2), (78, 1), (389, 1), (109, 2), (82, 1), (28, 3), (424, 1),
   (116, 1), (88, 1), (461, 1), (125, 1), (40, 2), (33, 1), (34, 2), (22, 1), (500, 1), (133, 2),
   (36, 2), (37, 1), (24, 1), (545, 1), (140, 1), (46, 2), (593, 1), (117, 1), (641, 1), (161, 1),
   (124, 1), (53, 1), (688, 1), (174, 1), (57, 2), (737, 1), (188, 1), (143, 1), (52, 1), (787, 1),
   (202, 1), (155, 1), (65, 1), (54, 1), (55, 1), (839, 1), (217, 1), (168, 1), (69, 1), (58, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay45 : snapshot45.Perm (tableOf (stage 45)) :=
  replay_step replay44 (by decide +kernel)

private def snapshot46 : Table :=
  [(1, 957), (2, 250), (3, 193), (4, 78), (5, 63), (6, 64), (7, 42), (8, 7), (9, 4), (11, 6),
   (10, 4), (15, 3), (18, 5), (14, 6), (12, 6), (20, 4), (17, 3), (23, 5), (16, 5), (25, 3),
   (30, 3), (19, 1), (27, 3), (38, 4), (29, 2), (49, 3), (26, 4), (31, 3), (62, 1), (35, 2),
   (13, 7), (77, 1), (39, 2), (94, 3), (32, 2), (42, 2), (110, 1), (45, 2), (129, 1), (43, 3),
   (48, 3), (149, 2), (51, 3), (172, 1), (56, 2), (195, 1), (61, 3), (218, 1), (63, 1), (64, 1),
   (241, 1), (71, 1), (67, 1), (266, 1), (79, 1), (70, 1), (293, 1), (87, 1), (73, 2), (21, 1),
   (323, 1), (75, 1), (356, 1), (101, 2), (78, 1), (389, 1), (109, 2), (82, 1), (28, 3), (424, 1),
   (116, 1), (88, 1), (461, 1), (125, 1), (40, 3), (33, 1), (34, 2), (22, 1), (500, 1), (133, 2),
   (36, 2), (37, 1), (24, 1), (545, 1), (140, 1), (46, 2), (593, 1), (117, 1), (641, 1), (161, 1),
   (124, 1), (53, 1), (688, 1), (174, 1), (57, 2), (737, 1), (188, 1), (143, 1), (52, 1), (787, 1),
   (202, 1), (155, 1), (65, 1), (54, 1), (55, 1), (839, 1), (217, 1), (168, 1), (69, 1), (58, 1),
   (896, 1), (233, 1), (181, 1), (60, 1)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma replay46 : snapshot46.Perm (tableOf (stage 46)) :=
  replay_step replay45 (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private lemma prefix_stable : Stable (stage 46) :=
  stable_of_check replay46 (by decide +kernel)

private lemma stable_stage (n : ℕ) (hn : 46 ≤ n) : Stable (stage n) := by
  induction n, hn using Nat.le_induction with
  | base => exact prefix_stable
  | succ n _ ih => exact next_stable ih

private theorem missing_41 (n : ℕ) : 41 ∉ stage n := by
  by_cases hn : 46 ≤ n
  · exact (stable_stage n hn).missing
  · exact fun hm => (stable_stage 46 le_rfl).missing ((stage_sublist (by omega)).subset hm)

end OMA.A358386Proof


open OMA.A358386Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a358386.main := missing_41
