import OMAStatements.S_mo_45526

open scoped BigOperators

namespace OMA.S_mo_45526

private theorem get_eq_getElem {α : Type} {n : ℕ} (xs : Vector α n) (i : Fin n) :
    xs.get i = xs[i.val] := rfl

private def accepts {L q : ℕ} (test : ℕ → State L q → Fin q → Bool) :
    ℕ → State L q → {n : ℕ} → (Fin n → Fin q) → Bool
  | _, _, 0, _ => true
  | pos, s, _n + 1, f =>
    test pos s (f 0) && accepts test (pos + 1) (push s (f 0)) (Fin.tail f)

private theorem suffixTable_spec {L q : ℕ} (test : ℕ → State L q → Fin q → Bool)
    (pos : ℕ) (s : State L q) (n : ℕ) :
    (suffixTable test pos n).get (stateIndex q L s) =
      ∑ f : Fin n → Fin q, if accepts test pos s f then 1 else 0 := by
  induction n generalizing pos s with
  | zero =>
    simp [suffixTable, get_eq_getElem, accepts]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin q)).sum_comp
      (fun f => if accepts test pos s f then (1 : ℕ) else 0)]
    rw [Fintype.sum_prod_type]
    simp only [suffixTable, get_eq_getElem, Vector.getElem_ofFn]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ht : test pos s a = true
    · simpa [accepts, ht, Fin.consEquiv, get_eq_getElem] using ih (pos + 1) (push s a)
    · simp [accepts, ht, Fin.consEquiv]

/-- Only the entries written by the prefix are required to have their final colors. -/
private def Stores {L q : ℕ} (f : Coloring L q) (pos : ℕ) (s : State L q) : Prop :=
  ∀ (r : Fin L) (j : Vertex L), j.val + r.val + 1 = pos → s r = f j

private theorem stores_push {L q : ℕ} {f : Coloring L q} {pos : ℕ} {s : State L q}
    (hs : Stores f pos s) (v : Vertex L) (hv : v.val = pos) :
    Stores f (pos + 1) (push s (f v)) := by
  intro r j hj
  unfold push
  split
  · rename_i hr
    have h : v = j := Fin.ext (by omega)
    rw [h]
  · rename_i hr
    exact hs ⟨r.val - 1, by omega⟩ j (by dsimp; omega)

private theorem gridTest_spec {L q : ℕ} (allow : Vertex L → Fin q → Bool)
    (f : Coloring L q) (v : Vertex L) (s : State L q) (hs : Stores f v.val s) :
    gridTest allow v.val s (f v) = true ↔
      allow v (f v) = true ∧
        ∀ u : Vertex L, earlierNeighbor L u.val v.val → f u ≠ f v := by
  have hL : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro h
    simpa [h] using v.isLt
  have hleft :
      (if v.val % L ≠ 0 then
        if h : 0 < L then decide (s ⟨0, h⟩ ≠ f v) else false
        else true) = true ↔
      ∀ u : Vertex L, v.val % L ≠ 0 → u.val + 1 = v.val → f u ≠ f v := by
    by_cases hm : v.val % L ≠ 0
    · simp only [if_pos hm, dif_pos hL, decide_eq_true_eq]
      have hv : 0 < v.val := by
        apply Nat.pos_of_ne_zero
        intro hv
        simp [hv] at hm
      let u : Vertex L := ⟨v.val - 1, by have := v.isLt; omega⟩
      have hu : u.val + 1 = v.val := by dsimp [u]; omega
      have hstore := hs ⟨0, hL⟩ u (by simpa using hu)
      rw [hstore]
      constructor
      · intro h w _ hw
        have he : w = u := Fin.ext (by omega)
        simpa [he] using h
      · intro h
        exact h u hm hu
    · simp [hm]
  have habove :
      (if h : 0 < L ∧ L ≤ v.val then decide (s ⟨L - 1, by omega⟩ ≠ f v)
        else true) = true ↔
      ∀ u : Vertex L, (0 < L ∧ u.val + L = v.val) → f u ≠ f v := by
    by_cases hv : L ≤ v.val
    · simp only [dif_pos (And.intro hL hv), decide_eq_true_eq]
      let u : Vertex L := ⟨v.val - L, by have := v.isLt; omega⟩
      have hu : u.val + L = v.val := by dsimp [u]; omega
      have hstore := hs ⟨L - 1, by omega⟩ u (by dsimp; omega)
      rw [hstore]
      constructor
      · intro h w hw
        have he : w = u := Fin.ext (by have := hw.2; omega)
        simpa [he] using h
      · intro h
        exact h u ⟨hL, hu⟩
    · rw [dif_neg (fun h => hv h.2)]
      simp only [true_iff]
      intro u he
      have := he.2
      omega
  unfold gridTest
  rw [dif_pos v.isLt]
  simp only [Bool.and_eq_true, hleft, habove, earlierNeighbor]
  constructor
  · rintro ⟨⟨ha, hl⟩, ht⟩
    refine ⟨ha, fun u hu => ?_⟩
    rcases hu with hu | hu
    · exact hl u hu.1 hu.2
    · exact ht u hu
  · rintro ⟨ha, h⟩
    exact ⟨⟨ha, fun u h₁ h₂ => h u (Or.inl ⟨h₁, h₂⟩)⟩, fun u hu => h u (Or.inr hu)⟩

private theorem accepts_grid {L q : ℕ} (allow : Vertex L → Fin q → Bool)
    (f : Coloring L q) (n pos : ℕ) (hp : pos + n = L * L)
    (s : State L q) (hs : Stores f pos s) :
    accepts (gridTest allow) pos s (fun j : Fin n => f ⟨pos + j.val, by omega⟩) = true ↔
      ∀ v : Vertex L, pos ≤ v.val → allow v (f v) = true ∧
        ∀ u : Vertex L, earlierNeighbor L u.val v.val → f u ≠ f v := by
  induction n generalizing pos s with
  | zero =>
    simp only [accepts, true_iff]
    intro v hv
    have := v.isLt
    omega
  | succ n ih =>
    let v : Vertex L := ⟨pos, by omega⟩
    have htail : Fin.tail (fun j : Fin (n + 1) => f ⟨pos + j.val, by omega⟩) =
        (fun j : Fin n => f ⟨pos + 1 + j.val, by omega⟩) := by
      funext j
      apply congrArg f
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    have hnext := ih (pos + 1) (by omega) (push s (f v)) (stores_push hs v rfl)
    change (gridTest allow v.val s (f v) &&
      accepts (gridTest allow) (pos + 1) (push s (f v))
        (Fin.tail (fun j : Fin (n + 1) => f ⟨pos + j.val, by omega⟩))) = true ↔ _
    rw [Bool.and_eq_true, gridTest_spec allow f v s hs, htail, hnext]
    constructor
    · rintro ⟨hv, ht⟩ w hw
      by_cases he : w.val = pos
      · have h : w = v := Fin.ext he
        rw [h]
        exact hv
      · exact ht w (by omega)
    · intro h
      exact ⟨h v (by rfl), fun w hw => h w (by omega)⟩

private theorem accepts_full {L q : ℕ} (allow : Vertex L → Fin q → Bool)
    (f : Coloring L q) (s : State L q) :
    accepts (gridTest allow) 0 s f = true ↔
      Proper f ∧ ∀ v, allow v (f v) = true := by
  have h := accepts_grid allow f (L * L) 0 (Nat.zero_add _) s
    (by intro r j hj; omega)
  have hinput : (fun j : Vertex L => f ⟨0 + j.val, by simp⟩) = f := by
    funext j
    apply congrArg f
    exact Fin.ext (Nat.zero_add _)
  rw [hinput] at h
  rw [h]
  constructor
  · intro h
    refine ⟨?_, fun v => (h v (Nat.zero_le _)).1⟩
    intro u v huv
    change earlierNeighbor L u.val v.val ∨ earlierNeighbor L v.val u.val at huv
    rcases huv with huv | huv
    · exact (h v (Nat.zero_le _)).2 u huv
    · exact ((h u (Nat.zero_le _)).2 v huv).symm
  · rintro ⟨hf, ha⟩ v _
    exact ⟨ha v, fun u hu => hf u v (Or.inl hu)⟩

open scoped Classical in
private theorem gridCount_spec (L q : ℕ) (allow : Vertex L → Fin q → Bool) :
    gridCount L q allow =
      ∑ f : Coloring L q, if Proper f ∧ (∀ v, allow v (f v) = true) then 1 else 0 := by
  by_cases hq : 0 < q
  · rw [gridCount, dif_pos hq, suffixTable_spec]
    apply Finset.sum_congr rfl
    intro f _
    simp only [accepts_full]
  · have hzero : q = 0 := by omega
    subst q
    by_cases hL : L = 0
    · subst L
      change 1 = ∑ f : Fin 0 → Fin 0,
        if Proper (L := 0) (q := 0) f ∧ (∀ v : Fin 0, allow v (f v) = true) then 1 else 0
      simp [Proper, Vertex]
    · have : IsEmpty (Coloring L 0) :=
        ⟨fun f => (f ⟨0, Nat.mul_pos (Nat.pos_of_ne_zero hL) (Nat.pos_of_ne_zero hL)⟩).elim0⟩
      simp [gridCount, hL]

open scoped Classical in
private theorem cardinality {α : Type} [Fintype α] (p : α → Prop) [Fintype {x : α // p x}] :
    Fintype.card {x : α // p x} = ∑ x : α, if p x then 1 else 0 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem pinned_spec {L q : ℕ} (i j : Vertex L) (a : Fin q) (f : Coloring L q) :
    (∀ v, pinned i j a v (f v) = true) ↔ f i = a ∧ f j = a := by
  constructor
  · intro h
    exact ⟨by simpa [pinned] using h i, by simpa [pinned] using h j⟩
  · rintro ⟨hi, hj⟩ v
    by_cases hv : v = i ∨ v = j
    · rcases hv with rfl | rfl
      · simp [pinned, hi]
      · simp [pinned, hj]
    · simp [pinned, hv]

open scoped Classical in
private theorem pairCounts_spec (L q : ℕ) :
    (pairCounts L q).1 = totalColorings L q ∧
      ∀ i j : Vertex L, ((pairCounts L q).2.get i).get j = equalColorings L q i j := by
  constructor
  · change gridCount L q (fun _ _ => true) = _
    rw [gridCount_spec, totalColorings, cardinality]
    simp
  · intro i j
    simp only [pairCounts, get_eq_getElem, Vector.getElem_ofFn, gridCount_spec, pinned_spec]
    rw [equalColorings, cardinality (fun f : Coloring L q => Proper f ∧ f i = f j),
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : Proper f ∧ f i = f j
    · simp [h]
    · have hh : ∀ a : Fin q, ¬ (Proper f ∧ f i = a ∧ f j = a) := by
        rintro a ⟨hf, hi, hj⟩
        exact h ⟨hf, hi.trans hj.symm⟩
      simp [h, hh]

private theorem allPairProbabilities_spec (L q : ℕ) :
    allPairProbabilities L q =
      if totalColorings L q = 0 then none else
        some (Vector.ofFn fun i => Vector.ofFn fun j => agreementProbability L q i j) := by
  obtain ⟨ht, hn⟩ := pairCounts_spec L q
  unfold allPairProbabilities
  dsimp only
  rw [ht]
  split
  · rfl
  · congr 1
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp only [Vector.getElem_map, Vector.getElem_ofFn, agreementProbability]
    exact congrArg (fun n : ℕ => (n : ℚ) / totalColorings L q) (hn ⟨i, hi⟩ ⟨j, hj⟩)

private def window {L : ℕ} (k : Vertex L) : Finset (Vertex L) :=
  Finset.univ.filter fun v => v.val ≤ k.val ∧ k.val ≤ v.val + L

private theorem mem_window {L : ℕ} (v k : Vertex L) :
    v ∈ window k ↔ v.val ≤ k.val ∧ k.val ≤ v.val + L := by
  simp [window]

private theorem window_size {L : ℕ} (k : Vertex L) : (window k).card ≤ L + 1 := by
  rw [← Finset.card_range (L + 1)]
  apply Finset.card_le_card_of_injOn (fun v : Vertex L => k.val - v.val)
  · intro v hv
    have h := (mem_window v k).mp hv
    apply Finset.mem_range.mpr
    change k.val - v.val < L + 1
    omega
  · intro u hu v hv he
    have hu' := (mem_window u k).mp hu
    have hv' := (mem_window v k).mp hv
    exact Fin.ext (by dsimp at he; omega)

private theorem earlierNeighbor_order {L : ℕ} {u v : Vertex L}
    (h : earlierNeighbor L u.val v.val) : u.val ≤ v.val ∧ v.val ≤ u.val + L := by
  have hL : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro h
    simpa [h] using v.isLt
  rcases h with ⟨_, he⟩ | ⟨_, he⟩ <;> omega

private theorem path_family (L : ℕ) :
    ∃ bags : Vertex L → Vertex L → Finset (Vertex L),
      (∀ i, IsPathDecomposition L (bags i)) ∧
      (∀ i k, (bags i k).card ≤ L + 2) ∧
      (∀ u v, ∃ i k, u ∈ bags i k ∧ v ∈ bags i k) := by
  refine ⟨fun i k => insert i (window k), ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · intro v
      exact ⟨v, Finset.mem_insert_of_mem ((mem_window v v).mpr (by omega))⟩
    · intro u v h
      change earlierNeighbor L u.val v.val ∨ earlierNeighbor L v.val u.val at h
      rcases h with h | h
      · exact ⟨v, Finset.mem_insert_of_mem ((mem_window u v).mpr (earlierNeighbor_order h)),
          Finset.mem_insert_of_mem ((mem_window v v).mpr (by omega))⟩
      · exact ⟨u, Finset.mem_insert_of_mem ((mem_window u u).mpr (by omega)),
          Finset.mem_insert_of_mem ((mem_window v u).mpr (earlierNeighbor_order h))⟩
    · intro v a b c hab hbc ha hc
      simp only [Finset.mem_insert, mem_window] at *
      rcases ha with rfl | ha
      · exact Or.inl rfl
      rcases hc with h | hc
      · exact Or.inl h
      exact Or.inr ⟨ha.1.trans (show a.val ≤ b.val from hab),
        (show b.val ≤ c.val from hbc).trans hc.2⟩
  · intro i k
    exact (Finset.card_insert_le i (window k)).trans (Nat.add_le_add_right (window_size k) 1)
  · intro u v
    exact ⟨u, v, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem ((mem_window v v).mpr (by omega))⟩

private theorem update_terms (L q : ℕ) :
    Fintype.card (Option (Vertex L × Vertex L × Fin q) × Vertex L × State L q × Fin q) =
      (1 + q * L ^ 4) * L ^ 2 * q ^ (L + 1) := by
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
    ← pow_two]
  rw [show L ^ 4 = L ^ 2 * L ^ 2 from pow_add L 2 2, pow_succ q L]
  ac_rfl

end OMA.S_mo_45526

open OMA.S_mo_45526 in
theorem OMA.solution : type_of% @OMA.S_mo_45526.main := by
  exact ⟨pairCounts_spec, allPairProbabilities_spec, path_family, update_terms⟩
