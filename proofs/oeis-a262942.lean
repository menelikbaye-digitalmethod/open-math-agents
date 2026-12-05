import OMAStatements.S_oeis_a262942

namespace OMA.A262942Proof

open S_oeis_a262942 Finset

private def allowed (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ ∀ k : ℕ, 1 ≤ k → 2 * k ≤ l.length →
    ¬ IsAP (l.getD (l.length - 2 * k) 0) (l.getD (l.length - k) 0) m

-- Each earlier term forbids a repeat, and each position gap forbids at most three values.
private theorem small_allowed (l : List ℕ) : ∃ m ≤ 4 * l.length + 1, allowed l m := by
  classical
  let r := range l.length
  let x := fun k => l.getD (l.length - 2 * k) 0
  let y := fun k => l.getD (l.length - k) 0
  let u := r.image (fun k => 2 * x k - y k)
  let v := r.image (fun k => 2 * y k - x k)
  let w := r.image (fun k => (x k + y k) / 2)
  let bad := l.toFinset ∪ u ∪ v ∪ w
  have hr : r.card = l.length := card_range _
  have hu : u.card ≤ r.card := card_image_le
  have hv : v.card ≤ r.card := card_image_le
  have hw : w.card ≤ r.card := card_image_le
  have hl : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  have hb : bad.card ≤ 4 * l.length := by
    have h₁ := card_union_le l.toFinset u
    have h₂ := card_union_le (l.toFinset ∪ u) v
    have h₃ := card_union_le (l.toFinset ∪ u ∪ v) w
    change (l.toFinset ∪ u ∪ v ∪ w).card ≤ _
    omega
  by_contra! h
  have hc : (range (4 * l.length + 1)).card ≤ bad.card := by
    apply card_le_card_of_injOn (fun j : ℕ => j + 1)
    · intro j hj
      have hj' := mem_range.mp hj
      have hn := h (j + 1) (by omega)
      by_contra hm
      apply hn
      refine ⟨by omega, ?_, ?_⟩
      · intro hh
        exact hm (by simp [bad, hh])
      · intro k hk hk' hap
        have hkr : k ∈ r := mem_range.mpr (by omega)
        change IsAP (x k) (y k) (j + 1) at hap
        rcases hap with h₁ | h₂ | h₃
        · have he : 2 * x k - y k = j + 1 := by omega
          have : j + 1 ∈ u := mem_image.mpr ⟨k, hkr, he⟩
          exact hm (by simp [bad, this])
        · have he : 2 * y k - x k = j + 1 := by omega
          have : j + 1 ∈ v := mem_image.mpr ⟨k, hkr, he⟩
          exact hm (by simp [bad, this])
        · have he : (x k + y k) / 2 = j + 1 := by omega
          have : j + 1 ∈ w := mem_image.mpr ⟨k, hkr, he⟩
          exact hm (by simp [bad, this])
    · intro i _ j _ hij
      change i + 1 = j + 1 at hij
      omega
  rw [card_range] at hc
  omega

private noncomputable def b (i : ℕ) := nxt (tab i)

private theorem tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

private theorem tab_get (i n : ℕ) (hi : i < n) : (tab n).getD i 0 = b i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tab]
    by_cases h : i < n
    · rw [List.getD_append _ _ _ _ (by rwa [tab_length])]
      exact ih h
    · have : i = n := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by simp [tab_length])]
      simp [tab_length, b]

private theorem mem_tab (m n : ℕ) : m ∈ tab n ↔ ∃ i < n, b i = m := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    simp only [tab, List.mem_append, List.mem_singleton, ih, ← show ∀ j, b j = nxt (tab j) from fun _ => rfl]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨i, hi, he⟩
      by_cases h : i < n
      · exact Or.inl ⟨i, h, he⟩
      · have : i = n := by omega
        exact Or.inr (this ▸ he).symm

private theorem b_allowed (i : ℕ) : allowed (tab i) (b i) := by
  change sInf {m | allowed (tab i) m} ∈ {m | allowed (tab i) m}
  obtain ⟨m, _, hm⟩ := small_allowed (tab i)
  exact csInf_mem ⟨m, hm⟩

private theorem b_le (i m : ℕ) (hm : allowed (tab i) m) : b i ≤ m :=
  csInf_le' (s := {m | allowed (tab i) m}) hm

private theorem b_bound (i : ℕ) : b i ≤ 4 * i + 1 := by
  obtain ⟨m, hm, ha⟩ := small_allowed (tab i)
  rw [tab_length] at hm
  exact (b_le i m ha).trans hm

private theorem b_injective : Function.Injective b := by
  have h (i j : ℕ) (hij : i < j) : b i ≠ b j := by
    intro he
    exact (b_allowed j).2.1 ((mem_tab _ _).mpr ⟨i, hij, he⟩)
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (h i j hij he).elim
  · exact hij
  · exact (h j i hij he.symm).elim

private theorem a_succ (i : ℕ) : a (i + 1) = b i := tab_get i (i + 1) (by omega)


-- For a missing value, every sufficiently late step has a blocking pair. Its later
-- index is at least half the current index, so its value eventually exceeds twice m.
private theorem late_pairs (m : ℕ) (hm : 0 < m) (missing : ∀ i, b i ≠ m) :
    ∃ C, ∀ n ≥ C, ∃ p q, p < n ∧ q < n ∧
      n = 2 * max p q - min p q ∧ b p + m = 2 * b q := by
  classical
  let idx (v : ℕ) := if h : ∃ i, b i = v then h.choose else 0
  have hidx {v i : ℕ} (h : b i = v) : idx v = i := by
    have he : ∃ j, b j = v := ⟨i, h⟩
    simp only [idx, dif_pos he]
    exact b_injective (he.choose_spec.trans h.symm)
  let T := (range (2 * m + 1)).sup idx + 1
  have small {i : ℕ} (hi : b i ≤ 2 * m) : i < T := by
    have hmem : b i ∈ range (2 * m + 1) := mem_range.mpr (by omega)
    have hle : idx (b i) ≤ (range (2 * m + 1)).sup idx := le_sup (f := idx) hmem
    rw [hidx rfl] at hle
    exact Nat.lt_succ_of_le hle
  refine ⟨2 * T, ?_⟩
  intro n hn
  have hnT : T ≤ n := by omega
  have hnlarge : 2 * m < b n := by
    by_contra! h
    exact (not_lt_of_ge hnT) (small h)
  have hnot : ¬ allowed (tab n) m := fun h => by
    have := b_le n m h
    omega
  have hmem : m ∉ tab n := fun h => by
    obtain ⟨i, _, hi⟩ := (mem_tab _ _).mp h
    exact missing i hi
  have hap : ∃ k : ℕ, 1 ≤ k ∧ 2 * k ≤ n ∧ IsAP (b (n - 2*k)) (b (n-k)) m := by
    by_contra! h
    apply hnot
    refine ⟨hm, hmem, fun k hk hk' => ?_⟩
    rw [tab_length] at hk' ⊢
    rw [tab_get _ _ (by omega), tab_get _ _ (by omega)]
    exact h k hk hk'
  obtain ⟨k, hk, hk', hap⟩ := hap
  let i := n - 2*k
  let j := n-k
  have hij : i < j := by dsimp [i, j]; omega
  have hjn : j < n := by dsimp [j]; omega
  have hjT : T ≤ j := by dsimp [j]; omega
  have hjlarge : 2*m < b j := by
    by_contra! h
    exact (not_lt_of_ge hjT) (small h)
  have hpos := (b_allowed i).1
  have hindex : n = 2 * j - i := by dsimp [i, j]; omega
  change IsAP (b i) (b j) m at hap
  rcases hap with h | h | h
  · exact ⟨j, i, hjn, hij.trans hjn, by simpa [max_eq_left hij.le, min_eq_right hij.le], by omega⟩
  · exact ⟨i, j, hij.trans hjn, hjn, by simpa [max_eq_right hij.le, min_eq_left hij.le], by omega⟩
  · omega

-- Either endpoint of a blocking pair determines the other endpoint and hence the
-- step it blocks. Count late steps by the residue class of the second endpoint.
private theorem residue_step (m C n : ℕ) (hCn : C ≤ n)
    (hpairs : ∀ t ≥ C, ∃ p q, p < t ∧ q < t ∧
      t = 2 * max p q - min p q ∧ b p + m = 2 * b q)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ p q : ℕ, b p + m = 2 * b q → Q q → P p) :
    ((range n).filter (fun i => ¬ P i)).card ≤
      C + ((range n).filter (fun i => ¬ Q i)).card := by
  classical
  choose p q hpt hqt hind he using hpairs
  let p' (t : ℕ) := if h : C ≤ t then p t h else 0
  let q' (t : ℕ) := if h : C ≤ t then q t h else 0
  have spec {t : ℕ} (ht : C ≤ t) :
      p' t < t ∧ q' t < t ∧ t = 2 * max (p' t) (q' t) - min (p' t) (q' t) ∧
      b (p' t) + m = 2 * b (q' t) := by
    simpa only [p', q', dif_pos ht] using
      And.intro (hpt t ht) (And.intro (hqt t ht) (And.intro (hind t ht) (he t ht)))
  have ext {s t : ℕ} (hs : C ≤ s) (ht : C ≤ t)
      (h : p' s = p' t ∨ q' s = q' t) : s = t := by
    obtain ⟨_, _, hsidx, hse⟩ := spec hs
    obtain ⟨_, _, htidx, hte⟩ := spec ht
    have hpq : p' s = p' t ∧ q' s = q' t := by
      rcases h with h | h
      · refine ⟨h, b_injective ?_⟩
        rw [h] at hse
        omega
      · refine ⟨b_injective ?_, h⟩
        rw [h] at hse
        omega
    rw [hsidx, hpq.1, hpq.2, ← htidx]
  let late := Ico C n
  have good : (late.filter (fun t => Q (q' t))).card ≤ ((range n).filter P).card := by
    apply card_le_card_of_injOn p'
    · intro t ht
      obtain ⟨ht, hQ⟩ := mem_filter.mp ht
      obtain ⟨htC, htn⟩ := mem_Ico.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr ((spec htC).1.trans htn), hPQ _ _ (spec htC).2.2.2 hQ⟩
    · intro s hs t ht h
      exact ext (mem_Ico.mp (mem_filter.mp hs).1).1 (mem_Ico.mp (mem_filter.mp ht).1).1 (Or.inl h)
  have bad : (late.filter (fun t => ¬ Q (q' t))).card ≤
      ((range n).filter (fun i => ¬ Q i)).card := by
    apply card_le_card_of_injOn q'
    · intro t ht
      obtain ⟨ht, hQ⟩ := mem_filter.mp ht
      obtain ⟨htC, htn⟩ := mem_Ico.mp ht
      exact mem_filter.mpr ⟨mem_range.mpr ((spec htC).2.1.trans htn), hQ⟩
    · intro s hs t ht h
      exact ext (mem_Ico.mp (mem_filter.mp hs).1).1 (mem_Ico.mp (mem_filter.mp ht).1).1 (Or.inr h)
  have hsplit := card_filter_add_card_filter_not (s := late) (fun t => Q (q' t))
  have hsplit' := card_filter_add_card_filter_not (s := range n) P
  rw [card_range] at hsplit'
  have hlate : late.card = n - C := Nat.card_Ico C n
  omega

private theorem all_values (m : ℕ) (hm : 0 < m) : ∃ i, b i = m := by
  by_contra hex
  obtain ⟨C, hC⟩ := late_pairs m hm (fun i h => hex ⟨i, h⟩)
  -- Three applications leave at most 3C exceptions to congruence modulo 8.
  -- The linear value bound permits at most n / 2 + 1 terms in that class.
  let n := 6*C + 3
  have hCn : C ≤ n := by dsimp [n]; omega
  have h₂ := residue_step m C n hCn hC (fun i => b i % 2 = m % 2) (fun _ => True)
    (by intro p q h _; omega)
  have h₄ := residue_step m C n hCn hC (fun i => b i % 4 = m % 4)
    (fun i => b i % 2 = m % 2) (by intro p q h hq; omega)
  have h₈ := residue_step m C n hCn hC (fun i => b i % 8 = m % 8)
    (fun i => b i % 4 = m % 4) (by intro p q h hq; omega)
  simp at h₂
  have hcount : ((range n).filter (fun i => b i % 8 = m % 8)).card ≤ (range (n / 2 + 1)).card := by
    apply card_le_card_of_injOn (fun i => b i / 8)
    · intro i hi
      have hit := mem_range.mp (mem_filter.mp hi).1
      have hb := b_bound i
      change b i / 8 ∈ range (n / 2 + 1)
      exact mem_range.mpr (by omega)
    · intro i hi j hj he
      change b i / 8 = b j / 8 at he
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      exact b_injective (by omega)
  rw [card_range] at hcount
  have hsum := card_filter_add_card_filter_not (s := range n) (fun i => b i % 8 = m % 8)
  rw [card_range] at hsum
  dsimp [n] at *
  omega

end OMA.A262942Proof

open OMA.A262942Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a262942.main := by
  intro m hm
  obtain ⟨i, hi⟩ := all_values m hm
  exact ⟨i + 1, by omega, (a_succ i).trans hi⟩
