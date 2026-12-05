import OMAStatements.S_arxiv_2304_10243

open OMA.S_arxiv_2304_10243

/- The core is an all-negative K₇ with each edge incident to vertex 0
  tripled. Its minimum signatures occur at cuts with exactly one or two
  light vertices on vertex 0's side, up to reversing the two sides.
  Replace the three edges from 0 to 1 by a chain and two staggered routes
  through its alternating vertices. Each route has one negative edge,
  and thresholds along the chain realize a minimum signature with its
  negative edge at any prescribed step. -/
namespace SignedLadder

open Finset
open scoped BigOperators

private def start (p : Fin 33) : Fin 7 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5] p
private def finish (p : Fin 33) : Fin 7 := ![1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 2, 3, 4, 5, 6, 3, 4, 5, 6, 4, 5, 6, 5, 6, 6] p

private def len (n : ℕ) (p : Fin 33) : ℕ :=
  if p = 0 then 2*n + 1 else if p = 1 ∨ p = 2 then n+1 else 1

private def rank (p : Fin 33) (j : ℕ) : ℕ :=
  if p = 0 then j else if p = 1 then 2*j else 2*j-1

private lemma len_pos (n : ℕ) (p : Fin 33) : 0 < len n p := by
  unfold len
  split <;> first | omega | (split <;> omega)

private lemma rank_range {n : ℕ} {p : Fin 33} {j : ℕ}
    (h0 : 0 < j) (hj : j < len n p) : 0 < rank p j ∧ rank p j ≤ 2*n := by
  by_cases hp : p = 0
  · simp [rank, len, hp] at *; omega
  by_cases hq : p = 1
  · simp [rank, len, hp, hq] at *; omega
  by_cases hr : p = 2
  · simp [rank, len, hp, hq, hr] at *; omega
  simp [rank, len, hp, hq, hr] at *; omega

private abbrev Vert (n : ℕ) := Fin 7 ⊕ Fin (2*n)
private abbrev Edge (n : ℕ) := Σ p : Fin 33, Fin (len n p)

private def vertex (n : ℕ) (p : Fin 33) (j : ℕ) : Vert n :=
  if h0 : j = 0 then .inl (start p)
  else if h : j < len n p then
    .inr ⟨rank p j - 1, by have := rank_range (Nat.pos_of_ne_zero h0) h; omega⟩
  else .inl (finish p)

private def graph (n : ℕ) : SignedGraph (Vert n) (Edge n) where
  left e := vertex n e.1 e.2.val
  right e := vertex n e.1 (e.2.val + 1)
  negative e := e.2.val == 0

private def liftColor {n : ℕ} (base : Fin 7 → Bool) (middle : Fin (2*n) → Bool) :
    Vert n → Bool := Sum.elim base middle

private def before (n : ℕ) (c : Vert n → Bool) (p : Fin 33) (j : ℕ) : Bool :=
  if j = 0 then !c (.inl (start p)) else c (vertex n p j)

private def isBad (c : Fin 7 → Bool) (p : Fin 33) : Bool :=
  c (start p) == c (finish p)

private def baseCost (c : Fin 7 → Bool) : ℕ := ∑ p : Fin 33, (isBad c p).toNat

private def cost (n : ℕ) (c : Vert n → Bool) (p : Fin 33) : ℕ :=
  ∑ j : Fin (len n p), ((before n c p j.val) != (before n c p (j.val+1))).toNat

private lemma signed_step (n : ℕ) (c : Vert n → Bool) (e : Edge n) :
    (graph n).IsNegative c e =
      ((before n c e.1 e.2.val) != (before n c e.1 (e.2.val+1))) := by
  rcases e with ⟨p,j⟩
  by_cases hj : j.val = 0
  · simp [graph, SignedGraph.IsNegative, before, vertex, hj]
  · simp [graph, SignedGraph.IsNegative, before, hj, show (j.val == 0) = false by simpa]

private lemma total_cost (n : ℕ) (c : Vert n → Bool) :
    (graph n).weight univ c = ∑ p, cost n c p := by
  simp [SignedGraph.weight, Fintype.sum_sigma, signed_step, cost]

private lemma end_bad (n : ℕ) (c : Vert n → Bool) (p : Fin 33) :
    ((before n c p 0) != (before n c p (len n p))) =
      isBad (fun x => c (.inl x)) p := by
  have hp := (len_pos n p).ne'
  simp [before, vertex, hp, isBad]
  cases c (.inl (start p)) <;> cases c (.inl (finish p)) <;> rfl

private def steps (f : ℕ → Bool) (l : ℕ) : ℕ :=
  ∑ j : Fin l, (f j.val != f (j.val + 1)).toNat

private lemma steps_succ (f : ℕ → Bool) (l : ℕ) :
    steps f (l+1) = steps f l + (f l != f (l+1)).toNat := by
  simp [steps, Fin.sum_univ_castSucc]

private lemma steps_lower (f : ℕ → Bool) (l : ℕ) :
    (f 0 != f l).toNat ≤ steps f l := by
  induction l with
  | zero => simp [steps]
  | succ l ih =>
    rw [steps_succ]
    cases h0 : f 0 <;> cases hl : f l <;> cases hr : f (l+1) <;>
      simp [h0, hl, hr] at ih ⊢ <;> omega

private lemma chain_le (r : ℕ → ℕ) (l : ℕ) (hr : ∀ j < l, r j ≤ r (j+1)) :
    r 0 ≤ r l := by
  induction l with
  | zero => rfl
  | succ l ih => exact (ih fun j hj => hr j (by omega)).trans (hr l (by omega))

private lemma steps_of_threshold (a b : Bool) (l s : ℕ) (r : ℕ → ℕ)
    (hr : ∀ j < l, r j ≤ r (j+1)) :
    steps (fun j => if r j < s then a else b) l =
      ((if r 0 < s then a else b) != (if r l < s then a else b)).toNat := by
  induction l with
  | zero => simp [steps]
  | succ l ih =>
    have h01 := chain_le r l (fun j hj => hr j (by omega))
    have h12 := hr l (by omega)
    rw [steps_succ, ih (fun j hj => hr j (by omega))]
    by_cases h0 : r 0 < s <;> by_cases h1 : r l < s <;> by_cases h2 : r (l+1) < s
    all_goals first | omega | simp [h0, h1, h2]

private lemma cost_lower (n : ℕ) (c : Vert n → Bool) (p : Fin 33) :
    (isBad (fun x => c (.inl x)) p).toNat ≤ cost n c p := by
  rw [← end_bad n c p]
  exact steps_lower _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma base_lower : ∀ c : Fin 7 → Bool, 13 ≤ baseCost c := by
  decide

private lemma total_lower (n : ℕ) (c : Vert n → Bool) :
    13 ≤ (graph n).weight univ c := by
  rw [total_cost]
  exact (base_lower _).trans (sum_le_sum fun p _ => cost_lower n c p)

private def level (n : ℕ) (p : Fin 33) (j : ℕ) : ℕ :=
  if j < len n p then rank p j else 2*n+1

private lemma level_zero (n : ℕ) (p : Fin 33) : level n p 0 = 0 := by
  simp [level, len_pos, rank]

private lemma level_end (n : ℕ) (p : Fin 33) : level n p (len n p) = 2*n+1 := by
  simp [level]

private lemma level_increases (n : ℕ) (p : Fin 33) (j : ℕ) (hj : j < len n p) :
    level n p j < level n p (j+1) := by
  unfold level
  rw [if_pos hj]
  split
  · unfold rank
    by_cases hp : p = 0
    · simp [hp]
    by_cases hp1 : p = 1
    · simp [hp, hp1] <;> omega
    · simp [hp, hp1] <;> omega
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [rank]
    · have := (rank_range hj0 hj).2
      omega

private lemma len_eq_one (n : ℕ) (p : Fin 33) (hp : ¬ p.val < 3) : len n p = 1 := by
  have h0 : p ≠ 0 := by intro h; subst p; change ¬ (0 : ℕ) < 3 at hp; omega
  have h1 : p ≠ 1 := by intro h; subst p; change ¬ (1 : ℕ) < 3 at hp; omega
  have h2 : p ≠ 2 := by intro h; subst p; change ¬ (2 : ℕ) < 3 at hp; omega
  simp [len, h0, h1, h2]

private lemma ladder_endpoints : ∀ p : Fin 33, p.val < 3 → start p = 0 ∧ finish p = 1 := by
  decide

private def liftCut (n s : ℕ) (c : Fin 7 → Bool) : Vert n → Bool :=
  liftColor c fun i => if i.val + 1 < s then !c 0 else c 1

private lemma ladder_color (n s : ℕ) (c : Fin 7 → Bool) (p : Fin 33) (hp : p.val < 3)
    (hs0 : 0 < s) (hs1 : s ≤ 2*n+1) (j : ℕ) :
    before n (liftCut n s c) p j = if level n p j < s then !c 0 else c 1 := by
  obtain ⟨hstart,hfinish⟩ := ladder_endpoints p hp
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · simp [before, liftCut, liftColor, hstart, level_zero, hs0]
  have hj0 : j ≠ 0 := by omega
  by_cases hlt : j < len n p
  · have hpos := (rank_range h0 hlt).1
    simp [before, liftCut, liftColor, vertex, level, hj0, hlt, Nat.sub_add_cancel hpos]
  · simp [before, liftCut, liftColor, vertex, level, hj0, hlt, hfinish, not_lt.mpr hs1]

private def crosses (n s : ℕ) (e : Edge n) : Bool :=
  decide (level n e.1 e.2.val < s ∧ s ≤ level n e.1 (e.2.val+1))

private lemma cut_step (n s : ℕ) (c : Fin 7 → Bool)
    (hs0 : 0 < s) (hs1 : s ≤ 2*n+1) (e : Edge n) :
    (graph n).IsNegative (liftCut n s c) e = (isBad c e.1 && crosses n s e) := by
  rcases e with ⟨p,j⟩
  rw [signed_step]
  change (before n (liftCut n s c) p j.val != before n (liftCut n s c) p (j.val+1)) =
    (isBad c p && decide (level n p j.val < s ∧ s ≤ level n p (j.val+1)))
  by_cases hp : p.val < 3
  · rw [ladder_color n s c p hp hs0 hs1, ladder_color n s c p hp hs0 hs1]
    obtain ⟨hstart,hfinish⟩ := ladder_endpoints p hp
    have hlt := level_increases n p j.val j.isLt
    by_cases hl : level n p j.val < s <;> by_cases hr : level n p (j.val+1) < s
    all_goals
      simp [isBad, hstart, hfinish, hl, hr, not_le.mpr, le_of_not_gt] <;> try omega
      try (cases c 0 <;> cases c 1 <;> rfl)
  · have h := len_eq_one n p hp
    have hj : j.val = 0 := by have := j.isLt; omega
    rw [hj, Nat.zero_add, ← h, end_bad, level_zero, level_end]
    simp [hs0, hs1, liftCut, liftColor]

private lemma crossing_count (n s : ℕ) (hs0 : 0 < s) (hs1 : s ≤ 2*n+1) (p : Fin 33) :
    ∑ j : Fin (len n p), (crosses n s ⟨p,j⟩).toNat = 1 := by
  let f := fun j => if level n p j < s then true else false
  have h : steps f (len n p) = 1 := by
    rw [steps_of_threshold true false _ s (level n p)
      (fun j hj => (level_increases n p j hj).le)]
    simp [level_zero, level_end, hs0, not_lt.mpr hs1]
  rw [← h]
  unfold steps
  apply sum_congr rfl
  intro j _
  have hlt := level_increases n p j.val j.isLt
  change (decide (level n p j.val < s ∧ s ≤ level n p (j.val+1))).toNat =
    (f j.val != f (j.val+1)).toNat
  dsimp [f]
  by_cases hl : level n p j.val < s <;> by_cases hr : level n p (j.val+1) < s
  all_goals simp [hl, hr, not_le.mpr, le_of_not_gt] <;> omega

private lemma lift_cost (n s : ℕ) (c : Fin 7 → Bool)
    (hs0 : 0 < s) (hs1 : s ≤ 2*n+1) :
    (graph n).weight univ (liftCut n s c) = baseCost c := by
  rw [total_cost]
  unfold baseCost
  apply sum_congr rfl
  intro p _
  unfold cost
  have hs (j : Fin (len n p)) := (signed_step n (liftCut n s c) ⟨p,j⟩).symm.trans
    (cut_step n s c hs0 hs1 ⟨p,j⟩)
  simp only [hs]
  cases h : isBad c p
  · simp
  · simpa using crossing_count n s hs0 hs1 p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma base_cover : ∀ p : Fin 33, ∃ c : Fin 7 → Bool,
    baseCost c = 13 ∧ isBad c p = true := by
  decide

private lemma witness (n : ℕ) (e : Edge n) :
    ∃ c, (graph n).weight univ c = 13 ∧ (graph n).IsNegative c e = true := by
  rcases e with ⟨p,j⟩
  obtain ⟨c,hc,he⟩ := base_cover p
  let s := level n p j.val + 1
  have hstep := level_increases n p j.val j.isLt
  have hs0 : 0 < s := by dsimp [s]; omega
  have hs1 : s ≤ 2*n+1 := by
    rcases Nat.eq_zero_or_pos j.val with h0 | h0
    · simp [s, h0, level_zero]
    · have hu := (rank_range h0 j.isLt).2
      simp [s, level, j.isLt]
      omega
  refine ⟨liftCut n s c, (lift_cost n s c hs0 hs1).trans hc, ?_⟩
  rw [cut_step n s c hs0 hs1]
  have hl : level n p j.val < s := by dsimp [s]; omega
  have hr : s ≤ level n p (j.val+1) := by dsimp [s]; omega
  simp [he, crosses, hl, hr]

private lemma critical (n : ℕ) : (graph n).Critical univ 13 := by
  classical
  obtain ⟨c,hc,_⟩ := witness n ⟨0,⟨0,len_pos n 0⟩⟩
  refine ⟨⟨total_lower n, c, hc⟩, ?_⟩
  intro e he
  have decompose (d : Vert n → Bool) :
      (graph n).weight (univ.erase e) d + ((graph n).IsNegative d e).toNat =
        (graph n).weight univ d :=
    sum_erase_add _ _ he
  constructor
  · intro d
    have ht := total_lower n d
    have hd := decompose d
    cases he' : (graph n).IsNegative d e <;> simp [he'] at hd <;> omega
  · obtain ⟨d,hd,hd'⟩ := witness n e
    refine ⟨d, ?_⟩
    have ht := decompose d
    simp [hd, hd'] at ht
    omega

private def cut (S : Finset (Fin 7)) (v : Fin 7) : Bool :=
  decide (v ∉ insert 0 S)

private def selectedBase (x : Fin 33 → ℤ) (c : Fin 7 → Bool) : ℤ :=
  ∑ p ∈ univ.filter (fun p => isBad c p), x p

/- The six singleton and fifteen two-element choices of light vertices on
the heavy vertex's side all give minimum cuts. Their weight equations force
all fifteen simple edges to have the same weight and each triple to have
three times that weight. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma selected_rigid (x : Fin 33 → ℤ) (k : ℤ)
    (h : ∀ c : Fin 7 → Bool, baseCost c = 13 → selectedBase x c = k) :
    (∀ p : Fin 33, 18 ≤ p.val → x p = x 18) ∧
    (∀ j : Fin 6, x ⟨3*j.val, by omega⟩ + x ⟨3*j.val+1, by omega⟩ +
      x ⟨3*j.val+2, by omega⟩ = 3*x 18) := by
  have h1 : x 0 + x 1 + x 2 + x 23 + x 24 + x 25 + x 26 + x 27 + x 28 + x 29 + x 30 + x 31 + x 32 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {1}) p)) =
      {0, 1, 2, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32} := by decide
    have hc := h (cut {1}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h2 : x 3 + x 4 + x 5 + x 19 + x 20 + x 21 + x 22 + x 27 + x 28 + x 29 + x 30 + x 31 + x 32 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {2}) p)) =
      {3, 4, 5, 19, 20, 21, 22, 27, 28, 29, 30, 31, 32} := by decide
    have hc := h (cut {2}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h3 : x 6 + x 7 + x 8 + x 18 + x 20 + x 21 + x 22 + x 24 + x 25 + x 26 + x 30 + x 31 + x 32 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {3}) p)) =
      {6, 7, 8, 18, 20, 21, 22, 24, 25, 26, 30, 31, 32} := by decide
    have hc := h (cut {3}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h4 : x 9 + x 10 + x 11 + x 18 + x 19 + x 21 + x 22 + x 23 + x 25 + x 26 + x 28 + x 29 + x 32 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {4}) p)) =
      {9, 10, 11, 18, 19, 21, 22, 23, 25, 26, 28, 29, 32} := by decide
    have hc := h (cut {4}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h5 : x 12 + x 13 + x 14 + x 18 + x 19 + x 20 + x 22 + x 23 + x 24 + x 26 + x 27 + x 29 + x 31 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {5}) p)) =
      {12, 13, 14, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31} := by decide
    have hc := h (cut {5}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h6 : x 15 + x 16 + x 17 + x 18 + x 19 + x 20 + x 21 + x 23 + x 24 + x 25 + x 27 + x 28 + x 30 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {6}) p)) =
      {15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 30} := by decide
    have hc := h (cut {6}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h12 : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 18 + x 27 + x 28 + x 29 + x 30 + x 31 + x 32 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {1, 2}) p)) =
      {0, 1, 2, 3, 4, 5, 18, 27, 28, 29, 30, 31, 32} := by decide
    have hc := h (cut {1, 2}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h13 : x 0 + x 1 + x 2 + x 6 + x 7 + x 8 + x 19 + x 24 + x 25 + x 26 + x 30 + x 31 + x 32 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {1, 3}) p)) =
      {0, 1, 2, 6, 7, 8, 19, 24, 25, 26, 30, 31, 32} := by decide
    have hc := h (cut {1, 3}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h14 : x 0 + x 1 + x 2 + x 9 + x 10 + x 11 + x 20 + x 23 + x 25 + x 26 + x 28 + x 29 + x 32 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {1, 4}) p)) =
      {0, 1, 2, 9, 10, 11, 20, 23, 25, 26, 28, 29, 32} := by decide
    have hc := h (cut {1, 4}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h15 : x 0 + x 1 + x 2 + x 12 + x 13 + x 14 + x 21 + x 23 + x 24 + x 26 + x 27 + x 29 + x 31 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {1, 5}) p)) =
      {0, 1, 2, 12, 13, 14, 21, 23, 24, 26, 27, 29, 31} := by decide
    have hc := h (cut {1, 5}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h16 : x 0 + x 1 + x 2 + x 15 + x 16 + x 17 + x 22 + x 23 + x 24 + x 25 + x 27 + x 28 + x 30 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {1, 6}) p)) =
      {0, 1, 2, 15, 16, 17, 22, 23, 24, 25, 27, 28, 30} := by decide
    have hc := h (cut {1, 6}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h23 : x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 20 + x 21 + x 22 + x 23 + x 30 + x 31 + x 32 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {2, 3}) p)) =
      {3, 4, 5, 6, 7, 8, 20, 21, 22, 23, 30, 31, 32} := by decide
    have hc := h (cut {2, 3}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h24 : x 3 + x 4 + x 5 + x 9 + x 10 + x 11 + x 19 + x 21 + x 22 + x 24 + x 28 + x 29 + x 32 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {2, 4}) p)) =
      {3, 4, 5, 9, 10, 11, 19, 21, 22, 24, 28, 29, 32} := by decide
    have hc := h (cut {2, 4}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h25 : x 3 + x 4 + x 5 + x 12 + x 13 + x 14 + x 19 + x 20 + x 22 + x 25 + x 27 + x 29 + x 31 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {2, 5}) p)) =
      {3, 4, 5, 12, 13, 14, 19, 20, 22, 25, 27, 29, 31} := by decide
    have hc := h (cut {2, 5}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h26 : x 3 + x 4 + x 5 + x 15 + x 16 + x 17 + x 19 + x 20 + x 21 + x 26 + x 27 + x 28 + x 30 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {2, 6}) p)) =
      {3, 4, 5, 15, 16, 17, 19, 20, 21, 26, 27, 28, 30} := by decide
    have hc := h (cut {2, 6}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h34 : x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 18 + x 21 + x 22 + x 25 + x 26 + x 27 + x 32 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {3, 4}) p)) =
      {6, 7, 8, 9, 10, 11, 18, 21, 22, 25, 26, 27, 32} := by decide
    have hc := h (cut {3, 4}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h35 : x 6 + x 7 + x 8 + x 12 + x 13 + x 14 + x 18 + x 20 + x 22 + x 24 + x 26 + x 28 + x 31 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {3, 5}) p)) =
      {6, 7, 8, 12, 13, 14, 18, 20, 22, 24, 26, 28, 31} := by decide
    have hc := h (cut {3, 5}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h36 : x 6 + x 7 + x 8 + x 15 + x 16 + x 17 + x 18 + x 20 + x 21 + x 24 + x 25 + x 29 + x 30 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {3, 6}) p)) =
      {6, 7, 8, 15, 16, 17, 18, 20, 21, 24, 25, 29, 30} := by decide
    have hc := h (cut {3, 6}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h45 : x 9 + x 10 + x 11 + x 12 + x 13 + x 14 + x 18 + x 19 + x 22 + x 23 + x 26 + x 29 + x 30 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {4, 5}) p)) =
      {9, 10, 11, 12, 13, 14, 18, 19, 22, 23, 26, 29, 30} := by decide
    have hc := h (cut {4, 5}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h46 : x 9 + x 10 + x 11 + x 15 + x 16 + x 17 + x 18 + x 19 + x 21 + x 23 + x 25 + x 28 + x 31 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {4, 6}) p)) =
      {9, 10, 11, 15, 16, 17, 18, 19, 21, 23, 25, 28, 31} := by decide
    have hc := h (cut {4, 6}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  have h56 : x 12 + x 13 + x 14 + x 15 + x 16 + x 17 + x 18 + x 19 + x 20 + x 23 + x 24 + x 27 + x 32 = k := by
    have hs : (univ.filter (fun p : Fin 33 => isBad (cut {5, 6}) p)) =
      {12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 27, 32} := by decide
    have hc := h (cut {5, 6}) (by decide)
    simpa [selectedBase, hs, Finset.sum_insert, Fin.ext_iff, add_assoc] using hc
  let total := x 18 + x 19 + x 20 + x 21 + x 22 + x 23 + x 24 + x 25 + x 26 + x 27 + x 28 + x 29 + x 30 + x 31 + x 32
  have a12 : 2 * x 18 + k = total := by
    dsimp [total]
    linear_combination h12 - h1 - h2
  have a13 : 2 * x 19 + k = total := by
    dsimp [total]
    linear_combination h13 - h1 - h3
  have a14 : 2 * x 20 + k = total := by
    dsimp [total]
    linear_combination h14 - h1 - h4
  have a15 : 2 * x 21 + k = total := by
    dsimp [total]
    linear_combination h15 - h1 - h5
  have a16 : 2 * x 22 + k = total := by
    dsimp [total]
    linear_combination h16 - h1 - h6
  have a23 : 2 * x 23 + k = total := by
    dsimp [total]
    linear_combination h23 - h2 - h3
  have a24 : 2 * x 24 + k = total := by
    dsimp [total]
    linear_combination h24 - h2 - h4
  have a25 : 2 * x 25 + k = total := by
    dsimp [total]
    linear_combination h25 - h2 - h5
  have a26 : 2 * x 26 + k = total := by
    dsimp [total]
    linear_combination h26 - h2 - h6
  have a34 : 2 * x 27 + k = total := by
    dsimp [total]
    linear_combination h34 - h3 - h4
  have a35 : 2 * x 28 + k = total := by
    dsimp [total]
    linear_combination h35 - h3 - h5
  have a36 : 2 * x 29 + k = total := by
    dsimp [total]
    linear_combination h36 - h3 - h6
  have a45 : 2 * x 30 + k = total := by
    dsimp [total]
    linear_combination h45 - h4 - h5
  have a46 : 2 * x 31 + k = total := by
    dsimp [total]
    linear_combination h46 - h4 - h6
  have a56 : 2 * x 32 + k = total := by
    dsimp [total]
    linear_combination h56 - h5 - h6
  have e19 : x 19 = x 18 := by linarith only [a12, a13]
  have e20 : x 20 = x 18 := by linarith only [a12, a14]
  have e21 : x 21 = x 18 := by linarith only [a12, a15]
  have e22 : x 22 = x 18 := by linarith only [a12, a16]
  have e23 : x 23 = x 18 := by linarith only [a12, a23]
  have e24 : x 24 = x 18 := by linarith only [a12, a24]
  have e25 : x 25 = x 18 := by linarith only [a12, a25]
  have e26 : x 26 = x 18 := by linarith only [a12, a26]
  have e27 : x 27 = x 18 := by linarith only [a12, a34]
  have e28 : x 28 = x 18 := by linarith only [a12, a35]
  have e29 : x 29 = x 18 := by linarith only [a12, a36]
  have e30 : x 30 = x 18 := by linarith only [a12, a45]
  have e31 : x 31 = x 18 := by linarith only [a12, a46]
  have e32 : x 32 = x 18 := by linarith only [a12, a56]
  have small (p : Fin 33) (hp : 18 ≤ p.val) : x p = x 18 := by
    fin_cases p <;> norm_num at hp
    all_goals first | rfl | exact e19 | exact e20 | exact e21 | exact e22 | exact e23 | exact e24 | exact e25 | exact e26 | exact e27 | exact e28 | exact e29 | exact e30 | exact e31 | exact e32
  refine ⟨small, ?_⟩
  have smallEq (p : Fin 33) (hp : 18 ≤ p.val) : x p = x 18 := small p hp
  have fixTotal : total = 15*x 18 := by
    dsimp [total]
    simp only [smallEq 19 (by decide), smallEq 20 (by decide), smallEq 21 (by decide), smallEq 22 (by decide), smallEq 23 (by decide), smallEq 24 (by decide), smallEq 25 (by decide), smallEq 26 (by decide), smallEq 27 (by decide), smallEq 28 (by decide), smallEq 29 (by decide), smallEq 30 (by decide), smallEq 31 (by decide), smallEq 32 (by decide)]
    ring
  have hk : k = 13*x 18 := by linarith only [a12, fixTotal]
  intro j
  have b1 := h1
  simp only [smallEq 23 (by decide), smallEq 24 (by decide), smallEq 25 (by decide), smallEq 26 (by decide), smallEq 27 (by decide), smallEq 28 (by decide), smallEq 29 (by decide), smallEq 30 (by decide), smallEq 31 (by decide), smallEq 32 (by decide)] at b1
  have b2 := h2
  simp only [smallEq 19 (by decide), smallEq 20 (by decide), smallEq 21 (by decide), smallEq 22 (by decide), smallEq 27 (by decide), smallEq 28 (by decide), smallEq 29 (by decide), smallEq 30 (by decide), smallEq 31 (by decide), smallEq 32 (by decide)] at b2
  have b3 := h3
  simp only [smallEq 20 (by decide), smallEq 21 (by decide), smallEq 22 (by decide), smallEq 24 (by decide), smallEq 25 (by decide), smallEq 26 (by decide), smallEq 30 (by decide), smallEq 31 (by decide), smallEq 32 (by decide)] at b3
  have b4 := h4
  simp only [smallEq 19 (by decide), smallEq 21 (by decide), smallEq 22 (by decide), smallEq 23 (by decide), smallEq 25 (by decide), smallEq 26 (by decide), smallEq 28 (by decide), smallEq 29 (by decide), smallEq 32 (by decide)] at b4
  have b5 := h5
  simp only [smallEq 19 (by decide), smallEq 20 (by decide), smallEq 22 (by decide), smallEq 23 (by decide), smallEq 24 (by decide), smallEq 26 (by decide), smallEq 27 (by decide), smallEq 29 (by decide), smallEq 31 (by decide)] at b5
  have b6 := h6
  simp only [smallEq 19 (by decide), smallEq 20 (by decide), smallEq 21 (by decide), smallEq 23 (by decide), smallEq 24 (by decide), smallEq 25 (by decide), smallEq 27 (by decide), smallEq 28 (by decide), smallEq 30 (by decide)] at b6
  have group0 : x 0 + x 1 + x 2 = 3*x 18 := by linarith only [hk, b1]
  have group1 : x 3 + x 4 + x 5 = 3*x 18 := by linarith only [hk, b2]
  have group2 : x 6 + x 7 + x 8 = 3*x 18 := by linarith only [hk, b3]
  have group3 : x 9 + x 10 + x 11 = 3*x 18 := by linarith only [hk, b4]
  have group4 : x 12 + x 13 + x 14 = 3*x 18 := by linarith only [hk, b5]
  have group5 : x 15 + x 16 + x 17 = 3*x 18 := by linarith only [hk, b6]
  fin_cases j <;> first | exact group0 | exact group1 | exact group2 | exact group3 | exact group4 | exact group5


private def selectedPath (n s : ℕ) (chosen : Edge n → Bool) (p : Fin 33) : ℤ :=
  ∑ j : Fin (len n p), if crosses n s ⟨p,j⟩ && chosen ⟨p,j⟩ then 1 else 0

private lemma selected_cost (n s : ℕ) (c : Fin 7 → Bool) (chosen : Edge n → Bool)
    (hs0 : 0 < s) (hs1 : s ≤ 2*n+1) :
    ((graph n).weight (univ.filter fun e => chosen e) (liftCut n s c) : ℤ) =
      selectedBase (selectedPath n s chosen) c := by
  rw [SignedGraph.weight, selectedBase, sum_filter, sum_filter, Nat.cast_sum, Fintype.sum_sigma]
  apply sum_congr rfl
  intro p _
  unfold selectedPath
  cases hp : isBad c p
  · simp [cut_step n s c hs0 hs1, hp]
  · simp only [cut_step n s c hs0 hs1, hp, Bool.true_and, if_true]
    apply sum_congr rfl
    intro j _
    cases chosen ⟨p,j⟩ <;> cases crosses n s ⟨p,j⟩ <;> simp

private lemma selected_nonneg (n s : ℕ) (chosen : Edge n → Bool) (p : Fin 33) :
    0 ≤ selectedPath n s chosen p := by
  apply sum_nonneg
  intro j _
  split <;> omega

private lemma selected_zero (n s : ℕ) (chosen : Edge n → Bool)
    (h0 : ∀ e : Edge n, e.1 = 18 → chosen e = false) (k : ℤ)
    (h : ∀ c : Fin 7 → Bool, baseCost c = 13 → selectedBase (selectedPath n s chosen) c = k) :
    ∀ p, selectedPath n s chosen p = 0 := by
  let x := selectedPath n s chosen
  change ∀ p, x p = 0
  have fixed : x 18 = 0 := by
    unfold x selectedPath
    simp [h0]
  obtain ⟨hs,hg⟩ := selected_rigid x k h
  intro p
  by_cases hp : 18 ≤ p.val
  · exact (hs p hp).trans fixed
  let g : Fin 6 := ⟨p.val / 3, by omega⟩
  let a : Fin 33 := ⟨3*g.val, by omega⟩
  let b : Fin 33 := ⟨3*g.val+1, by omega⟩
  let c : Fin 33 := ⟨3*g.val+2, by omega⟩
  have he : x a + x b + x c = 0 := by
    have hh := hg g
    change x a + x b + x c = 3*x 18 at hh
    rw [fixed, mul_zero] at hh
    exact hh
  have hna : 0 ≤ x a := selected_nonneg n s chosen a
  have hnb : 0 ≤ x b := selected_nonneg n s chosen b
  have hnc : 0 ≤ x c := selected_nonneg n s chosen c
  have da : x a = 0 := by omega
  have db : x b = 0 := by omega
  have dc : x c = 0 := by omega
  have hpv : p = a ∨ p = b ∨ p = c := by
    simp only [Fin.ext_iff, a, b, c, g]
    omega
  rcases hpv with h | h | h
  · simpa only [h] using da
  · simpa only [h] using db
  · simpa only [h] using dc

private lemma no_decomp (n : ℕ) : ¬ (graph n).Decomposable 13 := by
  classical
  rintro ⟨t,part,orders,ht,hord,hcrit⟩
  let reference : Edge n := ⟨18,⟨0,len_pos n 18⟩⟩
  let i0 : Fin t := ⟨0,by omega⟩
  let i1 : Fin t := ⟨1,by omega⟩
  have hd : i1 ≠ i0 := by
    intro he
    have := congrArg Fin.val he
    change (1 : ℕ) = 0 at this
    omega
  let i := if part reference = i0 then i1 else i0
  have hi : part reference ≠ i := by
    dsimp [i]
    split
    · intro he
      exact hd (he.symm.trans ‹part reference = i0›)
    · assumption
  let chosen : Edge n → Bool := fun e => decide (part e = i)
  have chosenRef (e : Edge n) (he : e.1 = 18) : chosen e = false := by
    have heq : e = reference := by
      rcases e with ⟨p,j⟩
      change p = 18 at he
      subst p
      have hl : len n 18 = 1 := len_eq_one n 18 (by decide)
      have hj : j.val = 0 := by have := j.isLt; omega
      have hj' : j = (⟨0,len_pos n 18⟩ : Fin (len n 18)) := Fin.ext hj
      subst j
      rfl
    simpa [chosen, heq] using hi
  let block (j : Fin t) := (univ : Finset (Edge n)).filter fun e => part e = j
  have block_min (color : Vert n → Bool) (hc : (graph n).weight univ color = 13) :
      (graph n).weight (block i) color = orders i := by
    have hs : (∑ j, (graph n).weight (block j) color) = 13 := by
      rw [← hc]
      exact Finset.sum_fiberwise univ part (fun e => ((graph n).IsNegative color e).toNat)
    have hb (j : Fin t) : orders j ≤ (graph n).weight (block j) color :=
      (hcrit j).2.1.1 color
    apply le_antisymm _ (hb i)
    by_contra! h
    have hh := sum_lt_sum (fun j _ => hb j) ⟨i, mem_univ i, h⟩
    omega
  have noMembers (e : Edge n) : part e ≠ i := by
    rcases e with ⟨p,j⟩
    let s := level n p j.val + 1
    have hstep := level_increases n p j.val j.isLt
    have hs0 : 0 < s := by dsimp [s]; omega
    have hs1 : s ≤ 2*n+1 := by
      rcases Nat.eq_zero_or_pos j.val with h0 | h0
      · simp [s, h0, level_zero]
      · have hu := (rank_range h0 j.isLt).2
        simp [s, level, j.isLt]
        omega
    have hconst : ∀ c : Fin 7 → Bool, baseCost c = 13 →
          selectedBase (selectedPath n s chosen) c = (orders i : ℤ) := by
      intro c hc
      rw [← selected_cost n s c chosen hs0 hs1]
      have hh := block_min (liftCut n s c) ((lift_cost n s c hs0 hs1).trans hc)
      simpa [chosen, block] using congrArg (fun k : ℕ => (k : ℤ)) hh
    have hz := selected_zero n s chosen chosenRef (orders i) hconst p
    intro hp
    have hl : level n p j.val < s := by dsimp [s]; omega
    have hr : s ≤ level n p (j.val+1) := by dsimp [s]; omega
    have hle : (if crosses n s ⟨p,j⟩ && chosen ⟨p,j⟩ then (1 : ℤ) else 0) ≤
        selectedPath n s chosen p :=
      single_le_sum
        (f := fun q : Fin (len n p) => if crosses n s ⟨p,q⟩ && chosen ⟨p,q⟩ then (1 : ℤ) else 0)
        (fun q _ => by split <;> omega) (mem_univ j)
    simp [crosses, hl, hr, chosen, hp, hz] at hle
  obtain ⟨c,hc⟩ := (hcrit i).2.1.2
  have hempty : block i = ∅ := by
    ext e
    simp [block, noMembers]
  change (graph n).weight (block i) c = orders i at hc
  rw [hempty] at hc
  simp [SignedGraph.weight] at hc
  have := (hcrit i).1
  omega


private def Adj {n : ℕ} (v w : Vert n) : Prop := ∃ e, (graph n).Joins e v w

private lemma adj_symm {n : ℕ} {v w : Vert n} (h : Adj v w) : Adj w v := by
  rcases h with ⟨e,he⟩
  exact ⟨e,he.symm⟩

private lemma path_adj (n : ℕ) (p : Fin 33) (j : ℕ) (hj : j < len n p) :
    Adj (vertex n p j) (vertex n p (j+1)) :=
  ⟨⟨p,⟨j,hj⟩⟩, Or.inl ⟨rfl,rfl⟩⟩

private lemma plain_adj (n : ℕ) (p : Fin 33) (hp : 3 ≤ p.val) :
    Adj (Sum.inl (start p) : Vert n) (Sum.inl (finish p)) := by
  have h := len_eq_one n p (by omega)
  have h' := path_adj n p 0 (len_pos n p)
  simpa [vertex, h] using h'

private lemma chain_shape (n j : ℕ) : vertex n 0 j =
    (if j0 : j = 0 then .inl 0 else if h : j < 2*n+1 then
      .inr ⟨j-1,by omega⟩ else .inl 1) := by
  have hl : len n 0 = 2*n+1 := by simp [len]
  by_cases h0 : j = 0
  · simp only [vertex, h0, dif_pos, show start 0 = 0 from rfl]
  · by_cases hj : j < 2*n+1
    · have h : j < len n 0 := by rwa [hl]
      simp only [vertex, dif_neg h0, dif_pos h, dif_pos hj, rank, if_pos rfl, if_true]
    · have h : ¬ j < len n 0 := by rwa [hl]
      simp only [vertex, dif_neg h0, dif_neg h, dif_neg hj, show finish 0 = 1 from rfl]

private lemma chain_inj (n : ℕ) (a b : ℕ) (ha : a ≤ 2*n+1) (hb : b ≤ 2*n+1)
    (he : vertex n 0 a = vertex n 0 b) : a = b := by
  rw [chain_shape, chain_shape] at he
  by_cases ea : a = 0 <;> by_cases eb : b = 0 <;>
    by_cases la : a < 2*n+1 <;> by_cases lb : b < 2*n+1
  all_goals first | omega | (simp [ea, eb, la, lb] at he <;> omega)

private lemma on_chain (n : ℕ) (p : Fin 33) (hp : p.val < 3) (j : ℕ) :
    vertex n p j = vertex n 0 (level n p j) := by
  obtain ⟨hstart,hfinish⟩ := ladder_endpoints p hp
  rw [chain_shape]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [level_zero, vertex, hstart, dite_true]
  have hj0 : j ≠ 0 := by omega
  by_cases hlt : j < len n p
  · obtain ⟨ha,hb⟩ := rank_range hj hlt
    simp only [level, if_pos hlt, vertex, dif_neg hj0, dif_pos hlt, dif_neg ha.ne',
      dif_pos (show rank p j < 2*n+1 by omega)]
  · simp only [level, if_neg hlt, vertex, dif_neg hj0, dif_neg hlt, hfinish,
      dif_neg (show 2*n+1 ≠ 0 by omega), dif_neg (lt_irrefl _)]

private lemma chain_ne (n : ℕ) (a b : ℕ) (ha : a ≤ 2*n+1) (hb : b ≤ 2*n+1)
    (hne : a ≠ b) : vertex n 0 a ≠ vertex n 0 b :=
  fun he => hne (chain_inj n a b ha hb he)

private def threeNeighbors {n : ℕ} (v : Vert n) : Prop :=
  ∃ x y z : Vert n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Adj v x ∧ Adj v y ∧ Adj v z

private lemma core_neighbors (n : ℕ) (v : Fin 7) : threeNeighbors (Sum.inl v : Vert n) := by
  have h3 : Adj (Sum.inl 0 : Vert n) (Sum.inl 2) := plain_adj n 3 (by decide)
  have h6 : Adj (Sum.inl 0 : Vert n) (Sum.inl 3) := plain_adj n 6 (by decide)
  have h9 : Adj (Sum.inl 0 : Vert n) (Sum.inl 4) := plain_adj n 9 (by decide)
  have h18 : Adj (Sum.inl 1 : Vert n) (Sum.inl 2) := plain_adj n 18 (by decide)
  have h19 : Adj (Sum.inl 1 : Vert n) (Sum.inl 3) := plain_adj n 19 (by decide)
  have h20 : Adj (Sum.inl 1 : Vert n) (Sum.inl 4) := plain_adj n 20 (by decide)
  have h21 : Adj (Sum.inl 1 : Vert n) (Sum.inl 5) := plain_adj n 21 (by decide)
  have h22 : Adj (Sum.inl 1 : Vert n) (Sum.inl 6) := plain_adj n 22 (by decide)
  have h23 : Adj (Sum.inl 2 : Vert n) (Sum.inl 3) := plain_adj n 23 (by decide)
  have h24 : Adj (Sum.inl 2 : Vert n) (Sum.inl 4) := plain_adj n 24 (by decide)
  have h25 : Adj (Sum.inl 2 : Vert n) (Sum.inl 5) := plain_adj n 25 (by decide)
  have h26 : Adj (Sum.inl 2 : Vert n) (Sum.inl 6) := plain_adj n 26 (by decide)
  have h27 : Adj (Sum.inl 3 : Vert n) (Sum.inl 4) := plain_adj n 27 (by decide)
  have h28 : Adj (Sum.inl 3 : Vert n) (Sum.inl 5) := plain_adj n 28 (by decide)
  have h29 : Adj (Sum.inl 3 : Vert n) (Sum.inl 6) := plain_adj n 29 (by decide)
  fin_cases v
  · exact ⟨.inl 2,.inl 3,.inl 4,by simp,by simp,by simp,h3,h6,h9⟩
  · exact ⟨.inl 2,.inl 3,.inl 4,by simp,by simp,by simp,h18,h19,h20⟩
  · exact ⟨.inl 1,.inl 3,.inl 4,by simp,by simp,by simp,adj_symm h18,h23,h24⟩
  · exact ⟨.inl 1,.inl 2,.inl 4,by simp,by simp,by simp,adj_symm h19,adj_symm h23,h27⟩
  · exact ⟨.inl 1,.inl 2,.inl 3,by simp,by simp,by simp,adj_symm h20,adj_symm h24,adj_symm h27⟩
  · exact ⟨.inl 1,.inl 2,.inl 3,by simp,by simp,by simp,adj_symm h21,adj_symm h25,adj_symm h28⟩
  · exact ⟨.inl 1,.inl 2,.inl 3,by simp,by simp,by simp,adj_symm h22,adj_symm h26,adj_symm h29⟩

private lemma ladder_neighbors (n : ℕ) (i : Fin (2*n)) : threeNeighbors (Sum.inr i : Vert n) := by
  let r := i.val + 1
  have hr : 0 < r ∧ r ≤ 2*n := by have := i.isLt; dsimp [r]; omega
  have hir : vertex n 0 r = Sum.inr i := by
    have h : r < len n 0 := by simp [len]; omega
    simp [vertex, hr.1.ne', h, rank, r]
  have hprev : Adj (Sum.inr i : Vert n) (vertex n 0 (r-1)) := by
    have h := path_adj n 0 (r-1) (by simp [len]; omega)
    rw [show r-1+1=r by omega, hir] at h
    exact adj_symm h
  have hnext : Adj (Sum.inr i : Vert n) (vertex n 0 (r+1)) := by
    have h := path_adj n 0 r (by simp [len]; omega)
    rwa [hir] at h
  have hdist : vertex n 0 (r-1) ≠ vertex n 0 (r+1) :=
    chain_ne n _ _ (by omega) (by omega) (by omega)
  by_cases hrEven : r % 2 = 0
  · let j := r / 2
    have hj : 0 < j ∧ j ≤ n := by dsimp [j]; omega
    have hp : j-1 < len n 1 := by simp [len]; omega
    have hc0 : level n 1 (j-1) = r-2 := by
      simp [level, hp, rank]; dsimp [j]; omega
    have hc1 : level n 1 (j-1+1) = r := by
      have hh : j-1+1 < len n 1 := by simp [len]; omega
      simp [level, hh, rank]; dsimp [j]; omega
    have ha := path_adj n 1 (j-1) hp
    rw [on_chain n 1 (by decide), on_chain n 1 (by decide), hc0, hc1, hir] at ha
    refine ⟨vertex n 0 (r-1),vertex n 0 (r+1),vertex n 0 (r-2),hdist,?_,?_,hprev,hnext,
      adj_symm ha⟩
    · exact chain_ne n _ _ (by omega) (by omega) (by omega)
    · exact chain_ne n _ _ (by omega) (by omega) (by omega)
  · let j := (r+1) / 2
    have hj : 0 < j ∧ j ≤ n := by dsimp [j]; omega
    have hp : j < len n 2 := by simp [len]; omega
    have hc0 : level n 2 j = r := by simp [level, hp, rank]; dsimp [j]; omega
    have hc1 : level n 2 (j+1) = r+2 := by
      by_cases h : j+1 < len n 2
      · simp [level, h, rank]; dsimp [j]; omega
      · have h' : j+1 ≥ n+1 := by simpa [len] using h
        simp [level, h]; dsimp [j] at *; omega
    have ha := path_adj n 2 j hp
    rw [on_chain n 2 (by decide), on_chain n 2 (by decide), hc0, hc1, hir] at ha
    have hr' : r+2 ≤ 2*n+1 := by omega
    refine ⟨vertex n 0 (r-1),vertex n 0 (r+1),vertex n 0 (r+2),hdist,?_,?_,hprev,hnext,ha⟩
    · exact chain_ne n _ _ (by omega) hr' (by omega)
    · exact chain_ne n _ _ (by omega) hr' (by omega)

private lemma degree_three (n : ℕ) (v : Vert n) : threeNeighbors v :=
  Sum.rec (core_neighbors n) (ladder_neighbors n) v

private lemma no_isolated (n : ℕ) (v : Vert n) : ∃ e, (graph n).Incident v e := by
  obtain ⟨x,_,_,_,_,_,⟨e,h⟩,_,_⟩ := degree_three n v
  rcases h with h | h
  · exact ⟨e,Or.inl h.1⟩
  · exact ⟨e,Or.inr h.2⟩

private lemma irreducible (n : ℕ) : (graph n).Irreducible := by
  rintro ⟨v,x,y,A,B,a,b,hvx,hvy,_,_,_,hA,hB,hall⟩
  have limit (w : Vert n) (hw : Adj v w) : w = x ∨ w = y := by
    obtain ⟨e,he⟩ := hw
    have he' : (graph n).Incident v e := by
      rcases he with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
    rcases hall e he' with h | h
    · left
      have h' := (hA e h).1
      rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
        rcases h' with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> grind
    · right
      have h' := (hB e h).1
      rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
        rcases h' with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> grind
  obtain ⟨x',y',z',hxy,hxz,hyz,ha,hb,hc⟩ := degree_three n v
  rcases limit x' ha with h | h <;> rcases limit y' hb with h' | h' <;>
    rcases limit z' hc with h'' | h'' <;> grind

end SignedLadder

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2304_10243.main) := by
  intro h
  obtain ⟨bound,hbound⟩ := h 13 (by decide)
  let n := bound+1
  have hsize := hbound (SignedLadder.Vert n) (SignedLadder.Edge n) (SignedLadder.graph n)
    (SignedLadder.no_isolated n) (SignedLadder.irreducible n)
    (SignedLadder.critical n) (SignedLadder.no_decomp n)
  have hv : Fintype.card (SignedLadder.Vert n) = 7+2*n := by
    simp [SignedLadder.Vert]
  omega
