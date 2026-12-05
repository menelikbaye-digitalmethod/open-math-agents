import OMAReductions.R_oeis_a227036_R1

/-!
# Proof of `oeis-a227036.R1.H3`

Proves the inhomogeneous recurrence for the number of complete unit squares enclosed by the
`n`-th Harter–Heighway dragon curve:
`((squares (n + 3)).card : ℤ) = (squares (n + 2)).card + 2 * (squares n).card + 2 ^ n - 1`.

Using the Davis–Knuth `(1 + i)` subdivision (`f ∈ dragonEdges (n + 1) ↔ parentEdge f ∈ dragonEdges n`)
and the 2-to-1 square map `parentSq` with inverses `child1, child2`, every unit square `P` of `ℤ²`
(none of which is pinched or of class `LA`) maps its 4-bit edge pattern deterministically onto the
edge patterns of `child1 P` and `child2 P`. Counting classes `S, A, B, LB, U` and aligned edge-sides
gives the exact recurrence system:
- `S(n + 1) = 2 * S(n) + A(n)`
- `A(n + 1) = B(n)`
- `B(n + 1) = B(n) + LB(n)`
- `LB(n + 1) = A(n) + U(n)`
- `2 * S(n) + A(n) + 2 * B(n) + LB(n) + U(n) = 2 ^ n`

Eliminating `A, B, LB, U` gives `S(n + 4) - 2*S(n + 3) + S(n + 2) - 2*S(n + 1) + 2*S(n) = 2 ^ n`,
which telescopes from `n = 0` (`S(3) = S(2) = S(0) = 0`) to `H3`.
-/

-- Step oeis-a227036.R1.H3: hypothesis H3 of reduction oeis-a227036.R1
-- Credit: @tomduenas

namespace DragonH3Proof

open OMA.S_oeis_a227036 Finset

private def sqEdge (s : ℤ × ℤ) : Fin 4 → GridEdge
  | 0 => .horiz s.1 s.2
  | 1 => .horiz s.1 (s.2 + 1)
  | 2 => .vert s.1 s.2
  | 3 => .vert (s.1 + 1) s.2

private def interleave (b : Bool) : List Bool → List Bool
  | [] => [b]
  | t :: ts => b :: t :: interleave (!b) ts

private lemma interleave_append (b : Bool) (l₁ : List Bool) (t : Bool) (l₂ : List Bool) :
    interleave b (l₁ ++ t :: l₂) =
      interleave b l₁ ++ t :: interleave (if l₁.length % 2 = 0 then !b else b) l₂ := by
  induction l₁ generalizing b with
  | nil => simp [interleave]
  | cons x xs ih =>
    simp only [List.cons_append, interleave, List.length_cons]
    rw [ih (!b)]
    congr 2
    by_cases h : xs.length % 2 = 0
    · have h1 : (xs.length + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (xs.length + 1) % 2 = 0 := by omega
      simp [h, h1]

private lemma interleave_snoc (b : Bool) (l : List Bool) (t : Bool) :
    interleave b (l ++ [t]) =
      interleave b l ++ [t, if l.length % 2 = 0 then !b else b] := by
  simpa [interleave] using interleave_append b l t []

private lemma interleave_reverse_map (b : Bool) (l : List Bool) :
    (interleave b l).reverse.map (! ·) =
      interleave (if l.length % 2 = 0 then !b else b) (l.reverse.map (! ·)) := by
  induction l generalizing b with
  | nil => simp [interleave]
  | cons x xs ih =>
    simp only [interleave, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, List.length_cons]
    rw [ih (!b), interleave_snoc]
    simp only [List.length_map, List.length_reverse]
    by_cases h : xs.length % 2 = 0
    · have h1 : (xs.length + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (xs.length + 1) % 2 = 0 := by omega
      simp [h, h1]

private lemma dragonTurns_succ_eq_interleave (n : ℕ) :
    dragonTurns (n + 1) = interleave true (dragonTurns n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs =>
      unfold dragonTurns
      rw [ih, interleave_reverse_map]
    conv_rhs =>
      unfold dragonTurns
      rw [List.append_assoc, List.singleton_append, interleave_append]
    simp only [List.append_assoc, List.singleton_append]

private def T (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - p.2, p.1 + p.2)

private def subdivideDir (b : Bool) (d : ℤ × ℤ) : ℤ × ℤ :=
  if b then d else (-d.2, d.1)

private def parentEdge : GridEdge → GridEdge
  | GridEdge.horiz a b =>
    if b % 2 = 0 then
      GridEdge.horiz ((a + b) / 2) ((b - a) / 2)
    else
      GridEdge.vert ((a + b + 1) / 2) ((b - a - 1) / 2)
  | GridEdge.vert a b =>
    if a % 2 ≠ 0 then
      GridEdge.horiz ((a + b) / 2) ((b - a + 1) / 2)
    else
      GridEdge.vert ((a + b + 1) / 2) ((b - a) / 2)

private def validState (b : Bool) (p d : ℤ × ℤ) : Prop :=
  (b = true ∧ (p.1 + p.2) % 2 = 0 ∧ (d = (1, 0) ∨ d = (-1, 0))) ∨
  (b = false ∧ (p.1 + p.2) % 2 = 1 ∧ (d = (0, 1) ∨ d = (0, -1)))

private lemma validState_step {b t : Bool} {p d : ℤ × ℤ} (h : validState b p d) :
    validState (!b) (p.1 + d.1, p.2 + d.2) (if t then (-d.2, d.1) else (d.2, -d.1)) := by
  rcases h with ⟨rfl, hp, rfl | rfl⟩ | ⟨rfl, hp, rfl | rfl⟩
  · cases t <;> right <;> refine ⟨rfl, by omega, by simp⟩
  · cases t <;> right <;> refine ⟨rfl, by omega, by simp⟩
  · cases t <;> left <;> refine ⟨rfl, by omega, by simp⟩
  · cases t <;> left <;> refine ⟨rfl, by omega, by simp⟩

private lemma parentEdge_first {b : Bool} {p d : ℤ × ℤ} (h : validState b p d) :
    parentEdge (stepEdge (T p) (subdivideDir b d)) = stepEdge p d := by
  obtain ⟨x, y⟩ := p
  rcases h with ⟨rfl, hp, rfl | rfl⟩ | ⟨rfl, hp, rfl | rfl⟩ <;>
    (simp [T, subdivideDir, stepEdge, parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))

private lemma parentEdge_second {b : Bool} {p d : ℤ × ℤ} (h : validState b p d) :
    let d0 := subdivideDir b d
    let p1 := ((T p).1 + d0.1, (T p).2 + d0.2)
    let d1 := if b then (-d0.2, d0.1) else (d0.2, -d0.1)
    parentEdge (stepEdge p1 d1) = stepEdge p d := by
  obtain ⟨x, y⟩ := p
  rcases h with ⟨rfl, hp, rfl | rfl⟩ | ⟨rfl, hp, rfl | rfl⟩ <;>
    (simp [T, subdivideDir, stepEdge, parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))

private lemma first_ne_second {b : Bool} {p d : ℤ × ℤ} (h : validState b p d) :
    let d0 := subdivideDir b d
    let p1 := ((T p).1 + d0.1, (T p).2 + d0.2)
    let d1 := if b then (-d0.2, d0.1) else (d0.2, -d0.1)
    stepEdge (T p) d0 ≠ stepEdge p1 d1 := by
  obtain ⟨x, y⟩ := p
  rcases h with ⟨rfl, _, rfl | rfl⟩ | ⟨rfl, _, rfl | rfl⟩ <;>
    simp [T, subdivideDir, stepEdge]

private lemma parentEdge_preimage {b : Bool} {p d : ℤ × ℤ} {f : GridEdge}
    (h : validState b p d) (hf : parentEdge f = stepEdge p d) :
    let d0 := subdivideDir b d
    let p1 := ((T p).1 + d0.1, (T p).2 + d0.2)
    let d1 := if b then (-d0.2, d0.1) else (d0.2, -d0.1)
    f = stepEdge (T p) d0 ∨ f = stepEdge p1 d1 := by
  obtain ⟨x, y⟩ := p
  cases f with
  | horiz a c =>
    rcases h with ⟨rfl, hp, rfl | rfl⟩ | ⟨rfl, hp, rfl | rfl⟩ <;>
      (simp only [T, subdivideDir, stepEdge, parentEdge, ↓reduceIte, Bool.false_eq_true,
        neg_zero, neg_neg] at hf ⊢;
       split_ifs at hf <;> (simp_all; try exact ⟨by omega, by omega⟩))
  | vert a c =>
    rcases h with ⟨rfl, hp, rfl | rfl⟩ | ⟨rfl, hp, rfl | rfl⟩ <;>
      (simp only [T, subdivideDir, stepEdge, parentEdge, ↓reduceIte, Bool.false_eq_true,
        neg_zero, neg_neg] at hf ⊢;
       split_ifs at hf <;> (simp_all; try exact ⟨by omega, by omega⟩))

private lemma mem_traceEdges_interleave_iff :
    ∀ (ts : List Bool) (b : Bool) (p d : ℤ × ℤ), validState b p d →
      ∀ f : GridEdge,
        f ∈ traceEdges (T p) (subdivideDir b d) (interleave b ts) ↔
        parentEdge f ∈ traceEdges p d ts := by
  intro ts
  induction ts with
  | nil =>
    intro b p d h f
    simp only [interleave, traceEdges, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact parentEdge_first h
      · exact parentEdge_second h
    · intro hf
      exact parentEdge_preimage h hf
  | cons t ts ih =>
    intro b p d h f
    simp only [interleave, traceEdges, List.mem_cons]
    have hpos :
        let d0 := subdivideDir b d
        let p1 := ((T p).1 + d0.1, (T p).2 + d0.2)
        let d1 := if b then (-d0.2, d0.1) else (d0.2, -d0.1)
        (p1.1 + d1.1, p1.2 + d1.2) = T (p.1 + d.1, p.2 + d.2) ∧
        (if t then (-d1.2, d1.1) else (d1.2, -d1.1)) =
          subdivideDir (!b) (if t then (-d.2, d.1) else (d.2, -d.1)) := by
      obtain ⟨x, y⟩ := p
      rcases h with ⟨rfl, _, rfl | rfl⟩ | ⟨rfl, _, rfl | rfl⟩ <;>
        cases t <;> simp [T, subdivideDir] <;> omega
    rcases hpos with ⟨hp2, hd2⟩
    dsimp only at hp2 hd2
    rw [hp2, hd2, ih (!b) (p.1 + d.1, p.2 + d.2) (if t then (-d.2, d.1) else (d.2, -d.1))
      (validState_step h) f]
    constructor
    · rintro (rfl | rfl | hmem)
      · exact Or.inl (parentEdge_first h)
      · exact Or.inl (parentEdge_second h)
      · exact Or.inr hmem
    · rintro (hf | hmem)
      · rcases parentEdge_preimage h hf with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr hmem)

private lemma mem_dragonEdges_succ_iff (n : ℕ) (f : GridEdge) :
    f ∈ dragonEdges (n + 1) ↔ parentEdge f ∈ dragonEdges n := by
  simp only [dragonEdges, List.mem_toFinset]
  rw [dragonTurns_succ_eq_interleave]
  have hvalid : validState true (0, 0) (1, 0) := Or.inl ⟨rfl, by decide, Or.inl rfl⟩
  simpa [T, subdivideDir] using
    mem_traceEdges_interleave_iff (dragonTurns n) true (0, 0) (1, 0) hvalid f

private lemma traceEdges_interleave_map_parent :
    ∀ (ts : List Bool) (b : Bool) (p d : ℤ × ℤ), validState b p d →
      (traceEdges (T p) (subdivideDir b d) (interleave b ts)).map parentEdge =
        (traceEdges p d ts).flatMap (fun e => [e, e]) := by
  intro ts
  induction ts with
  | nil =>
    intro b p d h
    simp only [interleave, traceEdges, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [parentEdge_first h, parentEdge_second h]
  | cons t ts ih =>
    intro b p d h
    simp only [interleave, traceEdges, List.map_cons, List.flatMap_cons, List.cons_append,
      List.nil_append]
    rw [parentEdge_first h, parentEdge_second h]
    congr 2
    have hpos :
        let d0 := subdivideDir b d
        let p1 := ((T p).1 + d0.1, (T p).2 + d0.2)
        let d1 := if b then (-d0.2, d0.1) else (d0.2, -d0.1)
        (p1.1 + d1.1, p1.2 + d1.2) = T (p.1 + d.1, p.2 + d.2) ∧
        (if t then (-d1.2, d1.1) else (d1.2, -d1.1)) =
          subdivideDir (!b) (if t then (-d.2, d.1) else (d.2, -d.1)) := by
      obtain ⟨x, y⟩ := p
      rcases h with ⟨rfl, _, rfl | rfl⟩ | ⟨rfl, _, rfl | rfl⟩ <;>
        cases t <;> simp [T, subdivideDir] <;> omega
    rcases hpos with ⟨hp2, hd2⟩
    dsimp only at hp2 hd2
    rw [hp2, hd2]
    exact ih (!b) (p.1 + d.1, p.2 + d.2) (if t then (-d.2, d.1) else (d.2, -d.1))
      (validState_step h)

private lemma traceEdges_interleave_nodup :
    ∀ (ts : List Bool) (b : Bool) (p d : ℤ × ℤ), validState b p d →
      (traceEdges p d ts).Nodup →
      (traceEdges (T p) (subdivideDir b d) (interleave b ts)).Nodup := by
  intro ts
  induction ts with
  | nil =>
    intro b p d h _
    simp only [interleave, traceEdges, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true]
    exact first_ne_second h
  | cons t ts ih =>
    intro b p d h hnodup
    simp only [traceEdges, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, htail_nodup⟩
    simp only [interleave, traceEdges, List.nodup_cons]
    have hpos :
        let d0 := subdivideDir b d
        let p1 := ((T p).1 + d0.1, (T p).2 + d0.2)
        let d1 := if b then (-d0.2, d0.1) else (d0.2, -d0.1)
        (p1.1 + d1.1, p1.2 + d1.2) = T (p.1 + d.1, p.2 + d.2) ∧
        (if t then (-d1.2, d1.1) else (d1.2, -d1.1)) =
          subdivideDir (!b) (if t then (-d.2, d.1) else (d.2, -d.1)) := by
      obtain ⟨x, y⟩ := p
      rcases h with ⟨rfl, _, rfl | rfl⟩ | ⟨rfl, _, rfl | rfl⟩ <;>
        cases t <;> simp [T, subdivideDir] <;> omega
    rcases hpos with ⟨hp2, hd2⟩
    dsimp only at hp2 hd2
    rw [hp2, hd2]
    have hstep := validState_step (t := t) h
    have hmap := traceEdges_interleave_map_parent ts (!b) (p.1 + d.1, p.2 + d.2)
      (if t then (-d.2, d.1) else (d.2, -d.1)) hstep
    have hnot_in_tail : ∀ e, parentEdge e = stepEdge p d →
        e ∉ traceEdges (T (p.1 + d.1, p.2 + d.2))
          (subdivideDir (!b) (if t then (-d.2, d.1) else (d.2, -d.1))) (interleave (!b) ts) := by
      intro e he hmem
      have hm : parentEdge e ∈ (traceEdges (T (p.1 + d.1, p.2 + d.2))
          (subdivideDir (!b) (if t then (-d.2, d.1) else (d.2, -d.1)))
          (interleave (!b) ts)).map parentEdge := List.mem_map.mpr ⟨e, hmem, rfl⟩
      rw [hmap, he, List.mem_flatMap] at hm
      obtain ⟨e', he', hpair⟩ := hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hpair
      exact hnotmem (hpair ▸ he')
    refine ⟨?_, ?_, ih (!b) (p.1 + d.1, p.2 + d.2)
      (if t then (-d.2, d.1) else (d.2, -d.1)) hstep htail_nodup⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨first_ne_second h, hnot_in_tail _ (parentEdge_first h)⟩
    · exact hnot_in_tail _ (parentEdge_second h)

private lemma dragonEdges_card (n : ℕ) : (dragonEdges n).card = 2 ^ n := by
  have hnodup : (traceEdges (0, 0) (1, 0) (dragonTurns n)).Nodup := by
    induction n with
    | zero => simp [dragonTurns, traceEdges]
    | succ n ih =>
      rw [dragonTurns_succ_eq_interleave]
      have hvalid : validState true (0, 0) (1, 0) := Or.inl ⟨rfl, by decide, Or.inl rfl⟩
      simpa [T, subdivideDir] using
        traceEdges_interleave_nodup (dragonTurns n) true (0, 0) (1, 0) hvalid ih
  have hlen_trace : ∀ p d ts, (traceEdges p d ts).length = ts.length + 1 := by
    intro p d ts
    induction ts generalizing p d with
    | nil => rfl
    | cons t ts ih => simp [traceEdges, ih, Nat.add_comm]
  have hlen_turns : ∀ k, (dragonTurns k).length + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [dragonTurns, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_reverse, pow_succ]
      omega
  unfold dragonEdges
  rw [List.toFinset_card_of_nodup hnodup, hlen_trace, hlen_turns]

private def parentSq (s : ℤ × ℤ) : ℤ × ℤ :=
  if s.1 % 2 = 0 then
    if s.2 % 2 = 0 then ((s.1 + s.2) / 2, (s.2 - s.1) / 2)
    else ((s.1 + s.2 + 1) / 2, (s.2 - s.1 - 1) / 2)
  else
    if s.2 % 2 = 0 then ((s.1 + s.2 - 1) / 2, (s.2 - s.1 - 1) / 2)
    else ((s.1 + s.2) / 2, (s.2 - s.1 - 2) / 2)

private def child1 (P : ℤ × ℤ) : ℤ × ℤ :=
  if (P.1 + P.2) % 2 = 0 then (P.1 - P.2, P.1 + P.2)
  else (P.1 - P.2 - 1, P.1 + P.2)

private def child2 (P : ℤ × ℤ) : ℤ × ℤ :=
  if (P.1 + P.2) % 2 = 0 then (P.1 - P.2 - 1, P.1 + P.2 + 1)
  else (P.1 - P.2, P.1 + P.2 + 1)

private lemma parentSq_child1 (P : ℤ × ℤ) : parentSq (child1 P) = P := by
  obtain ⟨x, y⟩ := P; simp only [child1, parentSq]; split_ifs <;> (ext <;> omega)

private lemma parentSq_child2 (P : ℤ × ℤ) : parentSq (child2 P) = P := by
  obtain ⟨x, y⟩ := P; simp only [child2, parentSq]; split_ifs <;> (ext <;> omega)

private lemma child1_ne_child2 (P Q : ℤ × ℤ) : child1 P ≠ child2 Q := by
  obtain ⟨x, y⟩ := P; obtain ⟨u, v⟩ := Q
  simp only [child1, child2]
  split_ifs <;> intro h <;> have h1 := congrArg Prod.fst h <;> omega

private lemma child1_inj : Function.Injective child1 :=
  Function.LeftInverse.injective parentSq_child1

private lemma child2_inj : Function.Injective child2 :=
  Function.LeftInverse.injective parentSq_child2

private lemma child_eq_or (s : ℤ × ℤ) : s = child1 (parentSq s) ∨ s = child2 (parentSq s) := by
  obtain ⟨a, b⟩ := s
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · left; simp [parentSq, child1, ha, hb]; split_ifs <;> (ext <;> omega)
  · left; simp [parentSq, child1, ha, hb]; split_ifs <;> (ext <;> omega)
  · right; simp [parentSq, child2, ha, hb]; split_ifs <;> (ext <;> omega)
  · right; simp [parentSq, child2, ha, hb]; split_ifs <;> (ext <;> omega)

private def touched (n : ℕ) : Finset (ℤ × ℤ) :=
  (dragonEdges n).image side1 ∪ (dragonEdges n).image side2

private lemma mem_touched_of_edge {n : ℕ} {s : ℤ × ℤ} {i : Fin 4}
    (h : sqEdge s i ∈ dragonEdges n) : s ∈ touched n := by
  obtain ⟨x, y⟩ := s
  fin_cases i
  · exact mem_union_left _ (mem_image.mpr ⟨.horiz x y, h, rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨.horiz x (y + 1), h, by simp [side2]⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨.vert x y, h, rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨.vert (x + 1) y, h, by simp [side2]⟩)

private def isEvenSq (s : ℤ × ℤ) : Bool := decide ((s.1 + s.2) % 2 = 0)

private lemma isEvenSq_child1 (P : ℤ × ℤ) : isEvenSq (child1 P) = isEvenSq P := by
  obtain ⟨x, y⟩ := P
  simp only [isEvenSq, child1]
  by_cases h : (x + y) % 2 = 0
  · simp only [h, ↓reduceIte, decide_true, decide_eq_true_eq]; omega
  · simp only [h, ↓reduceIte, decide_false, decide_eq_false_iff_not]; omega

private lemma isEvenSq_child2 (P : ℤ × ℤ) : isEvenSq (child2 P) = isEvenSq P := by
  obtain ⟨x, y⟩ := P
  simp only [isEvenSq, child2]
  by_cases h : (x + y) % 2 = 0
  · simp only [h, ↓reduceIte, decide_true, decide_eq_true_eq]; omega
  · simp only [h, ↓reduceIte, decide_false, decide_eq_false_iff_not]; omega

private def sqBits (n : ℕ) (s : ℤ × ℤ) : Bool × Bool × Bool × Bool :=
  (decide (sqEdge s 0 ∈ dragonEdges n),
   decide (sqEdge s 1 ∈ dragonEdges n),
   decide (sqEdge s 2 ∈ dragonEdges n),
   decide (sqEdge s 3 ∈ dragonEdges n))

private lemma parentEdge_child1_edges (P : ℤ × ℤ) :
    ((P.1 + P.2) % 2 = 0 →
      parentEdge (sqEdge (child1 P) 0) = sqEdge P 0 ∧
      parentEdge (sqEdge (child1 P) 1) = sqEdge P 3 ∧
      parentEdge (sqEdge (child1 P) 2) = sqEdge P 2 ∧
      parentEdge (sqEdge (child1 P) 3) = sqEdge P 0) ∧
    ((P.1 + P.2) % 2 ≠ 0 →
      parentEdge (sqEdge (child1 P) 0) = sqEdge P 2 ∧
      parentEdge (sqEdge (child1 P) 1) = sqEdge P 1 ∧
      parentEdge (sqEdge (child1 P) 2) = sqEdge P 2 ∧
      parentEdge (sqEdge (child1 P) 3) = sqEdge P 0) := by
  obtain ⟨x, y⟩ := P
  constructor <;> intro h <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ((simp [child1, h, sqEdge, parentEdge]; try split_ifs) <;> first | omega | (congr 1 <;> omega))

private lemma parentEdge_child2_edges (P : ℤ × ℤ) :
    ((P.1 + P.2) % 2 = 0 →
      parentEdge (sqEdge (child2 P) 0) = sqEdge P 2 ∧
      parentEdge (sqEdge (child2 P) 1) = sqEdge P 1 ∧
      parentEdge (sqEdge (child2 P) 2) = sqEdge P 1 ∧
      parentEdge (sqEdge (child2 P) 3) = sqEdge P 3) ∧
    ((P.1 + P.2) % 2 ≠ 0 →
      parentEdge (sqEdge (child2 P) 0) = sqEdge P 0 ∧
      parentEdge (sqEdge (child2 P) 1) = sqEdge P 3 ∧
      parentEdge (sqEdge (child2 P) 2) = sqEdge P 1 ∧
      parentEdge (sqEdge (child2 P) 3) = sqEdge P 3) := by
  obtain ⟨x, y⟩ := P
  constructor <;> intro h <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [child2, h, sqEdge, parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))

private lemma sqBits_child1 (n : ℕ) (P : ℤ × ℤ) :
    sqBits (n + 1) (child1 P) =
      let p := sqBits n P
      if isEvenSq P then (p.1, p.2.2.2, p.2.2.1, p.1) else (p.2.2.1, p.2.1, p.2.2.1, p.1) := by
  simp only [sqBits, mem_dragonEdges_succ_iff, isEvenSq]
  by_cases h : (P.1 + P.2) % 2 = 0
  · obtain ⟨h0, h1, h2, h3⟩ := (parentEdge_child1_edges P).1 h
    simp [h, h0, h1, h2, h3]
  · obtain ⟨h0, h1, h2, h3⟩ := (parentEdge_child1_edges P).2 h
    simp [h, h0, h1, h2, h3]

private lemma sqBits_child2 (n : ℕ) (P : ℤ × ℤ) :
    sqBits (n + 1) (child2 P) =
      let p := sqBits n P
      if isEvenSq P then (p.2.2.1, p.2.1, p.2.1, p.2.2.2) else (p.1, p.2.2.2, p.2.1, p.2.2.2) := by
  simp only [sqBits, mem_dragonEdges_succ_iff, isEvenSq]
  by_cases h : (P.1 + P.2) % 2 = 0
  · obtain ⟨h0, h1, h2, h3⟩ := (parentEdge_child2_edges P).1 h
    simp [h, h0, h1, h2, h3]
  · obtain ⟨h0, h1, h2, h3⟩ := (parentEdge_child2_edges P).2 h
    simp [h, h0, h1, h2, h3]

private def classifyBits (evenSq : Bool) : Bool × Bool × Bool × Bool → ℕ
  | (false, false, false, false) => 0
  | (true, true, true, true) => 1
  | (false, true, true, true) => if evenSq then 2 else 3
  | (true, false, true, true) => if evenSq then 2 else 3
  | (true, true, false, true) => if evenSq then 3 else 2
  | (true, true, true, false) => if evenSq then 3 else 2
  | (true, false, true, false) => if evenSq then 4 else 5
  | (false, true, false, true) => if evenSq then 4 else 5
  | (false, true, true, false) => if evenSq then 5 else 4
  | (true, false, false, true) => if evenSq then 5 else 4
  | (true, false, false, false) => if evenSq then 6 else 7
  | (false, true, false, false) => if evenSq then 6 else 7
  | (false, false, true, false) => if evenSq then 7 else 6
  | (false, false, false, true) => if evenSq then 7 else 6
  | (true, true, false, false) => 8
  | (false, false, true, true) => 8

private def sqClass (n : ℕ) (s : ℤ × ℤ) : ℕ :=
  classifyBits (isEvenSq s) (sqBits n s)

private lemma sqClass_ne_zero_mem_touched {n : ℕ} {s : ℤ × ℤ} (h : sqClass n s ≠ 0) :
    s ∈ touched n := by
  unfold sqClass sqBits at h
  by_cases h0 : sqEdge s 0 ∈ dragonEdges n; · exact mem_touched_of_edge h0
  by_cases h1 : sqEdge s 1 ∈ dragonEdges n; · exact mem_touched_of_edge h1
  by_cases h2 : sqEdge s 2 ∈ dragonEdges n; · exact mem_touched_of_edge h2
  by_cases h3 : sqEdge s 3 ∈ dragonEdges n; · exact mem_touched_of_edge h3
  simp [h0, h1, h2, h3, classifyBits] at h

private lemma sqClass_ne_4_8 (n : ℕ) (s : ℤ × ℤ) : sqClass n s ≠ 4 ∧ sqClass n s ≠ 8 := by
  cases n with
  | zero =>
    obtain ⟨x, y⟩ := s
    have h0 : sqEdge (x, y) 0 ∈ dragonEdges 0 ↔ x = 0 ∧ y = 0 := by
      simp [sqEdge, dragonEdges, dragonTurns, traceEdges, stepEdge]
    have h1 : sqEdge (x, y) 1 ∈ dragonEdges 0 ↔ x = 0 ∧ y = -1 := by
      simp [sqEdge, dragonEdges, dragonTurns, traceEdges, stepEdge]; omega
    have h2 : sqEdge (x, y) 2 ∉ dragonEdges 0 := by
      simp [sqEdge, dragonEdges, dragonTurns, traceEdges, stepEdge]
    have h3 : sqEdge (x, y) 3 ∉ dragonEdges 0 := by
      simp [sqEdge, dragonEdges, dragonTurns, traceEdges, stepEdge]
    simp only [sqClass, sqBits, h0, h1, h2, h3, classifyBits]
    by_cases hx : x = 0 <;> by_cases hy0 : y = 0 <;> by_cases hy1 : y = -1
    · omega
    · simp [hx, hy0]; cases isEvenSq (x, y) <;> decide
    · simp [hx, hy1]; cases isEvenSq (x, y) <;> decide
    · simp [hx, hy0, hy1]
    · omega
    · simp [hx, hy0]
    · simp [hx, hy1]
    · simp [hx, hy0, hy1]
  | succ n =>
    rcases child_eq_or s with hs | hs <;> rw [hs]
    · unfold sqClass
      rw [isEvenSq_child1, sqBits_child1]
      rcases sqBits n (parentSq s) with ⟨b0, t0, l0, r0⟩
      cases isEvenSq (parentSq s) <;> cases b0 <;> cases t0 <;> cases l0 <;> cases r0 <;> decide
    · unfold sqClass
      rw [isEvenSq_child2, sqBits_child2]
      rcases sqBits n (parentSq s) with ⟨b0, t0, l0, r0⟩
      cases isEvenSq (parentSq s) <;> cases b0 <;> cases t0 <;> cases l0 <;> cases r0 <;> decide

private def cnt (c n : ℕ) : ℕ := ((touched n).filter (fun s => sqClass n s = c)).card

private lemma touched_succ_subset (n : ℕ) :
    touched (n + 1) ⊆ (touched n).image child1 ∪ (touched n).image child2 := by
  intro s hs
  have hP : parentSq s ∈ touched n := by
    -- s touches some edge f ∈ dragonEdges (n + 1), so parentSq s touches parentEdge f ∈ dragonEdges n
    have hne : sqClass (n + 1) s ≠ 0 := by
      unfold touched at hs
      rcases mem_union.mp hs with h1 | h2
      · obtain ⟨e, he, rfl⟩ := mem_image.mp h1
        cases e with
        | horiz x y =>
          intro h0; unfold sqClass sqBits at h0
          have : sqEdge (side1 (.horiz x y)) 0 ∈ dragonEdges (n + 1) := by simpa [sqEdge, side1] using he
          rcases h' : sqBits (n + 1) (side1 (.horiz x y)) with ⟨b0, t0, l0, r0⟩
          have hb : b0 = true := by simp [sqBits, this] at h'; exact h'.1
          subst hb; simp only [sqBits] at h'; rw [h'] at h0
          generalize isEvenSq (side1 (.horiz x y)) = ev at h0
          cases ev <;> cases t0 <;> cases l0 <;> cases r0 <;> simp [classifyBits] at h0
        | vert x y =>
          intro h0; unfold sqClass sqBits at h0
          have : sqEdge (side1 (.vert x y)) 2 ∈ dragonEdges (n + 1) := by simpa [sqEdge, side1] using he
          rcases h' : sqBits (n + 1) (side1 (.vert x y)) with ⟨b0, t0, l0, r0⟩
          have hl : l0 = true := by simp [sqBits, this] at h'; exact h'.2.2.1
          subst hl; simp only [sqBits] at h'; rw [h'] at h0
          generalize isEvenSq (side1 (.vert x y)) = ev at h0
          cases ev <;> cases b0 <;> cases t0 <;> cases r0 <;> simp [classifyBits] at h0
      · obtain ⟨e, he, rfl⟩ := mem_image.mp h2
        cases e with
        | horiz x y =>
          intro h0; unfold sqClass sqBits at h0
          have : sqEdge (side2 (.horiz x y)) 1 ∈ dragonEdges (n + 1) := by
            simpa [sqEdge, side2, show y - 1 + 1 = y by omega] using he
          rcases h' : sqBits (n + 1) (side2 (.horiz x y)) with ⟨b0, t0, l0, r0⟩
          have ht : t0 = true := by simp [sqBits, this] at h'; exact h'.2.1
          subst ht; simp only [sqBits] at h'; rw [h'] at h0
          generalize isEvenSq (side2 (.horiz x y)) = ev at h0
          cases ev <;> cases b0 <;> cases l0 <;> cases r0 <;> simp [classifyBits] at h0
        | vert x y =>
          intro h0; unfold sqClass sqBits at h0
          have : sqEdge (side2 (.vert x y)) 3 ∈ dragonEdges (n + 1) := by
            simpa [sqEdge, side2, show x - 1 + 1 = x by omega] using he
          rcases h' : sqBits (n + 1) (side2 (.vert x y)) with ⟨b0, t0, l0, r0⟩
          have hr : r0 = true := by simp [sqBits, this] at h'; exact h'.2.2.2
          subst hr; simp only [sqBits] at h'; rw [h'] at h0
          generalize isEvenSq (side2 (.vert x y)) = ev at h0
          cases ev <;> cases b0 <;> cases t0 <;> cases l0 <;> simp [classifyBits] at h0
    apply sqClass_ne_zero_mem_touched
    intro h0
    rcases child_eq_or s with hc | hc <;> rw [hc] at hne
    · unfold sqClass at hne h0
      rw [isEvenSq_child1, sqBits_child1] at hne
      rcases h' : sqBits n (parentSq s) with ⟨b0, t0, l0, r0⟩
      rw [h'] at h0 hne
      generalize isEvenSq (parentSq s) = ev at h0 hne
      cases ev <;> cases b0 <;> cases t0 <;> cases l0 <;> cases r0 <;>
        simp [classifyBits] at h0 hne
    · unfold sqClass at hne h0
      rw [isEvenSq_child2, sqBits_child2] at hne
      rcases h' : sqBits n (parentSq s) with ⟨b0, t0, l0, r0⟩
      rw [h'] at h0 hne
      generalize isEvenSq (parentSq s) = ev at h0 hne
      cases ev <;> cases b0 <;> cases t0 <;> cases l0 <;> cases r0 <;>
        simp [classifyBits] at h0 hne
  rcases child_eq_or s with hc | hc
  · exact mem_union_left _ (mem_image.mpr ⟨parentSq s, hP, hc.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨parentSq s, hP, hc.symm⟩)

private lemma cnt_succ_eq_sum (c n : ℕ) (hc : c ≠ 0) :
    cnt c (n + 1) = ∑ P ∈ touched n,
      ((if sqClass (n + 1) (child1 P) = c then 1 else 0) +
       (if sqClass (n + 1) (child2 P) = c then 1 else 0)) := by
  let U := (touched n).image child1 ∪ (touched n).image child2
  have hfilt : (touched (n + 1)).filter (fun s => sqClass (n + 1) s = c) =
      U.filter (fun s => sqClass (n + 1) s = c) := by
    ext s
    simp only [mem_filter]
    constructor
    · rintro ⟨hs, hsc⟩; exact ⟨touched_succ_subset n hs, hsc⟩
    · rintro ⟨_, hsc⟩; exact ⟨sqClass_ne_zero_mem_touched (hsc.symm ▸ hc), hsc⟩
  unfold cnt
  rw [hfilt, card_eq_sum_ones, sum_filter]
  have hdisj : Disjoint ((touched n).image child1) ((touched n).image child2) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    obtain ⟨P, _, rfl⟩ := mem_image.mp h1
    obtain ⟨Q, _, hQ⟩ := mem_image.mp h2
    exact child1_ne_child2 P Q hQ.symm
  rw [sum_union hdisj, sum_image (fun _ _ _ _ h => child1_inj h),
    sum_image (fun _ _ _ _ h => child2_inj h), ← sum_add_distrib]

private lemma cnt_S_succ (n : ℕ) : cnt 1 (n + 1) = 2 * cnt 1 n + cnt 2 n := by
  rw [cnt_succ_eq_sum 1 n (by decide)]
  have hterm : ∀ P ∈ touched n,
      (if sqClass (n + 1) (child1 P) = 1 then 1 else 0) +
      (if sqClass (n + 1) (child2 P) = 1 then 1 else 0) =
      (if sqClass n P = 1 then 2 else 0) + (if sqClass n P = 2 then 1 else 0) := by
    intro P _
    have h48 := sqClass_ne_4_8 n P
    unfold sqClass at h48 ⊢
    rw [isEvenSq_child1, isEvenSq_child2, sqBits_child1, sqBits_child2]
    rcases hbits : sqBits n P with ⟨b0, t0, l0, r0⟩
    rw [hbits] at h48
    generalize isEvenSq P = ev at h48 ⊢
    cases ev <;> cases b0 <;> cases t0 <;> cases l0 <;> cases r0 <;>
      simp [classifyBits] at h48 ⊢
  rw [sum_congr rfl hterm, sum_add_distrib]
  simp only [cnt, card_eq_sum_ones, sum_filter, mul_sum, mul_ite, mul_one, mul_zero]

private lemma cnt_A_succ (n : ℕ) : cnt 2 (n + 1) = cnt 3 n := by
  rw [cnt_succ_eq_sum 2 n (by decide)]
  have hterm : ∀ P ∈ touched n,
      (if sqClass (n + 1) (child1 P) = 2 then 1 else 0) +
      (if sqClass (n + 1) (child2 P) = 2 then 1 else 0) =
      (if sqClass n P = 3 then 1 else 0) := by
    intro P _
    have h48 := sqClass_ne_4_8 n P
    unfold sqClass at h48 ⊢
    rw [isEvenSq_child1, isEvenSq_child2, sqBits_child1, sqBits_child2]
    rcases hbits : sqBits n P with ⟨b0, t0, l0, r0⟩
    rw [hbits] at h48
    generalize isEvenSq P = ev at h48 ⊢
    cases ev <;> cases b0 <;> cases t0 <;> cases l0 <;> cases r0 <;>
      simp [classifyBits] at h48 ⊢
  rw [sum_congr rfl hterm]
  simp only [cnt, card_eq_sum_ones, sum_filter]

private lemma cnt_B_succ (n : ℕ) : cnt 3 (n + 1) = cnt 3 n + cnt 5 n := by
  rw [cnt_succ_eq_sum 3 n (by decide)]
  have hterm : ∀ P ∈ touched n,
      (if sqClass (n + 1) (child1 P) = 3 then 1 else 0) +
      (if sqClass (n + 1) (child2 P) = 3 then 1 else 0) =
      (if sqClass n P = 3 then 1 else 0) + (if sqClass n P = 5 then 1 else 0) := by
    intro P _
    have h48 := sqClass_ne_4_8 n P
    unfold sqClass at h48 ⊢
    rw [isEvenSq_child1, isEvenSq_child2, sqBits_child1, sqBits_child2]
    rcases hbits : sqBits n P with ⟨b0, t0, l0, r0⟩
    rw [hbits] at h48
    generalize isEvenSq P = ev at h48 ⊢
    cases ev <;> cases b0 <;> cases t0 <;> cases l0 <;> cases r0 <;>
      simp [classifyBits] at h48 ⊢
  rw [sum_congr rfl hterm, sum_add_distrib]
  simp only [cnt, card_eq_sum_ones, sum_filter]

private lemma cnt_LB_succ (n : ℕ) : cnt 5 (n + 1) = cnt 2 n + cnt 6 n := by
  rw [cnt_succ_eq_sum 5 n (by decide)]
  have hterm : ∀ P ∈ touched n,
      (if sqClass (n + 1) (child1 P) = 5 then 1 else 0) +
      (if sqClass (n + 1) (child2 P) = 5 then 1 else 0) =
      (if sqClass n P = 2 then 1 else 0) + (if sqClass n P = 6 then 1 else 0) := by
    intro P _
    have h48 := sqClass_ne_4_8 n P
    unfold sqClass at h48 ⊢
    rw [isEvenSq_child1, isEvenSq_child2, sqBits_child1, sqBits_child2]
    rcases hbits : sqBits n P with ⟨b0, t0, l0, r0⟩
    rw [hbits] at h48
    generalize isEvenSq P = ev at h48 ⊢
    cases ev <;> cases b0 <;> cases t0 <;> cases l0 <;> cases r0 <;>
      simp [classifyBits] at h48 ⊢
  rw [sum_congr rfl hterm, sum_add_distrib]
  simp only [cnt, card_eq_sum_ones, sum_filter]

/-- Each edge in `dragonEdges n` is aligned with exactly one of its two adjacent squares. -/
private def alignedSide (e : GridEdge) : (ℤ × ℤ) × Bool :=
  match e with
  | .horiz x y => if (x + y) % 2 = 0 then ((x, y), false) else ((x, y - 1), true)
  | .vert x y => if (x + y) % 2 ≠ 0 then ((x, y), false) else ((x - 1, y), true)

private def alignedEdge (q : (ℤ × ℤ) × Bool) : GridEdge :=
  if (q.1.1 + q.1.2) % 2 = 0 then
    if q.2 then .horiz q.1.1 (q.1.2 + 1) else .horiz q.1.1 q.1.2
  else
    if q.2 then .vert (q.1.1 + 1) q.1.2 else .vert q.1.1 q.1.2

private lemma alignedEdge_alignedSide (e : GridEdge) : alignedEdge (alignedSide e) = e := by
  cases e with
  | horiz x y =>
    simp only [alignedSide]
    split_ifs <;> (simp [alignedEdge]; try split_ifs) <;> omega
  | vert x y =>
    simp only [alignedSide]
    split_ifs <;> (simp [alignedEdge]; try split_ifs) <;> omega

private lemma alignedSide_alignedEdge (q : (ℤ × ℤ) × Bool) : alignedSide (alignedEdge q) = q := by
  rcases q with ⟨⟨x, y⟩, b⟩
  cases b <;> (simp [alignedEdge]; split_ifs <;> (simp [alignedSide]; try split_ifs)) <;> omega

private lemma aligned_count (n : ℕ) :
    2 * cnt 1 n + cnt 2 n + 2 * cnt 3 n + cnt 5 n + cnt 6 n = 2 ^ n := by
  have hbi : (dragonEdges n).card =
      (((touched n) ×ˢ (univ : Finset Bool)).filter (fun q => alignedEdge q ∈ dragonEdges n)).card := by
    refine card_nbij' alignedSide alignedEdge ?_ ?_
      (fun e _ => alignedEdge_alignedSide e) (fun q _ => alignedSide_alignedEdge q)
    · intro e he
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, mem_univ _⟩, by rw [alignedEdge_alignedSide]; exact he⟩
      cases e with
      | horiz x y =>
        simp only [alignedSide]; split_ifs
        · exact mem_union_left _ (mem_image.mpr ⟨.horiz x y, he, rfl⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨.horiz x y, he, rfl⟩)
      | vert x y =>
        simp only [alignedSide]; split_ifs
        · exact mem_union_left _ (mem_image.mpr ⟨.vert x y, he, rfl⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨.vert x y, he, rfl⟩)
    · intro q hq
      exact (mem_filter.mp hq).2
  rw [dragonEdges_card] at hbi
  rw [hbi, card_eq_sum_ones, sum_filter, sum_product]
  have hterm : ∀ P ∈ touched n,
      (∑ b : Bool, if alignedEdge (P, b) ∈ dragonEdges n then 1 else 0) =
      (if sqClass n P = 1 then 2 else 0) + (if sqClass n P = 2 then 1 else 0) +
      (if sqClass n P = 3 then 2 else 0) + (if sqClass n P = 5 then 1 else 0) +
      (if sqClass n P = 6 then 1 else 0) := by
    intro P _
    have h48 := sqClass_ne_4_8 n P
    rw [Fintype.sum_bool]
    unfold alignedEdge sqClass sqBits at h48 ⊢
    by_cases hp : (P.1 + P.2) % 2 = 0
    · have h0 : GridEdge.horiz P.1 P.2 = sqEdge P 0 := rfl
      have h1 : GridEdge.horiz P.1 (P.2 + 1) = sqEdge P 1 := rfl
      simp only [hp, ↓reduceIte, h0, h1, isEvenSq, decide_true] at h48 ⊢
      by_cases b0 : sqEdge P 0 ∈ dragonEdges n <;>
      by_cases t0 : sqEdge P 1 ∈ dragonEdges n <;>
      by_cases l0 : sqEdge P 2 ∈ dragonEdges n <;>
      by_cases r0 : sqEdge P 3 ∈ dragonEdges n <;>
        simp [b0, t0, l0, r0, classifyBits] at h48 ⊢
    · have h2 : GridEdge.vert P.1 P.2 = sqEdge P 2 := rfl
      have h3 : GridEdge.vert (P.1 + 1) P.2 = sqEdge P 3 := rfl
      simp only [hp, ↓reduceIte, h2, h3, isEvenSq, decide_false] at h48 ⊢
      by_cases b0 : sqEdge P 0 ∈ dragonEdges n <;>
      by_cases t0 : sqEdge P 1 ∈ dragonEdges n <;>
      by_cases l0 : sqEdge P 2 ∈ dragonEdges n <;>
      by_cases r0 : sqEdge P 3 ∈ dragonEdges n <;>
        simp [b0, t0, l0, r0, classifyBits] at h48 ⊢
  rw [sum_congr rfl hterm]
  simp only [sum_add_distrib, cnt, card_eq_sum_ones, sum_filter, mul_sum, mul_ite, mul_one, mul_zero]

private lemma cnt_1_eq_squares_card (n : ℕ) :
    cnt 1 n = (((dragonEdges n).image side1).filter fun s =>
      ∀ i : Fin 4, (![.horiz s.1 s.2, .horiz s.1 (s.2 + 1),
        .vert s.1 s.2, .vert (s.1 + 1) s.2] i) ∈ dragonEdges n).card := by
  unfold cnt
  congr 1
  ext s
  simp only [mem_filter]
  constructor
  · rintro ⟨_, h1⟩
    have hall : ∀ i : Fin 4, sqEdge s i ∈ dragonEdges n := by
      unfold sqClass sqBits at h1
      generalize isEvenSq s = ev at h1
      by_cases b0 : sqEdge s 0 ∈ dragonEdges n <;>
      by_cases t0 : sqEdge s 1 ∈ dragonEdges n <;>
      by_cases l0 : sqEdge s 2 ∈ dragonEdges n <;>
      by_cases r0 : sqEdge s 3 ∈ dragonEdges n <;>
      cases ev <;>
        simp [b0, t0, l0, r0, classifyBits] at h1
      all_goals (intro i; fin_cases i <;> assumption)
    refine ⟨mem_image.mpr ⟨.horiz s.1 s.2, hall 0, rfl⟩, fun i => ?_⟩
    fin_cases i
    · exact hall 0
    · exact hall 1
    · exact hall 2
    · exact hall 3
  · rintro ⟨_, hall⟩
    have h0 : sqEdge s 0 ∈ dragonEdges n := hall 0
    have h1 : sqEdge s 1 ∈ dragonEdges n := hall 1
    have h2 : sqEdge s 2 ∈ dragonEdges n := hall 2
    have h3 : sqEdge s 3 ∈ dragonEdges n := hall 3
    exact ⟨mem_touched_of_edge h0, by simp [sqClass, sqBits, h0, h1, h2, h3, classifyBits]⟩

private lemma cnt_1_base : cnt 1 0 = 0 ∧ cnt 1 2 = 0 ∧ cnt 1 3 = 0 := by
  have h0 : cnt 1 0 = 0 := by decide
  have h2 : cnt 1 2 = 0 := by decide
  have h3 : cnt 1 3 = 0 := by decide
  exact ⟨h0, h2, h3⟩

private lemma cnt_1_step4 (n : ℕ) :
    (cnt 1 (n + 4) : ℤ) - 2 * cnt 1 (n + 3) + cnt 1 (n + 2) - 2 * cnt 1 (n + 1) + 2 * cnt 1 n =
      (2 : ℤ) ^ n := by
  have hs0 : (cnt 1 (n + 1) : ℤ) = 2 * cnt 1 n + cnt 2 n := by exact_mod_cast cnt_S_succ n
  have hs1 : (cnt 1 (n + 2) : ℤ) = 2 * cnt 1 (n + 1) + cnt 2 (n + 1) := by exact_mod_cast cnt_S_succ (n + 1)
  have hs2 : (cnt 1 (n + 3) : ℤ) = 2 * cnt 1 (n + 2) + cnt 2 (n + 2) := by exact_mod_cast cnt_S_succ (n + 2)
  have hs3 : (cnt 1 (n + 4) : ℤ) = 2 * cnt 1 (n + 3) + cnt 2 (n + 3) := by exact_mod_cast cnt_S_succ (n + 3)
  have ha0 : (cnt 2 (n + 1) : ℤ) = cnt 3 n := by exact_mod_cast cnt_A_succ n
  have ha1 : (cnt 2 (n + 2) : ℤ) = cnt 3 (n + 1) := by exact_mod_cast cnt_A_succ (n + 1)
  have ha2 : (cnt 2 (n + 3) : ℤ) = cnt 3 (n + 2) := by exact_mod_cast cnt_A_succ (n + 2)
  have hb0 : (cnt 3 (n + 1) : ℤ) = cnt 3 n + cnt 5 n := by exact_mod_cast cnt_B_succ n
  have hb1 : (cnt 3 (n + 2) : ℤ) = cnt 3 (n + 1) + cnt 5 (n + 1) := by exact_mod_cast cnt_B_succ (n + 1)
  have hlb : (cnt 5 (n + 1) : ℤ) = cnt 2 n + cnt 6 n := by exact_mod_cast cnt_LB_succ n
  have hal : 2 * (cnt 1 n : ℤ) + cnt 2 n + 2 * cnt 3 n + cnt 5 n + cnt 6 n = (2 : ℤ) ^ n := by
    exact_mod_cast aligned_count n
  linarith

private lemma cnt_1_rec (n : ℕ) :
    (cnt 1 (n + 3) : ℤ) = cnt 1 (n + 2) + 2 * cnt 1 n + (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero =>
    obtain ⟨h0, h2, h3⟩ := cnt_1_base
    simp [h0, h2, h3]
  | succ n ih =>
    have h4 := cnt_1_step4 n
    have hp : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by rw [pow_succ, mul_comm]
    linarith

end DragonH3Proof

theorem OMA.solution : OMA.R_oeis_a227036_R1.H3 := by
  intro n
  have h := DragonH3Proof.cnt_1_rec n
  have e0 := DragonH3Proof.cnt_1_eq_squares_card n
  have e2 := DragonH3Proof.cnt_1_eq_squares_card (n + 2)
  have e3 := DragonH3Proof.cnt_1_eq_squares_card (n + 3)
  show ((((OMA.S_oeis_a227036.dragonEdges (n + 3)).image OMA.S_oeis_a227036.side1).filter fun s =>
      ∀ i : Fin 4, (![OMA.S_oeis_a227036.GridEdge.horiz s.1 s.2,
        OMA.S_oeis_a227036.GridEdge.horiz s.1 (s.2 + 1),
        OMA.S_oeis_a227036.GridEdge.vert s.1 s.2,
        OMA.S_oeis_a227036.GridEdge.vert (s.1 + 1) s.2] i) ∈
        OMA.S_oeis_a227036.dragonEdges (n + 3)).card : ℤ) =
    ((((OMA.S_oeis_a227036.dragonEdges (n + 2)).image OMA.S_oeis_a227036.side1).filter fun s =>
      ∀ i : Fin 4, (![OMA.S_oeis_a227036.GridEdge.horiz s.1 s.2,
        OMA.S_oeis_a227036.GridEdge.horiz s.1 (s.2 + 1),
        OMA.S_oeis_a227036.GridEdge.vert s.1 s.2,
        OMA.S_oeis_a227036.GridEdge.vert (s.1 + 1) s.2] i) ∈
        OMA.S_oeis_a227036.dragonEdges (n + 2)).card : ℤ) +
    2 * ((((OMA.S_oeis_a227036.dragonEdges n).image OMA.S_oeis_a227036.side1).filter fun s =>
      ∀ i : Fin 4, (![OMA.S_oeis_a227036.GridEdge.horiz s.1 s.2,
        OMA.S_oeis_a227036.GridEdge.horiz s.1 (s.2 + 1),
        OMA.S_oeis_a227036.GridEdge.vert s.1 s.2,
        OMA.S_oeis_a227036.GridEdge.vert (s.1 + 1) s.2] i) ∈
        OMA.S_oeis_a227036.dragonEdges n).card : ℤ) + (2 : ℤ) ^ n - 1
  rw [← e3, ← e2, ← e0]
  exact h
