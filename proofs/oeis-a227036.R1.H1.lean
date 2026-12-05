import OMAReductions.R_oeis_a227036_R1

/-!
# Proof of `oeis-a227036.R1.H1`

Proves that every unit square `s` not in the exterior of the `n`-th Harter–Heighway dragon
curve has all four of its boundary edges in `dragonEdges n`.

Equivalently (contrapositive): every unit square with at least one edge missing from
`dragonEdges n` lies in the exterior (`IsExterior n s`).

Proof by induction on `n`:
1. Using the Davis–Knuth `(1 + i)` subdivision and `parentEdge : GridEdge → GridEdge`,
   we prove `f ∈ dragonEdges (n + 1) ↔ parentEdge f ∈ dragonEdges n`.
2. Every unit square `s` has two perpendicular edges with the exact same `parentEdge`,
   so no unit square at any level `n` is "pinched" (having two opposite edges in `dragonEdges n`
   and the other two missing).
3. Every unit square `s` maps to a unique parent square `parentSq s`, and because no parent
   square is pinched, every dual step `DualAdj n P₁ P₂` lifts to a `≤ 3`-step dual path
   `ReflTransGen (DualAdj (n + 1)) s₁ s₂` between child squares with missing edges.
-/

-- Step oeis-a227036.R1.H1: hypothesis H1 of reduction oeis-a227036.R1
-- Credit: @tomduenas

namespace DragonH1Proof

open OMA.S_oeis_a227036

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

/-- No unit square at any level `n` is pinched (two opposite edges in `dragonEdges n` and the
other two missing). -/
private lemma not_pinched (n : ℕ) (s : ℤ × ℤ) :
    ¬ (sqEdge s 0 ∈ dragonEdges n ∧ sqEdge s 1 ∈ dragonEdges n ∧
       sqEdge s 2 ∉ dragonEdges n ∧ sqEdge s 3 ∉ dragonEdges n) ∧
    ¬ (sqEdge s 2 ∈ dragonEdges n ∧ sqEdge s 3 ∈ dragonEdges n ∧
       sqEdge s 0 ∉ dragonEdges n ∧ sqEdge s 1 ∉ dragonEdges n) := by
  cases n with
  | zero =>
    constructor
    · rintro ⟨h0, h1, _, _⟩
      simp [sqEdge, dragonEdges, dragonTurns, traceEdges, stepEdge] at h0 h1
      omega
    · rintro ⟨h2, _, _, _⟩
      simp [sqEdge, dragonEdges, dragonTurns, traceEdges, stepEdge] at h2
  | succ n =>
    obtain ⟨a, b⟩ := s
    have h01 : (parentEdge (sqEdge (a, b) 0) = parentEdge (sqEdge (a, b) 3)) ∨
        (parentEdge (sqEdge (a, b) 0) = parentEdge (sqEdge (a, b) 2)) ∨
        (parentEdge (sqEdge (a, b) 1) = parentEdge (sqEdge (a, b) 3)) ∨
        (parentEdge (sqEdge (a, b) 1) = parentEdge (sqEdge (a, b) 2)) := by
      by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
      · left; simp [sqEdge, parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega)
      · right; left; simp [sqEdge, parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega)
      · right; right; left; simp [sqEdge, parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega)
      · right; right; right; simp [sqEdge, parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega)
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      rw [mem_dragonEdges_succ_iff] at h0 h1 h2 h3
      rcases h01 with he | he | he | he <;> simp_all
    · rintro ⟨h2, h3, h0, h1⟩
      rw [mem_dragonEdges_succ_iff] at h0 h1 h2 h3
      rcases h01 with he | he | he | he <;> simp_all

/-- The unique parent square containing a child square `s = (a, b)`. -/
private def parentSq (s : ℤ × ℤ) : ℤ × ℤ :=
  if s.1 % 2 = 0 then
    if s.2 % 2 = 0 then ((s.1 + s.2) / 2, (s.2 - s.1) / 2)
    else ((s.1 + s.2 + 1) / 2, (s.2 - s.1 - 1) / 2)
  else
    if s.2 % 2 = 0 then ((s.1 + s.2 - 1) / 2, (s.2 - s.1 - 1) / 2)
    else ((s.1 + s.2) / 2, (s.2 - s.1 - 2) / 2)

/-- The two child squares of a parent square `P = (x, y)`. -/
private def child1 (P : ℤ × ℤ) : ℤ × ℤ :=
  if (P.1 + P.2) % 2 = 0 then (P.1 - P.2, P.1 + P.2)
  else (P.1 - P.2 - 1, P.1 + P.2)

private def child2 (P : ℤ × ℤ) : ℤ × ℤ :=
  if (P.1 + P.2) % 2 = 0 then (P.1 - P.2 - 1, P.1 + P.2 + 1)
  else (P.1 - P.2, P.1 + P.2 + 1)

private lemma parentSq_child1 (P : ℤ × ℤ) : parentSq (child1 P) = P := by
  obtain ⟨x, y⟩ := P
  simp only [child1, parentSq]
  split_ifs <;> (ext <;> omega)

private lemma parentSq_child2 (P : ℤ × ℤ) : parentSq (child2 P) = P := by
  obtain ⟨x, y⟩ := P
  simp only [child2, parentSq]
  split_ifs <;> (ext <;> omega)

private lemma child_eq_or (s : ℤ × ℤ) : s = child1 (parentSq s) ∨ s = child2 (parentSq s) := by
  obtain ⟨a, b⟩ := s
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · left; simp [parentSq, child1, ha, hb]; split_ifs <;> (ext <;> omega)
  · left; simp [parentSq, child1, ha, hb]; split_ifs <;> (ext <;> omega)
  · right; simp [parentSq, child2, ha, hb]; split_ifs <;> (ext <;> omega)
  · right; simp [parentSq, child2, ha, hb]; split_ifs <;> (ext <;> omega)

private lemma parentSq_norm_le (s : ℤ × ℤ) :
    (parentSq s).1.natAbs + (parentSq s).2.natAbs ≤ s.1.natAbs + s.2.natAbs + 2 := by
  obtain ⟨a, b⟩ := s
  simp only [parentSq]
  split_ifs <;> omega

private def HasMissing (n : ℕ) (s : ℤ × ℤ) : Prop :=
  ∃ i : Fin 4, sqEdge s i ∉ dragonEdges n

private lemma dualAdj_of_not_mem {n : ℕ} {e : GridEdge} (he : e ∉ dragonEdges n) :
    DualAdj n (side1 e) (side2 e) ∧ DualAdj n (side2 e) (side1 e) :=
  ⟨⟨e, he, Or.inl ⟨rfl, rfl⟩⟩, ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩

private lemma dualAdj_step_H {n : ℕ} {a b : ℤ} (h : GridEdge.horiz a b ∉ dragonEdges n) :
    DualAdj n (a, b) (a, b - 1) ∧ DualAdj n (a, b - 1) (a, b) :=
  dualAdj_of_not_mem h

private lemma dualAdj_step_V {n : ℕ} {a b : ℤ} (h : GridEdge.vert a b ∉ dragonEdges n) :
    DualAdj n (a, b) (a - 1, b) ∧ DualAdj n (a - 1, b) (a, b) :=
  dualAdj_of_not_mem h

private lemma hasMissing_of_dualAdj {n : ℕ} {s t : ℤ × ℤ} (h : DualAdj n s t) :
    HasMissing n s ∧ HasMissing n t := by
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · cases e with
    | horiz x y =>
      exact ⟨⟨0, by simpa [sqEdge, side1] using he⟩, ⟨1, by simpa [sqEdge, side2] using he⟩⟩
    | vert x y =>
      exact ⟨⟨2, by simpa [sqEdge, side1] using he⟩, ⟨3, by simpa [sqEdge, side2] using he⟩⟩
  · cases e with
    | horiz x y =>
      exact ⟨⟨1, by simpa [sqEdge, side2] using he⟩, ⟨0, by simpa [sqEdge, side1] using he⟩⟩
    | vert x y =>
      exact ⟨⟨3, by simpa [sqEdge, side2] using he⟩, ⟨2, by simpa [sqEdge, side1] using he⟩⟩

private lemma parentEdge_not_mem {n : ℕ} {f : GridEdge} (hf : f ∉ dragonEdges (n + 1)) :
    parentEdge f ∉ dragonEdges n := fun h => hf ((mem_dragonEdges_succ_iff n f).mpr h)

private lemma preimage_not_mem {n : ℕ} {e f : GridEdge}
    (he : e ∉ dragonEdges n) (hf : parentEdge f = e) :
    f ∉ dragonEdges (n + 1) := by
  rw [mem_dragonEdges_succ_iff, hf]; exact he

private lemma parent_hasMissing {n : ℕ} {s : ℤ × ℤ} (hs : HasMissing (n + 1) s) :
    HasMissing n (parentSq s) := by
  obtain ⟨i, hi⟩ := hs
  have hpe := parentEdge_not_mem hi
  obtain ⟨a, b⟩ := s
  fin_cases i <;>
    (by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;>
     simp only [sqEdge, parentEdge, parentSq, ha, hb, ↓reduceIte] at hpe ⊢)
  -- Bottom (0)
  · refine ⟨0, ?_⟩; simpa [sqEdge] using hpe
  · refine ⟨2, ?_⟩; simp only [sqEdge]; convert hpe using 3 <;> omega
  · refine ⟨0, ?_⟩; simp only [sqEdge]; convert hpe using 3 <;> omega
  · refine ⟨2, ?_⟩; simp only [sqEdge]; convert hpe using 3 <;> omega
  -- Top (1)
  · refine ⟨3, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)
  · refine ⟨1, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)
  · refine ⟨3, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)
  · refine ⟨1, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)
  -- Left (2)
  · refine ⟨2, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)
  · refine ⟨2, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)
  · refine ⟨1, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)
  · refine ⟨1, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)
  -- Right (3)
  · refine ⟨0, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)
  · refine ⟨0, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)
  · refine ⟨3, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)
  · refine ⟨3, ?_⟩; simp only [sqEdge]; split_ifs at hpe <;> first | omega | (convert hpe using 3 <;> omega)

/-- Lifting a single `DualAdj n` step between parent squares to a `ReflTransGen (DualAdj (n + 1))`
path between child squares with missing edges. -/
private lemma lift_dualAdj {n : ℕ} {P₁ P₂ s₁ : ℤ × ℤ}
    (hadj : DualAdj n P₁ P₂) (hp : parentSq s₁ = P₁) (hm : HasMissing (n + 1) s₁) :
    ∃ s₂ : ℤ × ℤ, parentSq s₂ = P₂ ∧ HasMissing (n + 1) s₂ ∧
      Relation.ReflTransGen (DualAdj (n + 1)) s₁ s₂ := by
  have hnp := not_pinched n P₁
  -- Every missing edge of P₁ induces two missing child edges connecting children of P₁ to neighbors.
  have bridge_even_left (x y : ℤ) (hxy : (x + y) % 2 = 0)
      (hL : GridEdge.vert x y ∉ dragonEdges n) :
      Relation.ReflTransGen (DualAdj (n + 1)) (x - y, x + y) (x - y - 1, x + y + 1) ∧
      Relation.ReflTransGen (DualAdj (n + 1)) (x - y - 1, x + y + 1) (x - y, x + y) := by
    have hf1 : GridEdge.vert (x - y) (x + y) ∉ dragonEdges (n + 1) :=
      preimage_not_mem hL (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
    have hf2 : GridEdge.horiz (x - y - 1) (x + y + 1) ∉ dragonEdges (n + 1) :=
      preimage_not_mem hL (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
    have d1 := dualAdj_step_V hf1
    have d2 := dualAdj_step_H hf2
    have e2 : (x - y - 1, x + y + 1 - 1) = (x - y - 1, x + y) := by ext <;> omega
    rw [e2] at d2
    exact ⟨Relation.ReflTransGen.head d1.1 (Relation.ReflTransGen.single d2.2),
           Relation.ReflTransGen.head d2.1 (Relation.ReflTransGen.single d1.2)⟩
  have bridge_even_right (x y : ℤ) (hxy : (x + y) % 2 = 0)
      (hR : GridEdge.vert (x + 1) y ∉ dragonEdges n) :
      Relation.ReflTransGen (DualAdj (n + 1)) (x - y, x + y) (x - y - 1, x + y + 1) ∧
      Relation.ReflTransGen (DualAdj (n + 1)) (x - y - 1, x + y + 1) (x - y, x + y) := by
    have hf1 : GridEdge.horiz (x - y) (x + y + 1) ∉ dragonEdges (n + 1) :=
      preimage_not_mem hR (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
    have hf2 : GridEdge.vert (x - y) (x + y + 1) ∉ dragonEdges (n + 1) :=
      preimage_not_mem hR (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
    have d1 := dualAdj_step_H hf1
    have d2 := dualAdj_step_V hf2
    have e1 : (x - y, x + y + 1 - 1) = (x - y, x + y) := by ext <;> omega
    rw [e1] at d1
    exact ⟨Relation.ReflTransGen.head d1.2 (Relation.ReflTransGen.single d2.1),
           Relation.ReflTransGen.head d2.2 (Relation.ReflTransGen.single d1.1)⟩
  have bridge_odd_bot (x y : ℤ) (hxy : (x + y) % 2 ≠ 0)
      (hB : GridEdge.horiz x y ∉ dragonEdges n) :
      Relation.ReflTransGen (DualAdj (n + 1)) (x - y - 1, x + y) (x - y, x + y + 1) ∧
      Relation.ReflTransGen (DualAdj (n + 1)) (x - y, x + y + 1) (x - y - 1, x + y) := by
    have hf1 : GridEdge.vert (x - y) (x + y) ∉ dragonEdges (n + 1) :=
      preimage_not_mem hB (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
    have hf2 : GridEdge.horiz (x - y) (x + y + 1) ∉ dragonEdges (n + 1) :=
      preimage_not_mem hB (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
    have d1 := dualAdj_step_V hf1
    have d2 := dualAdj_step_H hf2
    have e2 : (x - y, x + y + 1 - 1) = (x - y, x + y) := by ext <;> omega
    rw [e2] at d2
    exact ⟨Relation.ReflTransGen.head d1.2 (Relation.ReflTransGen.single d2.2),
           Relation.ReflTransGen.head d2.1 (Relation.ReflTransGen.single d1.1)⟩
  have bridge_odd_top (x y : ℤ) (hxy : (x + y) % 2 ≠ 0)
      (hT : GridEdge.horiz x (y + 1) ∉ dragonEdges n) :
      Relation.ReflTransGen (DualAdj (n + 1)) (x - y - 1, x + y) (x - y, x + y + 1) ∧
      Relation.ReflTransGen (DualAdj (n + 1)) (x - y, x + y + 1) (x - y - 1, x + y) := by
    have hf1 : GridEdge.horiz (x - y - 1) (x + y + 1) ∉ dragonEdges (n + 1) :=
      preimage_not_mem hT (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
    have hf2 : GridEdge.vert (x - y) (x + y + 1) ∉ dragonEdges (n + 1) :=
      preimage_not_mem hT (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
    have d1 := dualAdj_step_H hf1
    have d2 := dualAdj_step_V hf2
    have e1 : (x - y - 1, x + y + 1 - 1) = (x - y - 1, x + y) := by ext <;> omega
    rw [e1] at d1
    exact ⟨Relation.ReflTransGen.head d1.2 (Relation.ReflTransGen.single d2.2),
           Relation.ReflTransGen.head d2.1 (Relation.ReflTransGen.single d1.1)⟩
  -- Helper: from a child of P₁, step across the missing edge e of hadj into a child of P₂.
  -- First, unpack s₁ = child1 P₁ or s₁ = child2 P₁.
  have hs1 := child_eq_or s₁
  rw [hp] at hs1
  rcases hadj with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · -- P₁ = side1 e, P₂ = side2 e
    cases e with
    | horiz x y =>
      -- P₁ = (x, y), P₂ = (x, y - 1), missing edge = bottom of P₁
      simp only [side1, side2] at *
      by_cases hxy : (x + y) % 2 = 0
      · -- P₁ even: c1 = (x-y, x+y), c2 = (x-y-1, x+y+1). Bottom edge hits c1 directly.
        have hf : GridEdge.horiz (x - y) (x + y) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have dstep := (dualAdj_step_H hf).1
        have hp2 : parentSq (x - y, x + y - 1) = (x, y - 1) := by
          simp [parentSq]; split_ifs <;> (ext <;> omega)
        rcases hs1 with rfl | rfl
        · simp only [child1, hxy, ↓reduceIte]
          exact ⟨(x - y, x + y - 1), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩
        · simp only [child2, hxy, ↓reduceIte] at hm ⊢
          -- c2 = (x-y-1, x+y+1) has a missing edge; if left and right of P₁ were in D_n,
          -- then top of P₁ must be missing, so P₁ would be pinched!
          by_cases hL : GridEdge.vert x y ∉ dragonEdges n
          · exact ⟨(x - y, x + y - 1), hp2, (hasMissing_of_dualAdj dstep).2,
              (bridge_even_left x y hxy hL).2.tail dstep⟩
          · by_cases hR : GridEdge.vert (x + 1) y ∉ dragonEdges n
            · exact ⟨(x - y, x + y - 1), hp2, (hasMissing_of_dualAdj dstep).2,
                (bridge_even_right x y hxy hR).2.tail dstep⟩
            · exfalso
              push Not at hL hR
              -- Then top of P₁ must be missing (since c2 has a missing edge)
              obtain ⟨i, hi⟩ := hm
              have hpe := parentEdge_not_mem hi
              have hT : GridEdge.horiz x (y + 1) ∉ dragonEdges n := by
                fin_cases i <;> (simp only [sqEdge, parentEdge] at hpe; split_ifs at hpe <;>
                  first | omega | (convert hpe using 3 <;> omega) |
                    (exfalso; apply hpe; first | (convert hL using 2 <;> omega) | (convert hR using 2 <;> omega)))
              exact hnp.2 ⟨hL, hR, he, hT⟩
      · -- P₁ odd: c1 = (x-y-1, x+y), c2 = (x-y, x+y+1). Bottom edge hits BOTH via (x-y, x+y) ∈ P₂!
        have hf1 : GridEdge.vert (x - y) (x + y) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have hf2 : GridEdge.horiz (x - y) (x + y + 1) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have hp2 : parentSq (x - y, x + y) = (x, y - 1) := by
          simp [parentSq]; split_ifs <;> (ext <;> omega)
        rcases hs1 with rfl | rfl
        · simp only [child1, hxy, ↓reduceIte]
          have dstep := (dualAdj_step_V hf1).2
          exact ⟨(x - y, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩
        · simp only [child2, hxy, ↓reduceIte]
          have dstep := (dualAdj_step_H hf2).1
          have e2 : (x - y, x + y + 1 - 1) = (x - y, x + y) := by ext <;> omega
          rw [e2] at dstep
          exact ⟨(x - y, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩
    | vert x y =>
      -- P₁ = (x, y), P₂ = (x - 1, y), missing edge = left of P₁
      simp only [side1, side2] at *
      by_cases hxy : (x + y) % 2 = 0
      · -- P₁ even: left edge hits BOTH c1 and c2 via (x-y-1, x+y) ∈ P₂!
        have hf1 : GridEdge.vert (x - y) (x + y) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have hf2 : GridEdge.horiz (x - y - 1) (x + y + 1) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have hp2 : parentSq (x - y - 1, x + y) = (x - 1, y) := by
          simp [parentSq]; split_ifs <;> (ext <;> omega)
        rcases hs1 with rfl | rfl
        · simp only [child1, hxy, ↓reduceIte]
          have dstep := (dualAdj_step_V hf1).1
          exact ⟨(x - y - 1, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩
        · simp only [child2, hxy, ↓reduceIte]
          have dstep := (dualAdj_step_H hf2).1
          have e2 : (x - y - 1, x + y + 1 - 1) = (x - y - 1, x + y) := by ext <;> omega
          rw [e2] at dstep
          exact ⟨(x - y - 1, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩
      · -- P₁ odd: c1 = (x-y-1, x+y), c2 = (x-y, x+y+1). Left edge hits c1 directly.
        have hf : GridEdge.vert (x - y - 1) (x + y) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have dstep := (dualAdj_step_V hf).1
        have hp2 : parentSq (x - y - 1 - 1, x + y) = (x - 1, y) := by
          simp [parentSq]; split_ifs <;> (ext <;> omega)
        rcases hs1 with rfl | rfl
        · simp only [child1, hxy, ↓reduceIte]
          exact ⟨(x - y - 1 - 1, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩
        · simp only [child2, hxy, ↓reduceIte] at hm ⊢
          by_cases hB : GridEdge.horiz x y ∉ dragonEdges n
          · exact ⟨(x - y - 1 - 1, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
              (bridge_odd_bot x y hxy hB).2.tail dstep⟩
          · by_cases hT : GridEdge.horiz x (y + 1) ∉ dragonEdges n
            · exact ⟨(x - y - 1 - 1, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
                (bridge_odd_top x y hxy hT).2.tail dstep⟩
            · exfalso
              push Not at hB hT
              obtain ⟨i, hi⟩ := hm
              have hpe := parentEdge_not_mem hi
              have hR : GridEdge.vert (x + 1) y ∉ dragonEdges n := by
                fin_cases i <;> (simp only [sqEdge, parentEdge] at hpe; split_ifs at hpe <;>
                  first | omega | (convert hpe using 3 <;> omega) |
                    (exfalso; apply hpe; first | (convert hB using 2 <;> omega) | (convert hT using 2 <;> omega)))
              exact hnp.1 ⟨hB, hT, he, hR⟩
  · -- P₁ = side2 e, P₂ = side1 e
    cases e with
    | horiz x y =>
      -- P₁ = (x, y - 1), P₂ = (x, y), missing edge = top of P₁
      simp only [side1, side2] at *
      by_cases hxy : (x + (y - 1)) % 2 = 0
      · -- P₁ even: c1 = (x-(y-1), x+(y-1)), c2 = (x-(y-1)-1, x+(y-1)+1). Top edge hits c2 directly.
        have hf' : GridEdge.horiz (x - y) (x + y + 1) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have dstep := (dualAdj_step_H hf').2
        have e1 : (x - y, x + y + 1 - 1) = (x - (y - 1) - 1, x + (y - 1) + 1) := by ext <;> omega
        rw [e1] at dstep
        have hp2 : parentSq (x - y, x + y + 1) = (x, y) := by
          simp [parentSq]; split_ifs <;> (ext <;> omega)
        rcases hs1 with rfl | rfl
        · simp only [child1, hxy, ↓reduceIte] at hm ⊢
          by_cases hL : GridEdge.vert x (y - 1) ∉ dragonEdges n
          · exact ⟨(x - y, x + y + 1), hp2, (hasMissing_of_dualAdj dstep).2,
              (bridge_even_left x (y - 1) hxy hL).1.tail dstep⟩
          · by_cases hR : GridEdge.vert (x + 1) (y - 1) ∉ dragonEdges n
            · exact ⟨(x - y, x + y + 1), hp2, (hasMissing_of_dualAdj dstep).2,
                (bridge_even_right x (y - 1) hxy hR).1.tail dstep⟩
            · exfalso
              push Not at hL hR
              obtain ⟨i, hi⟩ := hm
              have hpe := parentEdge_not_mem hi
              have hB : GridEdge.horiz x (y - 1) ∉ dragonEdges n := by
                fin_cases i <;> (simp only [sqEdge, parentEdge] at hpe; split_ifs at hpe <;>
                  first | omega | (convert hpe using 3 <;> omega) |
                    (exfalso; apply hpe; first | (convert hL using 2 <;> omega) | (convert hR using 2 <;> omega)))
              have he' : sqEdge (x, y - 1) 1 ∉ dragonEdges n := by
                simpa [sqEdge, show y - 1 + 1 = y by omega] using he
              exact hnp.2 ⟨hL, hR, hB, he'⟩
        · simp only [child2, hxy, ↓reduceIte]
          exact ⟨(x - y, x + y + 1), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩
      · -- P₁ odd (so x+y is even): top edge hits BOTH c1 and c2 via (x-y, x+y) ∈ P₂!
        have hf1 : GridEdge.horiz (x - y) (x + y) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have hf2 : GridEdge.vert (x - y + 1) (x + y) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have hp2 : parentSq (x - y, x + y) = (x, y) := by
          simp [parentSq]; split_ifs <;> (ext <;> omega)
        rcases hs1 with rfl | rfl
        · simp only [child1, hxy, ↓reduceIte]
          have dstep := (dualAdj_step_H hf1).2
          have e1 : (x - y, x + y - 1) = (x - (y - 1) - 1, x + (y - 1)) := by ext <;> omega
          rw [e1] at dstep
          exact ⟨(x - y, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩
        · simp only [child2, hxy, ↓reduceIte]
          have dstep := (dualAdj_step_V hf2).1
          have e1 : (x - y + 1, x + y) = (x - (y - 1), x + (y - 1) + 1) := by ext <;> omega
          have e2 : (x - y + 1 - 1, x + y) = (x - y, x + y) := by ext <;> omega
          rw [e1, e2] at dstep
          exact ⟨(x - y, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩
    | vert x y =>
      -- P₁ = (x - 1, y), P₂ = (x, y), missing edge = right of P₁
      simp only [side1, side2] at *
      by_cases hxy : (x - 1 + y) % 2 = 0
      · -- P₁ even (so x+y odd): right edge hits BOTH c1 and c2 via (x-y-1, x+y) ∈ P₂!
        have hf1 : GridEdge.horiz (x - y - 1) (x + y) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have hf2 : GridEdge.vert (x - y - 1) (x + y) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have hp2 : parentSq (x - y - 1, x + y) = (x, y) := by
          simp [parentSq]; split_ifs <;> (ext <;> omega)
        rcases hs1 with rfl | rfl
        · simp only [child1, hxy, ↓reduceIte]
          have dstep := (dualAdj_step_H hf1).2
          have e1 : (x - y - 1, x + y - 1) = (x - 1 - y, x - 1 + y) := by ext <;> omega
          rw [e1] at dstep
          exact ⟨(x - y - 1, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩
        · simp only [child2, hxy, ↓reduceIte]
          have dstep := (dualAdj_step_V hf2).2
          have e1 : (x - y - 1 - 1, x + y) = (x - 1 - y - 1, x - 1 + y + 1) := by ext <;> omega
          rw [e1] at dstep
          exact ⟨(x - y - 1, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩
      · -- P₁ odd (so x+y even): right edge hits c2 directly!
        have hf : GridEdge.vert (x - y) (x + y) ∉ dragonEdges (n + 1) :=
          preimage_not_mem he (by simp [parentEdge]; split_ifs <;> first | omega | (congr 1 <;> omega))
        have dstep := (dualAdj_step_V hf).2
        have e1 : (x - y - 1, x + y) = (x - 1 - y, x - 1 + y + 1) := by ext <;> omega
        rw [e1] at dstep
        have hp2 : parentSq (x - y, x + y) = (x, y) := by
          simp [parentSq]; split_ifs <;> (ext <;> omega)
        rcases hs1 with rfl | rfl
        · simp only [child1, hxy, ↓reduceIte] at hm ⊢
          by_cases hB : GridEdge.horiz (x - 1) y ∉ dragonEdges n
          · exact ⟨(x - y, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
              (bridge_odd_bot (x - 1) y hxy hB).1.tail dstep⟩
          · by_cases hT : GridEdge.horiz (x - 1) (y + 1) ∉ dragonEdges n
            · exact ⟨(x - y, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
                (bridge_odd_top (x - 1) y hxy hT).1.tail dstep⟩
            · exfalso
              push Not at hB hT
              obtain ⟨i, hi⟩ := hm
              have hpe := parentEdge_not_mem hi
              have hL : GridEdge.vert (x - 1) y ∉ dragonEdges n := by
                fin_cases i <;> (simp only [sqEdge, parentEdge] at hpe; split_ifs at hpe <;>
                  first | omega | (convert hpe using 3 <;> omega) |
                    (exfalso; apply hpe; first | (convert hB using 2 <;> omega) | (convert hT using 2 <;> omega)))
              have he' : sqEdge (x - 1, y) 3 ∉ dragonEdges n := by
                simpa [sqEdge, show x - 1 + 1 = x by omega] using he
              exact hnp.1 ⟨hB, hT, hL, he'⟩
        · simp only [child2, hxy, ↓reduceIte]
          exact ⟨(x - y, x + y), hp2, (hasMissing_of_dualAdj dstep).2,
            Relation.ReflTransGen.single dstep⟩

private lemma lift_path {n : ℕ} {P₁ P₂ : ℤ × ℤ} (hpath : Relation.ReflTransGen (DualAdj n) P₁ P₂) :
    ∀ s₁ : ℤ × ℤ, parentSq s₁ = P₁ → HasMissing (n + 1) s₁ →
      ∃ s₂ : ℤ × ℤ, parentSq s₂ = P₂ ∧ HasMissing (n + 1) s₂ ∧
        Relation.ReflTransGen (DualAdj (n + 1)) s₁ s₂ := by
  induction hpath with
  | refl =>
    intro s₁ hp hm
    exact ⟨s₁, hp, hm, Relation.ReflTransGen.refl⟩
  | tail _ hlast ih =>
    intro s₁ hp hm
    obtain ⟨sm, hpm, hmm, hpath1⟩ := ih s₁ hp hm
    obtain ⟨s₂, hp2, hm2, hpath2⟩ := lift_dualAdj hlast hpm hmm
    exact ⟨s₂, hp2, hm2, hpath1.trans hpath2⟩

private lemma isExterior_zero (s : ℤ × ℤ) : IsExterior 0 s := by
  intro R
  obtain ⟨x, y⟩ := s
  have hwalk : ∀ k : ℕ, Relation.ReflTransGen (DualAdj 0) (x, y) (x + k, y) := by
    intro k
    induction k with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      apply ih.tail
      have hne : GridEdge.vert (x + k + 1) y ∉ dragonEdges 0 := by
        simp [dragonEdges, dragonTurns, traceEdges, stepEdge]
      have hd := (dualAdj_step_V hne).2
      have h1 : (x + k + 1 - 1, y) = (x + k, y) := by ext <;> omega
      have h2 : (x + k + 1, y) = (x + ((k + 1 : ℕ) : ℤ), y) := by ext <;> omega
      rw [h1, h2] at hd
      exact hd
  refine ⟨(x + (R + x.natAbs : ℕ), y), by omega, hwalk (R + x.natAbs)⟩

private lemma isExterior_of_hasMissing (n : ℕ) :
    ∀ s : ℤ × ℤ, HasMissing n s → IsExterior n s := by
  induction n with
  | zero => intro s _; exact isExterior_zero s
  | succ n ih =>
    intro s hs R
    have hP := ih (parentSq s) (parent_hasMissing hs) (R + 2)
    obtain ⟨P₂, hR, hpath⟩ := hP
    obtain ⟨s₂, hp2, _, hpath'⟩ := lift_path hpath s rfl hs
    have hnorm := parentSq_norm_le s₂
    rw [hp2] at hnorm
    exact ⟨s₂, by omega, hpath'⟩

end DragonH1Proof

theorem OMA.solution : OMA.R_oeis_a227036_R1.H1 := by
  intro n s hnotext i
  by_contra hnotmem
  have hnotmem' : DragonH1Proof.sqEdge s i ∉ OMA.S_oeis_a227036.dragonEdges n := by
    fin_cases i <;> exact hnotmem
  exact hnotext (DragonH1Proof.isExterior_of_hasMissing n s ⟨i, hnotmem'⟩)
