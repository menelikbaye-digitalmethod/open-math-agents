import OMAReductions.R_oeis_a227036_R1

/-!
# Proof of `oeis-a227036.R1.H2`

Proves that the `n`-th Harter–Heighway dragon curve traverses no grid edge twice
(`(traceEdges (0, 0) (1, 0) (dragonTurns n)).Nodup`).

The proof uses the classic Davis–Knuth subdivision:
1. `dragonTurns (n + 1) = interleave true (dragonTurns n)`, where `interleave` inserts
   alternating `true, false, true, false, ...` turns between consecutive turns of `dragonTurns n`.
2. Under `T(x, y) = (x - y, x + y)`, each step `e` of `D_n` subdivides into two edges `(f₁, f₂)`
   of `D_{n+1}`, where `f₁` is horizontal, `f₂` is vertical (hence `f₁ ≠ f₂`), and an explicit
   `parentEdge : GridEdge → GridEdge` recovers `e` from both `f₁` and `f₂`.
3. By induction on `n`, `Nodup` of `D_n` immediately implies `Nodup` of `D_{n+1}`.
-/

-- Step oeis-a227036.R1.H2: hypothesis H2 of reduction oeis-a227036.R1
-- Credit: @tomduenas

namespace DragonNodupProof

open OMA.S_oeis_a227036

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

end DragonNodupProof

theorem OMA.solution : OMA.R_oeis_a227036_R1.H2 := by
  intro n
  induction n with
  | zero =>
    simp [OMA.S_oeis_a227036.dragonTurns, OMA.S_oeis_a227036.traceEdges]
  | succ n ih =>
    rw [DragonNodupProof.dragonTurns_succ_eq_interleave]
    have hvalid : DragonNodupProof.validState true (0, 0) (1, 0) :=
      Or.inl ⟨rfl, by decide, Or.inl rfl⟩
    simpa [DragonNodupProof.T, DragonNodupProof.subdivideDir] using
      DragonNodupProof.traceEdges_interleave_nodup
        (OMA.S_oeis_a227036.dragonTurns n) true (0, 0) (1, 0) hvalid ih
