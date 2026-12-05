import OMAStatements.S_mo_333948

-- Problem: Normal colorings of bridgeless cubic graphs
-- Upstream: formal-conjectures statements/mo-333948.lean:0 (declaration OMA.S_mo_333948.main)
-- Credit: @tomduenas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_333948

open OMA.S_mo_333948

/-- The 78 edges of House of Graphs 57244 (`u < v`). -/
def hogEdges : List (Fin 52 × Fin 52) :=
  [(0, 1), (0, 2), (0, 3), (1, 48), (1, 49), (2, 47), (2, 51), (3, 46), (3, 50), (4, 5), (4, 6), (4, 39), (5, 28), (5, 38), (6, 27), (6, 37), (7, 9), (7, 12), (7, 30), (8, 9), (8, 10), (8, 29), (9, 13), (10, 30), (10, 35), (11, 31), (11, 32), (11, 33), (12, 15), (12, 29), (13, 20), (13, 22), (14, 16), (14, 17), (14, 31), (15, 16), (15, 23), (16, 26), (17, 18), (17, 23), (18, 26), (18, 34), (19, 20), (19, 24), (19, 36), (20, 25), (21, 22), (21, 25), (21, 35), (22, 24), (23, 27), (24, 28), (25, 28), (26, 27), (29, 42), (30, 42), (31, 45), (32, 36), (32, 44), (33, 34), (33, 43), (34, 44), (35, 45), (36, 43), (37, 38), (37, 41), (38, 40), (39, 40), (39, 41), (40, 49), (41, 46), (42, 48), (43, 47), (44, 47), (45, 46), (48, 51), (49, 50), (50, 51)]

lemma hogEdges_length : hogEdges.length = 78 := by decide

def eFst (e : Fin 78) : Fin 52 := (hogEdges[e.1]'(by rw [hogEdges_length]; exact e.2)).1
def eSnd (e : Fin 78) : Fin 52 := (hogEdges[e.1]'(by rw [hogEdges_length]; exact e.2)).2

/-- The 3 incident edge indices at each vertex of HoG 57244. -/
def inc3List : List (Fin 78 × Fin 78 × Fin 78) :=
  [(0, 1, 2), (0, 3, 4), (1, 5, 6), (2, 7, 8), (9, 10, 11), (9, 12, 13), (10, 14, 15), (16, 17, 18), (19, 20, 21), (16, 19, 22), (20, 23, 24), (25, 26, 27), (17, 28, 29), (22, 30, 31), (32, 33, 34), (28, 35, 36), (32, 35, 37), (33, 38, 39), (38, 40, 41), (42, 43, 44), (30, 42, 45), (46, 47, 48), (31, 46, 49), (36, 39, 50), (43, 49, 51), (45, 47, 52), (37, 40, 53), (14, 50, 53), (12, 51, 52), (21, 29, 54), (18, 23, 55), (25, 34, 56), (26, 57, 58), (27, 59, 60), (41, 59, 61), (24, 48, 62), (44, 57, 63), (15, 64, 65), (13, 64, 66), (11, 67, 68), (66, 67, 69), (65, 68, 70), (54, 55, 71), (60, 63, 72), (58, 61, 73), (56, 62, 74), (7, 70, 74), (5, 72, 73), (3, 71, 75), (4, 69, 76), (8, 76, 77), (6, 75, 77)]

lemma inc3List_length : inc3List.length = 52 := by decide

def inc3 (v : Fin 52) : Fin 3 → Fin 78
  | 0 => (inc3List[v.1]'(by rw [inc3List_length]; exact v.2)).1
  | 1 => (inc3List[v.1]'(by rw [inc3List_length]; exact v.2)).2.1
  | 2 => (inc3List[v.1]'(by rw [inc3List_length]; exact v.2)).2.2

/-- HoG 57244 as a `LooplessGraph 52 78`. -/
def G : LooplessGraph 52 78 where
  ends e := s(eFst e, eSnd e)
  noLoops e := by
    rw [Sym2.mk_isDiag_iff]
    revert e; decide

lemma mem_incident_iff (v : Fin 52) (e : Fin 78) :
    e ∈ G.incident v ↔ (v == eFst e || v == eSnd e) = true := by
  simp [LooplessGraph.incident, G, Sym2.mem_iff, Bool.or_eq_true, beq_iff_eq]

lemma incident_eq_triple (v : Fin 52) :
    G.incident v = {inc3 v 0, inc3 v 1, inc3 v 2} := by
  have hcheck : ∀ (v : Fin 52) (e : Fin 78),
      (v == eFst e || v == eSnd e) = (e == inc3 v 0 || e == inc3 v 1 || e == inc3 v 2) := by
    decide
  ext e
  rw [mem_incident_iff, hcheck v e]
  simp [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, beq_iff_eq, or_assoc]

lemma inc3_distinct (v : Fin 52) :
    inc3 v 0 ≠ inc3 v 1 ∧ inc3 v 0 ≠ inc3 v 2 ∧ inc3 v 1 ≠ inc3 v 2 := by
  revert v; decide

lemma G_cubic : ∀ v, (G.incident v).card = 3 := by
  intro v
  rw [incident_eq_triple v]
  obtain ⟨h01, h02, h12⟩ := inc3_distinct v
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h12]
  · simp [h01, h02]

def edgeMatches (e : Fin 78) (u v : Fin 52) : Bool :=
  u != v && ((eFst e == u && eSnd e == v) || (eFst e == v && eSnd e == u))

lemma adj_of_edgeMatches {keep : Fin 78 → Prop} {e : Fin 78} {u v : Fin 52}
    (hkeep : keep e) (hm : edgeMatches e u v = true) :
    (G.underlying keep).Adj u v := by
  simp only [edgeMatches, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hm
  refine ⟨hm.1, Or.inl ⟨e, hkeep, ?_⟩⟩
  rcases hm.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

def checkChainTo (u tgt : Fin 52) (vs : List (Fin 52)) (es : List (Fin 78)) : Bool :=
  match vs, es with
  | [], [] => u == tgt
  | v :: vs', e :: es' => edgeMatches e u v && checkChainTo v tgt vs' es'
  | _, _ => false

lemma walk_of_checkChainTo {keep : Fin 78 → Prop} :
    ∀ (u tgt : Fin 52) (vs : List (Fin 52)) (es : List (Fin 78)),
      checkChainTo u tgt vs es = true →
      (∀ e ∈ es, keep e) →
      ∃ w : (G.underlying keep).Walk u tgt, w.support = u :: vs
  | u, tgt, [], [], hc, _ => by
    simp only [checkChainTo, beq_iff_eq] at hc
    subst hc
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | u, tgt, v :: vs', e :: es', hc, hk => by
    simp only [checkChainTo, Bool.and_eq_true] at hc
    have hadj := adj_of_edgeMatches (hk e (by simp)) hc.1
    obtain ⟨w', hsupp⟩ := walk_of_checkChainTo v tgt vs' es' hc.2 (fun e' he' => hk e' (by simp [he']))
    exact ⟨SimpleGraph.Walk.cons hadj w', by simp [SimpleGraph.Walk.support_cons, hsupp]⟩
  | _, _, [], _ :: _, hc, _ => by simp [checkChainTo] at hc
  | _, _, _ :: _, [], hc, _ => by simp [checkChainTo] at hc

def hamTail : List (Fin 52) := [1, 48, 51, 2, 47, 43, 33, 11, 31, 14, 16, 26, 27, 6, 4, 5, 38, 37, 41, 39, 40, 49, 50, 3, 46, 45, 35, 10, 8, 9, 7, 30, 42, 29, 12, 15, 23, 17, 18, 34, 44, 32, 36, 19, 20, 13, 22, 21, 25, 28, 24]
def hamEdges : List (Fin 78) := [0, 3, 75, 6, 5, 72, 60, 27, 25, 34, 32, 37, 53, 14, 10, 9, 13, 64, 65, 68, 67, 69, 76, 8, 7, 74, 62, 24, 20, 19, 16, 18, 55, 54, 29, 28, 36, 39, 38, 41, 61, 58, 57, 44, 42, 30, 31, 46, 47, 52, 51]

lemma G_ham : G.hasHamiltonianPath := by
  have hchain : checkChainTo 0 24 hamTail hamEdges = true := by decide
  have hcount : ∀ w : Fin 52, (0 :: hamTail).count w = 1 := by decide
  obtain ⟨p, hsupp⟩ := walk_of_checkChainTo (keep := fun _ => True) 0 24 hamTail hamEdges hchain (fun _ _ => trivial)
  exact ⟨0, 24, p, fun w => by simpa [hsupp] using hcount w⟩

def bridgePaths : List (List (Fin 52) × List (Fin 78)) := [
  ([2, 51, 48, 1], [1, 6, 75, 3]),
  ([1, 48, 51, 2], [0, 3, 75, 6]),
  ([1, 49, 50, 3], [0, 4, 76, 8]),
  ([0, 2, 51, 48], [0, 1, 6, 75]),
  ([0, 3, 50, 49], [0, 2, 8, 76]),
  ([0, 3, 46, 45, 31, 11, 32, 44, 47], [1, 2, 7, 74, 56, 25, 26, 58, 73]),
  ([0, 1, 48, 51], [1, 0, 3, 75]),
  ([50, 49, 40, 39, 41, 46], [8, 76, 69, 67, 68, 70]),
  ([0, 1, 49, 50], [2, 0, 4, 76]),
  ([6, 37, 38, 5], [10, 15, 64, 13]),
  ([5, 38, 37, 6], [9, 13, 64, 15]),
  ([5, 38, 40, 39], [9, 13, 66, 67]),
  ([4, 39, 41, 46, 45, 35, 21, 25, 28], [9, 11, 68, 70, 74, 62, 48, 47, 52]),
  ([4, 6, 37, 38], [9, 10, 15, 64]),
  ([37, 41, 46, 45, 31, 14, 16, 26, 27], [15, 65, 70, 74, 56, 34, 32, 37, 53]),
  ([4, 5, 38, 37], [10, 9, 13, 64]),
  ([12, 29, 8, 9], [17, 29, 21, 19]),
  ([9, 8, 29, 12], [16, 19, 21, 29]),
  ([9, 8, 10, 30], [16, 19, 20, 23]),
  ([10, 30, 7, 9], [20, 23, 18, 16]),
  ([9, 7, 30, 10], [19, 16, 18, 23]),
  ([9, 7, 12, 29], [19, 16, 17, 29]),
  ([8, 10, 35, 21, 22, 13], [19, 20, 24, 48, 46, 31]),
  ([8, 9, 7, 30], [20, 19, 16, 18]),
  ([8, 9, 13, 22, 21, 35], [20, 19, 22, 31, 46, 48]),
  ([33, 34, 18, 17, 14, 31], [27, 59, 41, 38, 33, 34]),
  ([33, 34, 44, 32], [27, 59, 61, 58]),
  ([32, 36, 43, 33], [26, 57, 63, 60]),
  ([7, 30, 10, 35, 45, 31, 14, 16, 15], [17, 18, 23, 24, 62, 56, 34, 32, 35]),
  ([7, 9, 8, 29], [17, 16, 19, 21]),
  ([22, 21, 25, 20], [31, 46, 47, 45]),
  ([20, 19, 24, 22], [30, 42, 43, 49]),
  ([17, 18, 26, 16], [33, 38, 40, 37]),
  ([16, 15, 23, 17], [32, 35, 36, 39]),
  ([17, 18, 34, 33, 11, 31], [33, 38, 41, 59, 27, 25]),
  ([23, 17, 14, 16], [36, 39, 33, 32]),
  ([16, 14, 17, 23], [35, 32, 33, 39]),
  ([14, 17, 18, 26], [32, 33, 38, 40]),
  ([14, 16, 26, 18], [33, 32, 37, 40]),
  ([14, 16, 15, 23], [33, 32, 35, 36]),
  ([17, 14, 16, 26], [38, 33, 32, 37]),
  ([17, 14, 31, 11, 33, 34], [38, 33, 34, 25, 27, 59]),
  ([24, 22, 13, 20], [43, 49, 31, 30]),
  ([20, 13, 22, 24], [42, 30, 31, 49]),
  ([20, 25, 21, 35, 45, 31, 11, 32, 36], [42, 45, 47, 48, 62, 56, 25, 26, 57]),
  ([13, 22, 21, 25], [30, 31, 46, 47]),
  ([25, 20, 13, 22], [47, 45, 30, 31]),
  ([22, 13, 20, 25], [46, 31, 30, 45]),
  ([22, 13, 9, 8, 10, 35], [46, 31, 22, 19, 20, 24]),
  ([13, 20, 19, 24], [31, 30, 42, 43]),
  ([15, 16, 26, 27], [36, 35, 37, 53]),
  ([19, 20, 25, 28], [43, 42, 45, 52]),
  ([20, 19, 24, 28], [45, 42, 43, 51]),
  ([16, 15, 23, 27], [37, 35, 36, 50]),
  ([8, 10, 30, 42], [21, 20, 23, 55]),
  ([7, 12, 29, 42], [18, 17, 29, 54]),
  ([11, 32, 36, 19, 20, 25, 21, 35, 45], [25, 26, 57, 44, 42, 45, 47, 48, 62]),
  ([11, 33, 43, 36], [26, 27, 60, 63]),
  ([11, 33, 34, 44], [26, 27, 59, 61]),
  ([11, 32, 44, 34], [27, 26, 58, 61]),
  ([11, 32, 36, 43], [27, 26, 57, 63]),
  ([33, 11, 32, 44], [59, 27, 26, 58]),
  ([10, 8, 29, 12, 15, 16, 14, 31, 45], [24, 20, 21, 29, 28, 35, 32, 34, 56]),
  ([32, 11, 33, 43], [57, 26, 27, 60]),
  ([6, 4, 5, 38], [15, 10, 9, 13]),
  ([6, 4, 39, 41], [15, 10, 11, 68]),
  ([5, 4, 39, 40], [13, 9, 11, 67]),
  ([4, 5, 38, 40], [11, 9, 13, 66]),
  ([4, 6, 37, 41], [11, 10, 15, 65]),
  ([39, 41, 46, 3, 50, 49], [67, 68, 70, 7, 8, 76]),
  ([39, 40, 49, 50, 3, 46], [68, 67, 69, 76, 8, 7]),
  ([30, 10, 35, 45, 46, 3, 0, 1, 48], [55, 23, 24, 62, 74, 7, 2, 0, 3]),
  ([33, 34, 44, 47], [60, 59, 61, 73]),
  ([32, 36, 43, 47], [58, 57, 63, 72]),
  ([31, 11, 32, 44, 47, 2, 0, 3, 46], [56, 25, 26, 58, 73, 5, 1, 2, 7]),
  ([1, 0, 2, 51], [3, 0, 1, 6]),
  ([1, 0, 3, 50], [4, 0, 2, 8]),
  ([3, 0, 2, 51], [8, 2, 1, 6]),
]

lemma bridgePaths_length : bridgePaths.length = 78 := by decide

lemma G_bridgeless : G.bridgeless := by
  have hok : ∀ e : Fin 78,
      let p := bridgePaths[e.1]'(by rw [bridgePaths_length]; exact e.2)
      checkChainTo (eFst e) (eSnd e) p.1 p.2 = true ∧ !(p.2.contains e) := by decide
  intro e u v he
  obtain ⟨hc, hnotmem⟩ := hok e
  let p := bridgePaths[e.1]'(by rw [bridgePaths_length]; exact e.2)
  have hkeep : ∀ f ∈ p.2, f ≠ e := by
    intro f hf heq
    subst heq
    exact Bool.eq_false_iff.mp (by simpa using hnotmem) (List.contains_iff_mem.mpr hf)
  obtain ⟨w, _⟩ := walk_of_checkChainTo (eFst e) (eSnd e) p.1 p.2 hc hkeep
  have hreach : (G.underlying (fun f => f ≠ e)).Reachable (eFst e) (eSnd e) := ⟨w⟩
  have huv : (u = eFst e ∧ v = eSnd e) ∨ (u = eSnd e ∧ v = eFst e) := by
    have : s(u, v) = s(eFst e, eSnd e) := he.symm
    exact Sym2.eq_iff.mp this
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hreach
  · exact hreach.symm

/-! ### Part 2: Normal coloring pairs, compatibility, and S₅ symmetry -/

def pairs10 : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | 9 => (3, 4)

def inPair (m : Fin 10) (c : Fin 5) : Bool :=
  let p := pairs10 m
  c == p.1 || c == p.2

def compat (m1 m2 : Fin 10) : Bool :=
  match m1.1 with
  | 0 => m2.1 == 0 || m2.1 == 7 || m2.1 == 8 || m2.1 == 9
  | 1 => m2.1 == 1 || m2.1 == 5 || m2.1 == 6 || m2.1 == 9
  | 2 => m2.1 == 2 || m2.1 == 4 || m2.1 == 6 || m2.1 == 8
  | 3 => m2.1 == 3 || m2.1 == 4 || m2.1 == 5 || m2.1 == 7
  | 4 => m2.1 == 2 || m2.1 == 3 || m2.1 == 4 || m2.1 == 9
  | 5 => m2.1 == 1 || m2.1 == 3 || m2.1 == 5 || m2.1 == 8
  | 6 => m2.1 == 1 || m2.1 == 2 || m2.1 == 6 || m2.1 == 7
  | 7 => m2.1 == 0 || m2.1 == 3 || m2.1 == 6 || m2.1 == 7
  | 8 => m2.1 == 0 || m2.1 == 2 || m2.1 == 5 || m2.1 == 8
  | 9 => m2.1 == 0 || m2.1 == 1 || m2.1 == 4 || m2.1 == 9
  | _ => false

lemma compat_symm (m1 m2 : Fin 10) : compat m1 m2 = compat m2 m1 := by
  revert m1 m2; decide

def NormalVertex (m : Fin 10) (c0 c1 c2 : Fin 5) : Prop :=
  c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 ∧
  inPair m c0 = false ∧ inPair m c1 = false ∧ inPair m c2 = false

def NormalAssign (color : Fin 78 → Fin 5) (miss : Fin 52 → Fin 10) : Prop :=
  (∀ v : Fin 52, NormalVertex (miss v) (color (inc3 v 0)) (color (inc3 v 1)) (color (inc3 v 2))) ∧
  (∀ e : Fin 78, compat (miss (eFst e)) (miss (eSnd e)) = true)

abbrev Perm5Tup := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5

def permsChunks : List (List Perm5Tup) := [
  [(0, 1, 2, 3, 4), (0, 1, 2, 4, 3), (0, 1, 3, 2, 4), (0, 1, 3, 4, 2), (0, 1, 4, 2, 3), (0, 1, 4, 3, 2), (0, 2, 1, 3, 4), (0, 2, 1, 4, 3), (0, 2, 3, 1, 4), (0, 2, 3, 4, 1)],
  [(0, 2, 4, 1, 3), (0, 2, 4, 3, 1), (0, 3, 1, 2, 4), (0, 3, 1, 4, 2), (0, 3, 2, 1, 4), (0, 3, 2, 4, 1), (0, 3, 4, 1, 2), (0, 3, 4, 2, 1), (0, 4, 1, 2, 3), (0, 4, 1, 3, 2)],
  [(0, 4, 2, 1, 3), (0, 4, 2, 3, 1), (0, 4, 3, 1, 2), (0, 4, 3, 2, 1), (1, 0, 2, 3, 4), (1, 0, 2, 4, 3), (1, 0, 3, 2, 4), (1, 0, 3, 4, 2), (1, 0, 4, 2, 3), (1, 0, 4, 3, 2)],
  [(1, 2, 0, 3, 4), (1, 2, 0, 4, 3), (1, 2, 3, 0, 4), (1, 2, 3, 4, 0), (1, 2, 4, 0, 3), (1, 2, 4, 3, 0), (1, 3, 0, 2, 4), (1, 3, 0, 4, 2), (1, 3, 2, 0, 4), (1, 3, 2, 4, 0)],
  [(1, 3, 4, 0, 2), (1, 3, 4, 2, 0), (1, 4, 0, 2, 3), (1, 4, 0, 3, 2), (1, 4, 2, 0, 3), (1, 4, 2, 3, 0), (1, 4, 3, 0, 2), (1, 4, 3, 2, 0), (2, 0, 1, 3, 4), (2, 0, 1, 4, 3)],
  [(2, 0, 3, 1, 4), (2, 0, 3, 4, 1), (2, 0, 4, 1, 3), (2, 0, 4, 3, 1), (2, 1, 0, 3, 4), (2, 1, 0, 4, 3), (2, 1, 3, 0, 4), (2, 1, 3, 4, 0), (2, 1, 4, 0, 3), (2, 1, 4, 3, 0)],
  [(2, 3, 0, 1, 4), (2, 3, 0, 4, 1), (2, 3, 1, 0, 4), (2, 3, 1, 4, 0), (2, 3, 4, 0, 1), (2, 3, 4, 1, 0), (2, 4, 0, 1, 3), (2, 4, 0, 3, 1), (2, 4, 1, 0, 3), (2, 4, 1, 3, 0)],
  [(2, 4, 3, 0, 1), (2, 4, 3, 1, 0), (3, 0, 1, 2, 4), (3, 0, 1, 4, 2), (3, 0, 2, 1, 4), (3, 0, 2, 4, 1), (3, 0, 4, 1, 2), (3, 0, 4, 2, 1), (3, 1, 0, 2, 4), (3, 1, 0, 4, 2)],
  [(3, 1, 2, 0, 4), (3, 1, 2, 4, 0), (3, 1, 4, 0, 2), (3, 1, 4, 2, 0), (3, 2, 0, 1, 4), (3, 2, 0, 4, 1), (3, 2, 1, 0, 4), (3, 2, 1, 4, 0), (3, 2, 4, 0, 1), (3, 2, 4, 1, 0)],
  [(3, 4, 0, 1, 2), (3, 4, 0, 2, 1), (3, 4, 1, 0, 2), (3, 4, 1, 2, 0), (3, 4, 2, 0, 1), (3, 4, 2, 1, 0), (4, 0, 1, 2, 3), (4, 0, 1, 3, 2), (4, 0, 2, 1, 3), (4, 0, 2, 3, 1)],
  [(4, 0, 3, 1, 2), (4, 0, 3, 2, 1), (4, 1, 0, 2, 3), (4, 1, 0, 3, 2), (4, 1, 2, 0, 3), (4, 1, 2, 3, 0), (4, 1, 3, 0, 2), (4, 1, 3, 2, 0), (4, 2, 0, 1, 3), (4, 2, 0, 3, 1)],
  [(4, 2, 1, 0, 3), (4, 2, 1, 3, 0), (4, 2, 3, 0, 1), (4, 2, 3, 1, 0), (4, 3, 0, 1, 2), (4, 3, 0, 2, 1), (4, 3, 1, 0, 2), (4, 3, 1, 2, 0), (4, 3, 2, 0, 1), (4, 3, 2, 1, 0)],
]

def perms120 : List Perm5Tup := permsChunks.flatten

lemma forall_perms120 {P : Perm5Tup → Prop} [DecidablePred P]
    (h : permsChunks.all (fun ch => ch.all fun p => decide (P p)) = true) :
    ∀ p ∈ perms120, P p := by
  intro p hp
  rw [perms120, List.mem_flatten] at hp
  rcases hp with ⟨ch, hch, hpch⟩
  rw [List.all_eq_true] at h
  have hc := h ch hch
  rw [List.all_eq_true] at hc
  exact of_decide_eq_true (hc p hpch)

def applyP5 (p : Perm5Tup) : Fin 5 → Fin 5
  | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2.1 | 4 => p.2.2.2.2

def invP5 (p : Perm5Tup) (y : Fin 5) : Fin 5 :=
  if p.1 == y then 0 else if p.2.1 == y then 1 else if p.2.2.1 == y then 2 else if p.2.2.2.1 == y then 3 else 4

def invPermTup (p : Perm5Tup) : Perm5Tup :=
  (invP5 p 0, invP5 p 1, invP5 p 2, invP5 p 3, invP5 p 4)

lemma perms120_inv : ∀ p ∈ perms120,
    (∀ x : Fin 5, invP5 p (applyP5 p x) = x) ∧ (∀ x : Fin 5, applyP5 p (invP5 p x) = x) :=
  forall_perms120 (by decide)

lemma invPermTup_mem : ∀ p ∈ perms120, invPermTup p ∈ perms120 := by
  refine forall_perms120 (by
    have hchk : permsChunks.all (fun ch => ch.all fun p => permsChunks.any fun ch2 => ch2.contains (invPermTup p)) = true := by decide
    rw [List.all_eq_true] at hchk ⊢
    intro ch hch
    have h1 := hchk ch hch
    rw [List.all_eq_true] at h1 ⊢
    intro p hp
    have h2 := h1 p hp
    rw [List.any_eq_true] at h2
    rcases h2 with ⟨ch2, hch2, hm2⟩
    exact decide_eq_true (List.mem_flatten.mpr ⟨ch2, hch2, List.contains_iff_mem.mp hm2⟩))

def equivOfPermTup (p : Perm5Tup) (hp : p ∈ perms120) : Equiv.Perm (Fin 5) where
  toFun := applyP5 p
  invFun := invP5 p
  left_inv := (perms120_inv p hp).1
  right_inv := (perms120_inv p hp).2

lemma exists_perm_map3 (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin 5), σ a = 0 ∧ σ b = 1 ∧ σ c = 2 := by
  have h : ∀ x y z : Fin 5, !(x != y && x != z && y != z) ||
      (permsChunks.any fun ch => ch.any fun p => applyP5 p x == 0 && applyP5 p y == 1 && applyP5 p z == 2) := by decide
  have ha := h a b c
  have hb : (permsChunks.any fun ch => ch.any fun p => applyP5 p a == 0 && applyP5 p b == 1 && applyP5 p c == 2) = true := by
    simpa [bne_iff_ne, hab, hac, hbc] using ha
  rw [List.any_eq_true] at hb
  rcases hb with ⟨ch, hch, hmap⟩
  rw [List.any_eq_true] at hmap
  rcases hmap with ⟨p, hp, hmap⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hmap
  exact ⟨equivOfPermTup p (List.mem_flatten.mpr ⟨ch, hch, hp⟩), hmap.1.1, hmap.1.2, hmap.2⟩

lemma isNormalColoring_comp (σ : Equiv.Perm (Fin 5)) {color : Fin 78 → Fin 5}
    (hc : IsNormalColoring G color) : IsNormalColoring G (σ ∘ color) := by
  refine ⟨fun v => σ.injective.injOn.comp (hc.1 v) (Set.mapsTo_univ _ _), ?_⟩
  intro e u v he
  have hc_uv := hc.2 e u v he
  dsimp only at hc_uv ⊢
  rw [← Finset.image_image (f := color) (g := σ), Finset.card_image_of_injective _ σ.injective]
  exact hc_uv

lemma exists_miss_of_three_distinct {c0 c1 c2 : Fin 5}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    ∃ m : Fin 10, inPair m c0 = false ∧ inPair m c1 = false ∧ inPair m c2 = false := by
  have h : ∀ x y z : Fin 5, !(x != y && x != z && y != z) ||
      ((List.finRange 10).any fun m => !inPair m x && !inPair m y && !inPair m z) := by decide
  have ha := h c0 c1 c2
  have hb : ((List.finRange 10).any fun m => !inPair m c0 && !inPair m c1 && !inPair m c2) = true := by
    simpa [bne_iff_ne, h01, h02, h12] using ha
  rw [List.any_eq_true] at hb
  rcases hb with ⟨m, _, hm⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
  exact ⟨m, hm.1.1, hm.1.2, hm.2⟩

lemma triple_image_eq_filter {c0 c1 c2 : Fin 5} {m : Fin 10}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (hm0 : inPair m c0 = false) (hm1 : inPair m c1 = false) (hm2 : inPair m c2 = false) :
    ({c0, c1, c2} : Finset (Fin 5)) = Finset.univ.filter (fun c => inPair m c = false) := by
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hc with rfl | rfl | rfl <;> assumption
  · have hflt : ∀ m : Fin 10, (Finset.univ.filter (fun c : Fin 5 => inPair m c = false)).card ≤ 3 := by
      decide
    have hcard : ({c0, c1, c2} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, h02]
    rw [hcard]
    exact hflt m

lemma compat_of_union_card {mu mv : Fin 10}
    (h : ((Finset.univ.filter (fun c : Fin 5 => inPair mu c = false) ∪
           Finset.univ.filter (fun c : Fin 5 => inPair mv c = false)).card = 3) ∨
         ((Finset.univ.filter (fun c : Fin 5 => inPair mu c = false) ∪
           Finset.univ.filter (fun c : Fin 5 => inPair mv c = false)).card = 5)) :
    compat mu mv = true := by
  have hall : ∀ m1 m2 : Fin 10,
      !((Finset.univ.filter (fun c : Fin 5 => inPair m1 c = false) ∪
         Finset.univ.filter (fun c : Fin 5 => inPair m2 c = false)).card == 3 ||
        (Finset.univ.filter (fun c : Fin 5 => inPair m1 c = false) ∪
         Finset.univ.filter (fun c : Fin 5 => inPair m2 c = false)).card == 5) ||
      compat m1 m2 = true := by decide
  have hx := hall mu mv
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hx
  rcases hx with ⟨hne3, hne5⟩ | hc
  · rcases h with h3 | h5
    · exact absurd h3 hne3
    · exact absurd h5 hne5
  · exact of_decide_eq_true hc

lemma normalAssign_normalized_of_isNormalColoring {color0 : Fin 78 → Fin 5}
    (hc0 : IsNormalColoring G color0) :
    ∃ (color : Fin 78 → Fin 5) (miss : Fin 52 → Fin 10),
      NormalAssign color miss ∧ miss 45 = 9 ∧
      color 74 = 0 ∧ color 56 = 1 ∧ color 62 = 2 := by
  have h45_inc : inc3 45 0 = 56 ∧ inc3 45 1 = 62 ∧ inc3 45 2 = 74 := by decide
  have h45_inj := hc0.1 45
  have h56_mem : (56 : Fin 78) ∈ (G.incident 45 : Set (Fin 78)) := by
    change (56 : Fin 78) ∈ G.incident 45; rw [incident_eq_triple 45, h45_inc.1]; simp
  have h62_mem : (62 : Fin 78) ∈ (G.incident 45 : Set (Fin 78)) := by
    change (62 : Fin 78) ∈ G.incident 45; rw [incident_eq_triple 45, h45_inc.2.1]; simp
  have h74_mem : (74 : Fin 78) ∈ (G.incident 45 : Set (Fin 78)) := by
    change (74 : Fin 78) ∈ G.incident 45; rw [incident_eq_triple 45, h45_inc.2.2]; simp
  have h74_56 : color0 74 ≠ color0 56 := fun h => by absurd h45_inj h74_mem h56_mem h; decide
  have h74_62 : color0 74 ≠ color0 62 := fun h => by absurd h45_inj h74_mem h62_mem h; decide
  have h56_62 : color0 56 ≠ color0 62 := fun h => by absurd h45_inj h56_mem h62_mem h; decide
  obtain ⟨σ, hσ74, hσ56, hσ62⟩ := exists_perm_map3 (color0 74) (color0 56) (color0 62) h74_56 h74_62 h56_62
  let color := σ ∘ color0
  have hc : IsNormalColoring G color := isNormalColoring_comp σ hc0
  have hmiss_ex : ∀ v : Fin 52, ∃ m : Fin 10, NormalVertex m (color (inc3 v 0)) (color (inc3 v 1)) (color (inc3 v 2)) := by
    intro v
    have hv_inj := hc.1 v
    have hm0 : inc3 v 0 ∈ (G.incident v : Set (Fin 78)) := by change inc3 v 0 ∈ G.incident v; rw [incident_eq_triple]; simp
    have hm1 : inc3 v 1 ∈ (G.incident v : Set (Fin 78)) := by change inc3 v 1 ∈ G.incident v; rw [incident_eq_triple]; simp
    have hm2 : inc3 v 2 ∈ (G.incident v : Set (Fin 78)) := by change inc3 v 2 ∈ G.incident v; rw [incident_eq_triple]; simp
    have hdn := inc3_distinct v
    have h01 : color (inc3 v 0) ≠ color (inc3 v 1) := fun h => hdn.1 (hv_inj hm0 hm1 h)
    have h02 : color (inc3 v 0) ≠ color (inc3 v 2) := fun h => hdn.2.1 (hv_inj hm0 hm2 h)
    have h12 : color (inc3 v 1) ≠ color (inc3 v 2) := fun h => hdn.2.2 (hv_inj hm1 hm2 h)
    obtain ⟨m, hm⟩ := exists_miss_of_three_distinct h01 h02 h12
    exact ⟨m, h01, h02, h12, hm⟩
  classical
  choose miss hmiss using hmiss_ex
  have hcompat : ∀ e : Fin 78, compat (miss (eFst e)) (miss (eSnd e)) = true := by
    intro e
    have he_card := hc.2 e (eFst e) (eSnd e) rfl
    dsimp only at he_card
    have himg : ∀ v : Fin 52, (G.incident v).image color = Finset.univ.filter (fun c => inPair (miss v) c = false) := by
      intro v
      rw [incident_eq_triple v]
      simp only [Finset.image_insert, Finset.image_singleton]
      obtain ⟨a01, a02, a12, m0, m1, m2⟩ := hmiss v
      exact triple_image_eq_filter a01 a02 a12 m0 m1 m2
    rw [Finset.image_union, himg (eFst e), himg (eSnd e)] at he_card
    exact compat_of_union_card he_card
  have h45_miss : miss 45 = 9 := by
    obtain ⟨_, _, _, hm0, hm1, hm2⟩ := hmiss 45
    rw [h45_inc.1] at hm0
    rw [h45_inc.2.1] at hm1
    rw [h45_inc.2.2] at hm2
    change inPair (miss 45) (color 56) = false at hm0
    change inPair (miss 45) (color 62) = false at hm1
    change inPair (miss 45) (color 74) = false at hm2
    have hc56 : color 56 = 1 := hσ56
    have hc62 : color 62 = 2 := hσ62
    have hc74 : color 74 = 0 := hσ74
    rw [hc56] at hm0; rw [hc62] at hm1; rw [hc74] at hm2
    have huniq : ∀ m : Fin 10, inPair m 1 = false → inPair m 2 = false → inPair m 0 = false → m = 9 := by decide
    exact huniq (miss 45) hm0 hm1 hm2
  exact ⟨color, miss, ⟨hmiss, hcompat⟩, h45_miss, hσ74, hσ56, hσ62⟩

/-! ### Part 3: W multipole invariants (`199`-node DFS + `S₅` orbit) -/

def pack1 (m : Fin 10) (c : Fin 5) : Nat := m.1 * 5 + c.1
def pack4 (m0 : Fin 10) (c0 : Fin 5) (m1 : Fin 10) (c1 : Fin 5)
    (m2 : Fin 10) (c2 : Fin 5) (m3 : Fin 10) (c3 : Fin 5) : Nat :=
  pack1 m0 c0 + 50 * (pack1 m1 c1 + 50 * (pack1 m2 c2 + 50 * pack1 m3 c3))

abbrev VTriple := Fin 10 × Fin 5 × Fin 5 × Fin 5

def triplesByC0 : Fin 5 → List VTriple
  | 0 => [(4, 0, 3, 4), (4, 0, 4, 3), (5, 0, 2, 4), (5, 0, 4, 2), (6, 0, 2, 3), (6, 0, 3, 2), (7, 0, 1, 4), (7, 0, 4, 1), (8, 0, 1, 3), (8, 0, 3, 1), (9, 0, 1, 2), (9, 0, 2, 1)]
  | 1 => [(1, 1, 3, 4), (1, 1, 4, 3), (2, 1, 2, 4), (2, 1, 4, 2), (3, 1, 2, 3), (3, 1, 3, 2), (7, 1, 0, 4), (7, 1, 4, 0), (8, 1, 0, 3), (8, 1, 3, 0), (9, 1, 0, 2), (9, 1, 2, 0)]
  | 2 => [(0, 2, 3, 4), (0, 2, 4, 3), (2, 2, 1, 4), (2, 2, 4, 1), (3, 2, 1, 3), (3, 2, 3, 1), (5, 2, 0, 4), (5, 2, 4, 0), (6, 2, 0, 3), (6, 2, 3, 0), (9, 2, 0, 1), (9, 2, 1, 0)]
  | 3 => [(0, 3, 2, 4), (0, 3, 4, 2), (1, 3, 1, 4), (1, 3, 4, 1), (3, 3, 1, 2), (3, 3, 2, 1), (4, 3, 0, 4), (4, 3, 4, 0), (6, 3, 0, 2), (6, 3, 2, 0), (8, 3, 0, 1), (8, 3, 1, 0)]
  | 4 => [(0, 4, 2, 3), (0, 4, 3, 2), (1, 4, 1, 3), (1, 4, 3, 1), (2, 4, 1, 2), (2, 4, 2, 1), (4, 4, 0, 3), (4, 4, 3, 0), (5, 4, 0, 2), (5, 4, 2, 0), (7, 4, 0, 1), (7, 4, 1, 0)]

def triplesByC01 : Fin 5 → Fin 5 → List VTriple := fun c0 c1 =>
  match c0.1 * 5 + c1.1 with
  | 1 => [(7, 0, 1, 4), (8, 0, 1, 3), (9, 0, 1, 2)]
  | 2 => [(5, 0, 2, 4), (6, 0, 2, 3), (9, 0, 2, 1)]
  | 3 => [(4, 0, 3, 4), (6, 0, 3, 2), (8, 0, 3, 1)]
  | 4 => [(4, 0, 4, 3), (5, 0, 4, 2), (7, 0, 4, 1)]
  | 5 => [(7, 1, 0, 4), (8, 1, 0, 3), (9, 1, 0, 2)]
  | 7 => [(2, 1, 2, 4), (3, 1, 2, 3), (9, 1, 2, 0)]
  | 8 => [(1, 1, 3, 4), (3, 1, 3, 2), (8, 1, 3, 0)]
  | 9 => [(1, 1, 4, 3), (2, 1, 4, 2), (7, 1, 4, 0)]
  | 10 => [(5, 2, 0, 4), (6, 2, 0, 3), (9, 2, 0, 1)]
  | 11 => [(2, 2, 1, 4), (3, 2, 1, 3), (9, 2, 1, 0)]
  | 13 => [(0, 2, 3, 4), (3, 2, 3, 1), (6, 2, 3, 0)]
  | 14 => [(0, 2, 4, 3), (2, 2, 4, 1), (5, 2, 4, 0)]
  | 15 => [(4, 3, 0, 4), (6, 3, 0, 2), (8, 3, 0, 1)]
  | 16 => [(1, 3, 1, 4), (3, 3, 1, 2), (8, 3, 1, 0)]
  | 17 => [(0, 3, 2, 4), (3, 3, 2, 1), (6, 3, 2, 0)]
  | 19 => [(0, 3, 4, 2), (1, 3, 4, 1), (4, 3, 4, 0)]
  | 20 => [(4, 4, 0, 3), (5, 4, 0, 2), (7, 4, 0, 1)]
  | 21 => [(1, 4, 1, 3), (2, 4, 1, 2), (7, 4, 1, 0)]
  | 22 => [(0, 4, 2, 3), (2, 4, 2, 1), (5, 4, 2, 0)]
  | 23 => [(0, 4, 3, 2), (1, 4, 3, 1), (4, 4, 3, 0)]
  | _ => []

lemma mem_triplesByC0 {m : Fin 10} {c0 c1 c2 : Fin 5} (h : NormalVertex m c0 c1 c2) :
    (m, c0, c1, c2) ∈ triplesByC0 c0 := by
  have hall : ∀ (m : Fin 10) (c0 c1 c2 : Fin 5),
      c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      inPair m c0 = false → inPair m c1 = false → inPair m c2 = false →
      (m, c0, c1, c2) ∈ triplesByC0 c0 := by decide
  obtain ⟨h01, h02, h12, m0, m1, m2⟩ := h
  exact hall m c0 c1 c2 h01 h02 h12 m0 m1 m2

lemma mem_triplesByC01 {m : Fin 10} {c0 c1 c2 : Fin 5} (h : NormalVertex m c0 c1 c2) :
    (m, c0, c1, c2) ∈ triplesByC01 c0 c1 := by
  have hall : ∀ (m : Fin 10) (c0 c1 c2 : Fin 5),
      c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      inPair m c0 = false → inPair m c1 = false → inPair m c2 = false →
      (m, c0, c1, c2) ∈ triplesByC01 c0 c1 := by decide
  obtain ⟨h01, h02, h12, m0, m1, m2⟩ := h
  exact hall m c0 c1 c2 h01 h02 h12 m0 m1 m2

def WCanon9 : List Nat := [2994873, 3119874, 4600473, 5212924, 5869896, 5895447, 5897997, 5989797, 5994897]

def WChunks : List (List Nat) := [
  [255102, 257652, 260202, 285906, 295706, 324170, 333970, 339252, 341802, 352002, 354552, 380103, 382653, 385203, 398361, 417961, 436625, 456225, 464253, 466803, 489753, 492303, 505104, 507654, 510204, 520616, 530416, 558880, 568680, 602004],
  [604554, 614754, 617304, 765306, 770406, 772956, 785902, 795702, 813756, 818856, 826506, 831606, 849670, 859470, 1010812, 1015308, 1020408, 1022958, 1040212, 1062085, 1063758, 1068858, 1103735, 1114758, 1119858, 1133067, 1140309, 1145409, 1147959, 1152667],
  [1184340, 1201509, 1206609, 1216190, 1239759, 1244859, 1398353, 1403061, 1405611, 1410711, 1417953, 1426011, 1433661, 1451511, 1459161, 1474875, 1494475, 1510808, 1528062, 1530612, 1535712, 1540208, 1551012, 1558662, 1574835, 1602012, 1609662, 1616485, 1755318, 1765118],
  [1778064, 1780614, 1785714, 1819345, 1826514, 1834164, 1841395, 1852014, 1859664, 2020604, 2030404, 2040816, 2043366, 2045916, 2051016, 2061216, 2063766, 2073966, 2109880, 2119680, 2133059, 2152659, 2165817, 2168367, 2170917, 2176017, 2186217, 2209840, 2214267, 2224467],
  [2241690, 2255314, 2265114, 2290818, 2293368, 2295918, 2313768, 2323968, 2332095, 2339268, 2349468, 2354145, 2528070, 2530620, 2540820, 2543370, 2551020, 2558670, 2561220, 2574152, 2583952, 2599656, 2609456, 2886527, 2899536, 2903073, 2905623, 2926023, 2933673, 2936223],
  [2950227, 2975486, 2992323, 2994873, 3008782, 3021791, 3040824, 3043374, 3051024, 3058674, 3061224, 3062682, 3087941, 3117324, 3119874, 3140325, 3145425, 3165825, 3170925, 3186603, 3188775, 3193875, 3198975, 3206203, 3224861, 3244461, 3386523, 3390327, 3395427, 3412286],
  [3438777, 3443877, 3448977, 3450223, 3479577, 3484677, 3488236, 3631033, 3656796, 3665829, 3670929, 3675133, 3688779, 3693879, 3698979, 3713146, 3729579, 3734679, 3765330, 3772980, 3778080, 3785730, 3808854, 3818654, 3826530, 3831630, 3834180, 3859866, 3869666, 4008774],
  [4015332, 4022982, 4047291, 4062674, 4076532, 4081632, 4084182, 4091832, 4099482, 4113441, 4131029, 4153083, 4160733, 4169546, 4175129, 4201533, 4206633, 4209183, 4216833, 4224483, 4225896, 4380135, 4382685, 4418385, 4420935, 4437058, 4449812, 4464285, 4466835, 4474485],
  [4478708, 4491462, 4505136, 4507686, 4524523, 4537277, 4581636, 4584186, 4589286, 4591836, 4599486, 4600473, 4613227, 4891043, 4903797, 4918389, 4920939, 4925343, 4938097, 4956639, 4959189, 4964289, 4966839, 4974489, 5005140, 5010240, 5030640, 5035740, 5059309, 5084817],
  [5091159, 5102040, 5104590, 5109690, 5116667, 5130141, 5135241, 5146774, 5172282, 5193891, 5198991, 5212924, 5227041, 5229591, 5234691, 5238432, 5391039, 5405643, 5410743, 5416547, 5425339, 5443893, 5448993, 5450847, 5477043, 5479593, 5484693, 5632695, 5635245, 5645445],
  [5647995, 5694314, 5707068, 5716364, 5729118, 5739795, 5742345, 5744895, 5757696, 5760246, 5781779, 5794533, 5808696, 5811246, 5838129, 5850883, 5864796, 5867346, 5869896, 5895447, 5897997, 5903789, 5916543, 5933697, 5936247, 5938089, 5950843, 5989797, 5992347, 5994897],
]

def WList330 : List Nat := WChunks.flatten

lemma forall_WList330 {P : Nat → Prop} [DecidablePred P]
    (h : WChunks.all (fun ch => ch.all fun w => decide (P w)) = true) :
    ∀ w ∈ WList330, P w := by
  intro w hw
  rw [WList330, List.mem_flatten] at hw
  rcases hw with ⟨ch, hch, hwch⟩
  rw [List.all_eq_true] at h
  have hc := h ch hch
  rw [List.all_eq_true] at hc
  exact of_decide_eq_true (hc w hwch)

def checkWCanonBool : Bool :=
  (triplesByC0 2).all fun (m5, _, c51, c52) =>
    if !compat 9 m5 then true else
    (triplesByC0 0).all fun (m1, _, c11, c12) =>
      if !compat 9 m1 then true else
      (triplesByC0 c51).all fun (m6, _, c61, c62) =>
        if !compat m5 m6 then true else
        (triplesByC01 c11 c61).all fun (m4, _, _, c42) =>
          if !(compat m1 m4 && compat m6 m4) then true else
          (triplesByC0 1).all fun (m2, _, c21, c22) =>
            if !compat 9 m2 then true else
            (triplesByC01 c21 c42).all fun (m3, _, _, c32) =>
              if !(compat m2 m3 && compat m4 m3) then true else
              (triplesByC01 c52 c32).all fun (m7, _, _, c72) =>
                if !(compat m5 m7 && compat m3 m7) then true else
                WCanon9.contains (pack4 m1 c12 m2 c22 m6 c62 m7 c72)

lemma checkWCanonBool_true : checkWCanonBool = true := by decide

structure WColor (fV : Fin 8 → Fin 10) (fE : Fin 10 → Fin 5) (fD : Fin 4 → Fin 5) : Prop where
  v0 : NormalVertex (fV 0) (fE 0) (fE 1) (fE 2)
  v1 : NormalVertex (fV 1) (fE 0) (fE 5) (fD 0)
  v2 : NormalVertex (fV 2) (fE 1) (fE 8) (fD 1)
  v3 : NormalVertex (fV 3) (fE 8) (fE 7) (fE 9)
  v4 : NormalVertex (fV 4) (fE 5) (fE 6) (fE 7)
  v5 : NormalVertex (fV 5) (fE 2) (fE 3) (fE 4)
  v6 : NormalVertex (fV 6) (fE 3) (fE 6) (fD 2)
  v7 : NormalVertex (fV 7) (fE 4) (fE 9) (fD 3)
  c01 : compat (fV 0) (fV 1) = true
  c02 : compat (fV 0) (fV 2) = true
  c05 : compat (fV 0) (fV 5) = true
  c56 : compat (fV 5) (fV 6) = true
  c57 : compat (fV 5) (fV 7) = true
  c14 : compat (fV 1) (fV 4) = true
  c64 : compat (fV 6) (fV 4) = true
  c43 : compat (fV 4) (fV 3) = true
  c23 : compat (fV 2) (fV 3) = true
  c37 : compat (fV 3) (fV 7) = true

lemma w_canon_mem {fV : Fin 8 → Fin 10} {fE : Fin 10 → Fin 5} {fD : Fin 4 → Fin 5}
    (hw : WColor fV fE fD) (hm0 : fV 0 = 9) (he0 : fE 0 = 0) (he1 : fE 1 = 1) (he2 : fE 2 = 2) :
    pack4 (fV 1) (fD 0) (fV 2) (fD 1) (fV 6) (fD 2) (fV 7) (fD 3) ∈ WCanon9 := by
  have hc := checkWCanonBool_true
  simp only [checkWCanonBool, List.all_eq_true] at hc
  have h5 := hc _ (mem_triplesByC0 (he2 ▸ hw.v5))
  have hc05 : compat 9 (fV 5) = true := hm0 ▸ hw.c05
  simp only [hc05, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h5
  have h1 := h5 _ (mem_triplesByC0 (he0 ▸ hw.v1))
  have hc01 : compat 9 (fV 1) = true := hm0 ▸ hw.c01
  simp only [hc01, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
  have h6 := h1 _ (mem_triplesByC0 hw.v6)
  simp only [hw.c56, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h6
  have h4 := h6 _ (mem_triplesByC01 hw.v4)
  simp only [hw.c14, hw.c64, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h4
  have h2 := h4 _ (mem_triplesByC0 (he1 ▸ hw.v2))
  have hc02 : compat 9 (fV 2) = true := hm0 ▸ hw.c02
  simp only [hc02, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h2
  have h3 := h2 _ (mem_triplesByC01 hw.v3)
  simp only [hw.c23, hw.c43, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h3
  have h7 := h3 _ (mem_triplesByC01 hw.v7)
  simp only [hw.c57, hw.c37, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h7
  exact List.contains_iff_mem.mp h7

def pairIdx (a b : Fin 5) : Fin 10 :=
  match a.1 * 5 + b.1 with
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 0
  | 7 => 4
  | 8 => 5
  | 9 => 6
  | 10 => 1
  | 11 => 4
  | 13 => 7
  | 14 => 8
  | 15 => 2
  | 16 => 5
  | 17 => 7
  | 19 => 9
  | 20 => 3
  | 21 => 6
  | 22 => 8
  | 23 => 9
  | _ => 0

def permPair10 (p : Perm5Tup) (m : Fin 10) : Fin 10 :=
  pairIdx (applyP5 p (pairs10 m).1) (applyP5 p (pairs10 m).2)

lemma inPair_permPair10 : ∀ p ∈ perms120, ∀ (m : Fin 10) (c : Fin 5),
    inPair (permPair10 p m) (applyP5 p c) = inPair m c := forall_perms120 (by decide)

lemma compat_permPair10 : ∀ p ∈ perms120, ∀ m1 m2 : Fin 10,
    compat (permPair10 p m1) (permPair10 p m2) = compat m1 m2 := forall_perms120 (by decide)

lemma perm_bij : ∀ p ∈ perms120, ∀ x y : Fin 5, applyP5 p x = applyP5 p y → x = y :=
  forall_perms120 (by decide)

lemma invPermTup_apply : ∀ p ∈ perms120, ∀ x : Fin 5, applyP5 (invPermTup p) (applyP5 p x) = x :=
  forall_perms120 (by decide)

lemma invPermTup_pair : ∀ p ∈ perms120, ∀ m : Fin 10, permPair10 (invPermTup p) (permPair10 p m) = m :=
  forall_perms120 (by decide)

lemma normalVertex_perm (p : Perm5Tup) (hp : p ∈ perms120) {m : Fin 10} {c0 c1 c2 : Fin 5}
    (hv : NormalVertex m c0 c1 c2) :
    NormalVertex (permPair10 p m) (applyP5 p c0) (applyP5 p c1) (applyP5 p c2) := by
  obtain ⟨h01, h02, h12, m0, m1, m2⟩ := hv
  refine ⟨fun h => h01 (perm_bij p hp _ _ h), fun h => h02 (perm_bij p hp _ _ h),
    fun h => h12 (perm_bij p hp _ _ h), ?_, ?_, ?_⟩
  · simpa [inPair_permPair10 p hp] using m0
  · simpa [inPair_permPair10 p hp] using m1
  · simpa [inPair_permPair10 p hp] using m2

lemma exists_permTup_map3 (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p ∈ perms120, applyP5 p a = 0 ∧ applyP5 p b = 1 ∧ applyP5 p c = 2 := by
  have h : ∀ x y z : Fin 5, !(x != y && x != z && y != z) ||
      (permsChunks.any fun ch => ch.any fun p => applyP5 p x == 0 && applyP5 p y == 1 && applyP5 p z == 2) := by decide
  have hx := h a b c
  have hy : (permsChunks.any fun ch => ch.any fun p => applyP5 p a == 0 && applyP5 p b == 1 && applyP5 p c == 2) = true := by
    simpa [bne_iff_ne, hab, hac, hbc] using hx
  rw [List.any_eq_true] at hy
  rcases hy with ⟨ch, hch, hmap⟩
  rw [List.any_eq_true] at hmap
  rcases hmap with ⟨p, hp, hmap⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hmap
  exact ⟨p, List.mem_flatten.mpr ⟨ch, hch, hp⟩, hmap.1.1, hmap.1.2, hmap.2⟩

def pow50 : Fin 4 → Nat | 0 => 1 | 1 => 50 | 2 => 2500 | 3 => 125000
def unpackM (w : Nat) (s : Fin 4) : Fin 10 :=
  ⟨((w / pow50 s) % 50) / 5, by omega⟩
def unpackC (w : Nat) (s : Fin 4) : Fin 5 :=
  ⟨((w / pow50 s) % 50) % 5, by omega⟩

def WBySlotMC (s : Fin 4) (mc : Nat) : List Nat :=
  match s.1 * 50 + mc with
  | 2 => [255102, 257652, 260202, 339252, 341802, 352002, 354552, 785902, 795702, 2574152, 2583952]
  | 3 => [380103, 382653, 385203, 464253, 466803, 489753, 492303, 1398353, 1417953, 3186603, 3206203]
  | 4 => [505104, 507654, 510204, 602004, 604554, 614754, 617304, 2020604, 2030404, 3808854, 3818654]
  | 6 => [285906, 295706, 765306, 770406, 772956, 813756, 818856, 826506, 831606, 2599656, 2609456]
  | 8 => [1015308, 1020408, 1022958, 1063758, 1068858, 1114758, 1119858, 1510808, 1540208, 4437058, 4478708]
  | 9 => [1140309, 1145409, 1147959, 1201509, 1206609, 1239759, 1244859, 2133059, 2152659, 5059309, 5091159]
  | 11 => [398361, 417961, 1403061, 1405611, 1410711, 1426011, 1433661, 1451511, 1459161, 3224861, 3244461]
  | 12 => [1010812, 1040212, 1528062, 1530612, 1535712, 1551012, 1558662, 1602012, 1609662, 4449812, 4491462]
  | 14 => [1778064, 1780614, 1785714, 1826514, 1834164, 1852014, 1859664, 2255314, 2265114, 5694314, 5716364]
  | 16 => [520616, 530416, 2040816, 2043366, 2045916, 2051016, 2061216, 2063766, 2073966, 3859866, 3869666]
  | 17 => [1133067, 1152667, 2165817, 2168367, 2170917, 2176017, 2186217, 2214267, 2224467, 5084817, 5116667]
  | 18 => [1755318, 1765118, 2290818, 2293368, 2295918, 2313768, 2323968, 2339268, 2349468, 5707068, 5729118]
  | 20 => [324170, 333970, 849670, 859470, 2528070, 2530620, 2540820, 2543370, 2551020, 2558670, 2561220]
  | 23 => [2903073, 2905623, 2926023, 2933673, 2936223, 2992323, 2994873, 3386523, 3450223, 4524523, 4600473]
  | 24 => [3040824, 3043374, 3051024, 3058674, 3061224, 3117324, 3119874, 4008774, 4062674, 5146774, 5212924]
  | 25 => [436625, 456225, 1474875, 1494475, 3140325, 3145425, 3165825, 3170925, 3188775, 3193875, 3198975]
  | 27 => [2886527, 2950227, 3390327, 3395427, 3438777, 3443877, 3448977, 3479577, 3484677, 4537277, 4613227]
  | 29 => [3665829, 3670929, 3688779, 3693879, 3698979, 3729579, 3734679, 4131029, 4175129, 5781779, 5838129]
  | 30 => [558880, 568680, 2109880, 2119680, 3765330, 3772980, 3778080, 3785730, 3826530, 3831630, 3834180]
  | 32 => [3008782, 3062682, 4015332, 4022982, 4076532, 4081632, 4084182, 4091832, 4099482, 5172282, 5238432]
  | 33 => [3631033, 3675133, 4153083, 4160733, 4201533, 4206633, 4209183, 4216833, 4224483, 5794533, 5850883]
  | 35 => [1062085, 1103735, 1574835, 1616485, 4380135, 4382685, 4418385, 4420935, 4464285, 4466835, 4474485]
  | 36 => [2899536, 2975486, 3412286, 3488236, 4505136, 4507686, 4581636, 4584186, 4589286, 4591836, 4599486]
  | 39 => [4918389, 4920939, 4956639, 4959189, 4964289, 4966839, 4974489, 5391039, 5425339, 5903789, 5938089]
  | 40 => [1184340, 1216190, 2209840, 2241690, 5005140, 5010240, 5030640, 5035740, 5102040, 5104590, 5109690]
  | 41 => [3021791, 3087941, 4047291, 4113441, 5130141, 5135241, 5193891, 5198991, 5227041, 5229591, 5234691]
  | 43 => [4891043, 4925343, 5405643, 5410743, 5443893, 5448993, 5477043, 5479593, 5484693, 5916543, 5950843]
  | 45 => [1819345, 1841395, 2332095, 2354145, 5632695, 5635245, 5645445, 5647995, 5739795, 5742345, 5744895]
  | 46 => [3656796, 3713146, 4169546, 4225896, 5757696, 5760246, 5808696, 5811246, 5864796, 5867346, 5869896]
  | 47 => [4903797, 4938097, 5416547, 5450847, 5895447, 5897997, 5933697, 5936247, 5989797, 5992347, 5994897]
  | 52 => [255102, 380103, 505104, 1765118, 2265114, 3675133, 4175129, 4380135, 4505136, 5005140, 5130141]
  | 53 => [257652, 382653, 507654, 1152667, 2152659, 3062682, 4062674, 4382685, 4507686, 5632695, 5757696]
  | 54 => [260202, 385203, 510204, 1040212, 1540208, 2950227, 3450223, 5010240, 5135241, 5635245, 5760246]
  | 56 => [765306, 1015308, 1140309, 1755318, 2255314, 3140325, 3390327, 3765330, 4015332, 4925343, 5425339]
  | 58 => [530416, 770406, 1020408, 1145409, 2030404, 3087941, 3145425, 3395427, 5212924, 5645445, 5895447]
  | 59 => [417961, 772956, 1022958, 1147959, 1417953, 2975486, 3772980, 4022982, 4600473, 5647995, 5897997]
  | 61 => [1133067, 1403061, 1528062, 1778064, 2133059, 2528070, 2903073, 3778080, 4153083, 4938097, 5938089]
  | 62 => [520616, 1405611, 1530612, 1780614, 2020604, 2530620, 2905623, 3713146, 5030640, 5405643, 5838129]
  | 64 => [295706, 795702, 1410711, 1535712, 1785714, 3488236, 3785730, 4160733, 4613227, 5035740, 5410743]
  | 66 => [1010812, 1510808, 2040816, 2165817, 2290818, 2540820, 3040824, 3165825, 3665829, 5450847, 5950843]
  | 67 => [398361, 1398353, 2043366, 2168367, 2293368, 2543370, 3043374, 4225896, 4418385, 4918389, 5850883]
  | 68 => [285906, 785902, 2045916, 2170917, 2295918, 3170925, 3670929, 4113441, 4420935, 4920939, 5238432]
  | 70 => [1426011, 1551012, 2051016, 2176017, 2551020, 2926023, 3051024, 3631033, 4131029, 4891043, 5391039]
  | 73 => [568680, 1216190, 1433661, 1558662, 2558670, 2933673, 3058674, 3818654, 5091159, 5808696, 5933697]
  | 74 => [456225, 1103735, 2061216, 2186217, 2561220, 2936223, 3061224, 3206203, 4478708, 5811246, 5936247]
  | 75 => [813756, 1063758, 2063766, 2313768, 3008782, 3188775, 3438777, 3688779, 4008774, 4903797, 5903789]
  | 77 => [558880, 818856, 1068858, 1841395, 3193875, 3443877, 3693879, 3808854, 5193891, 5443893, 5716364]
  | 79 => [333970, 1616485, 2073966, 2323968, 2583952, 3198975, 3448977, 3698979, 4491462, 5198991, 5448993]
  | 80 => [826506, 1201509, 1451511, 1826514, 2886527, 3386523, 3826530, 4076532, 4201533, 5416547, 5916543]
  | 82 => [436625, 831606, 1206609, 2354145, 3186603, 3831630, 4081632, 4206633, 4581636, 4956639, 5729118]
  | 83 => [324170, 1459161, 1834164, 2241690, 2574152, 3834180, 4084182, 4209183, 4584186, 4959189, 5116667]
  | 85 => [339252, 464253, 2214267, 2339268, 3021791, 3656796, 4464285, 4589286, 4964289, 5146774, 5781779]
  | 86 => [341802, 466803, 1184340, 1819345, 4091832, 4216833, 4466835, 4591836, 4966839, 5059309, 5694314]
  | 89 => [859470, 1494475, 2224467, 2349468, 2609456, 3244461, 4099482, 4224483, 4474485, 4599486, 4974489]
  | 90 => [352002, 602004, 1602012, 1852014, 2899536, 4169546, 4524523, 5102040, 5227041, 5477043, 5794533]
  | 91 => [354552, 604554, 1062085, 2332095, 3479577, 3729579, 4437058, 5104590, 5229591, 5479593, 5707068]
  | 93 => [849670, 1609662, 1859664, 2119680, 2599656, 3484677, 3734679, 3869666, 5109690, 5234691, 5484693]
  | 95 => [489753, 614754, 1114758, 1239759, 3412286, 4047291, 4537277, 5172282, 5739795, 5864796, 5989797]
  | 96 => [492303, 617304, 1574835, 2209840, 2992323, 3117324, 4449812, 5084817, 5742345, 5867346, 5992347]
  | 97 => [1119858, 1244859, 1474875, 2109880, 2994873, 3119874, 3224861, 3859866, 5744895, 5869896, 5994897]
  | 102 => [255102, 380103, 505104, 1755318, 2255314, 3631033, 4131029, 4380135, 4505136, 5005140, 5130141]
  | 103 => [257652, 382653, 507654, 1133067, 2133059, 3008782, 4008774, 4382685, 4507686, 5632695, 5757696]
  | 104 => [260202, 385203, 510204, 1010812, 1510808, 2886527, 3386523, 5010240, 5135241, 5635245, 5760246]
  | 106 => [765306, 1015308, 1140309, 1765118, 2265114, 3140325, 3390327, 3765330, 4015332, 4891043, 5391039]
  | 108 => [520616, 770406, 1020408, 1145409, 2020604, 3021791, 3145425, 3395427, 5146774, 5645445, 5895447]
  | 109 => [398361, 772956, 1022958, 1147959, 1398353, 2899536, 3772980, 4022982, 4524523, 5647995, 5897997]
  | 111 => [1152667, 1403061, 1528062, 1778064, 2152659, 2528070, 2903073, 3778080, 4153083, 4903797, 5903789]
  | 112 => [530416, 1405611, 1530612, 1780614, 2030404, 2530620, 2905623, 3656796, 5030640, 5405643, 5781779]
  | 114 => [285906, 785902, 1410711, 1535712, 1785714, 3412286, 3785730, 4160733, 4537277, 5035740, 5410743]
  | 116 => [1040212, 1540208, 2040816, 2165817, 2290818, 2540820, 3040824, 3165825, 3665829, 5416547, 5916543]
  | 117 => [417961, 1417953, 2043366, 2168367, 2293368, 2543370, 3043374, 4169546, 4418385, 4918389, 5794533]
  | 118 => [295706, 795702, 2045916, 2170917, 2295918, 3170925, 3670929, 4047291, 4420935, 4920939, 5172282]
  | 120 => [1426011, 1551012, 2051016, 2176017, 2551020, 2926023, 3051024, 3675133, 4175129, 4925343, 5425339]
  | 123 => [558880, 1184340, 1433661, 1558662, 2558670, 2933673, 3058674, 3808854, 5059309, 5808696, 5933697]
  | 124 => [436625, 1062085, 2061216, 2186217, 2561220, 2936223, 3061224, 3186603, 4437058, 5811246, 5936247]
  | 125 => [813756, 1063758, 2063766, 2313768, 3062682, 3188775, 3438777, 3688779, 4062674, 4938097, 5938089]
  | 127 => [568680, 818856, 1068858, 1819345, 3193875, 3443877, 3693879, 3818654, 5193891, 5443893, 5694314]
  | 129 => [324170, 1574835, 2073966, 2323968, 2574152, 3198975, 3448977, 3698979, 4449812, 5198991, 5448993]
  | 130 => [826506, 1201509, 1451511, 1826514, 2950227, 3450223, 3826530, 4076532, 4201533, 5450847, 5950843]
  | 132 => [456225, 831606, 1206609, 2332095, 3206203, 3831630, 4081632, 4206633, 4581636, 4956639, 5707068]
  | 133 => [333970, 1459161, 1834164, 2209840, 2583952, 3834180, 4084182, 4209183, 4584186, 4959189, 5084817]
  | 135 => [339252, 464253, 2214267, 2339268, 3087941, 3713146, 4464285, 4589286, 4964289, 5212924, 5838129]
  | 136 => [341802, 466803, 1216190, 1841395, 4091832, 4216833, 4466835, 4591836, 4966839, 5091159, 5716364]
  | 139 => [849670, 1474875, 2224467, 2349468, 2599656, 3224861, 4099482, 4224483, 4474485, 4599486, 4974489]
  | 140 => [352002, 602004, 1602012, 1852014, 2975486, 4225896, 4600473, 5102040, 5227041, 5477043, 5850883]
  | 141 => [354552, 604554, 1103735, 2354145, 3479577, 3729579, 4478708, 5104590, 5229591, 5479593, 5729118]
  | 143 => [859470, 1609662, 1859664, 2109880, 2609456, 3484677, 3734679, 3859866, 5109690, 5234691, 5484693]
  | 145 => [489753, 614754, 1114758, 1239759, 3488236, 4113441, 4613227, 5238432, 5739795, 5864796, 5989797]
  | 146 => [492303, 617304, 1616485, 2241690, 2992323, 3117324, 4491462, 5116667, 5742345, 5867346, 5992347]
  | 147 => [1119858, 1244859, 1494475, 2119680, 2994873, 3119874, 3244461, 3869666, 5744895, 5869896, 5994897]
  | 152 => [255102, 257652, 260202, 285906, 295706, 324170, 333970, 339252, 341802, 352002, 354552]
  | 153 => [380103, 382653, 385203, 398361, 417961, 436625, 456225, 464253, 466803, 489753, 492303]
  | 154 => [505104, 507654, 510204, 520616, 530416, 558880, 568680, 602004, 604554, 614754, 617304]
  | 156 => [765306, 770406, 772956, 785902, 795702, 813756, 818856, 826506, 831606, 849670, 859470]
  | 158 => [1010812, 1015308, 1020408, 1022958, 1040212, 1062085, 1063758, 1068858, 1103735, 1114758, 1119858]
  | 159 => [1133067, 1140309, 1145409, 1147959, 1152667, 1184340, 1201509, 1206609, 1216190, 1239759, 1244859]
  | 161 => [1398353, 1403061, 1405611, 1410711, 1417953, 1426011, 1433661, 1451511, 1459161, 1474875, 1494475]
  | 162 => [1510808, 1528062, 1530612, 1535712, 1540208, 1551012, 1558662, 1574835, 1602012, 1609662, 1616485]
  | 164 => [1755318, 1765118, 1778064, 1780614, 1785714, 1819345, 1826514, 1834164, 1841395, 1852014, 1859664]
  | 166 => [2020604, 2030404, 2040816, 2043366, 2045916, 2051016, 2061216, 2063766, 2073966, 2109880, 2119680]
  | 167 => [2133059, 2152659, 2165817, 2168367, 2170917, 2176017, 2186217, 2209840, 2214267, 2224467, 2241690]
  | 168 => [2255314, 2265114, 2290818, 2293368, 2295918, 2313768, 2323968, 2332095, 2339268, 2349468, 2354145]
  | 170 => [2528070, 2530620, 2540820, 2543370, 2551020, 2558670, 2561220, 2574152, 2583952, 2599656, 2609456]
  | 173 => [2886527, 2899536, 2903073, 2905623, 2926023, 2933673, 2936223, 2950227, 2975486, 2992323, 2994873]
  | 174 => [3008782, 3021791, 3040824, 3043374, 3051024, 3058674, 3061224, 3062682, 3087941, 3117324, 3119874]
  | 175 => [3140325, 3145425, 3165825, 3170925, 3186603, 3188775, 3193875, 3198975, 3206203, 3224861, 3244461]
  | 177 => [3386523, 3390327, 3395427, 3412286, 3438777, 3443877, 3448977, 3450223, 3479577, 3484677, 3488236]
  | 179 => [3631033, 3656796, 3665829, 3670929, 3675133, 3688779, 3693879, 3698979, 3713146, 3729579, 3734679]
  | 180 => [3765330, 3772980, 3778080, 3785730, 3808854, 3818654, 3826530, 3831630, 3834180, 3859866, 3869666]
  | 182 => [4008774, 4015332, 4022982, 4047291, 4062674, 4076532, 4081632, 4084182, 4091832, 4099482, 4113441]
  | 183 => [4131029, 4153083, 4160733, 4169546, 4175129, 4201533, 4206633, 4209183, 4216833, 4224483, 4225896]
  | 185 => [4380135, 4382685, 4418385, 4420935, 4437058, 4449812, 4464285, 4466835, 4474485, 4478708, 4491462]
  | 186 => [4505136, 4507686, 4524523, 4537277, 4581636, 4584186, 4589286, 4591836, 4599486, 4600473, 4613227]
  | 189 => [4891043, 4903797, 4918389, 4920939, 4925343, 4938097, 4956639, 4959189, 4964289, 4966839, 4974489]
  | 190 => [5005140, 5010240, 5030640, 5035740, 5059309, 5084817, 5091159, 5102040, 5104590, 5109690, 5116667]
  | 191 => [5130141, 5135241, 5146774, 5172282, 5193891, 5198991, 5212924, 5227041, 5229591, 5234691, 5238432]
  | 193 => [5391039, 5405643, 5410743, 5416547, 5425339, 5443893, 5448993, 5450847, 5477043, 5479593, 5484693]
  | 195 => [5632695, 5635245, 5645445, 5647995, 5694314, 5707068, 5716364, 5729118, 5739795, 5742345, 5744895]
  | 196 => [5757696, 5760246, 5781779, 5794533, 5808696, 5811246, 5838129, 5850883, 5864796, 5867346, 5869896]
  | 197 => [5895447, 5897997, 5903789, 5916543, 5933697, 5936247, 5938089, 5950843, 5989797, 5992347, 5994897]
  | _ => []

lemma mem_WBySlotMC : ∀ (s : Fin 4), ∀ w ∈ WList330,
    w ∈ WBySlotMC s (pack1 (unpackM w s) (unpackC w s)) :=
  fun s => forall_WList330 (by revert s; decide)

lemma mem_WList330_of_WBy0 (x : Nat) (hx : (WBySlotMC 0 (x % 50)).contains x = true) :
    x ∈ WList330 := by
  have hsub : ((List.range 50).all fun k =>
      (WBySlotMC 0 k).all fun y => WChunks.any fun ch => ch.contains y) = true := by decide
  rw [List.all_eq_true] at hsub
  have hb := hsub (x % 50) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  rw [List.all_eq_true] at hb
  have hany := hb x (List.contains_iff_mem.mp hx)
  rw [List.any_eq_true] at hany
  rcases hany with ⟨ch, hch, hmem⟩
  exact List.mem_flatten.mpr ⟨ch, hch, List.contains_iff_mem.mp hmem⟩

lemma WCanon_S5_expand : ∀ p ∈ perms120, ∀ w ∈ WCanon9,
    pack4 (permPair10 p (unpackM w 0)) (applyP5 p (unpackC w 0))
          (permPair10 p (unpackM w 1)) (applyP5 p (unpackC w 1))
          (permPair10 p (unpackM w 2)) (applyP5 p (unpackC w 2))
          (permPair10 p (unpackM w 3)) (applyP5 p (unpackC w 3)) ∈ WList330 := by
  refine forall_perms120 (by
    have hchk : permsChunks.all (fun ch => ch.all fun p => WCanon9.all fun w =>
        let x := pack4 (permPair10 p (unpackM w 0)) (applyP5 p (unpackC w 0))
                       (permPair10 p (unpackM w 1)) (applyP5 p (unpackC w 1))
                       (permPair10 p (unpackM w 2)) (applyP5 p (unpackC w 2))
                       (permPair10 p (unpackM w 3)) (applyP5 p (unpackC w 3))
        (WBySlotMC 0 (x % 50)).contains x) = true := by decide +kernel
    rw [List.all_eq_true] at hchk ⊢
    intro ch hch
    have h1 := hchk ch hch
    rw [List.all_eq_true] at h1 ⊢
    intro p hp
    have h2 := h1 p hp
    rw [List.all_eq_true] at h2
    exact decide_eq_true fun w hw => mem_WList330_of_WBy0 _ (h2 w hw))

lemma unpack_pack4 (m0 : Fin 10) (c0 : Fin 5) (m1 : Fin 10) (c1 : Fin 5)
    (m2 : Fin 10) (c2 : Fin 5) (m3 : Fin 10) (c3 : Fin 5) :
    unpackM (pack4 m0 c0 m1 c1 m2 c2 m3 c3) 0 = m0 ∧ unpackC (pack4 m0 c0 m1 c1 m2 c2 m3 c3) 0 = c0 ∧
    unpackM (pack4 m0 c0 m1 c1 m2 c2 m3 c3) 1 = m1 ∧ unpackC (pack4 m0 c0 m1 c1 m2 c2 m3 c3) 1 = c1 ∧
    unpackM (pack4 m0 c0 m1 c1 m2 c2 m3 c3) 2 = m2 ∧ unpackC (pack4 m0 c0 m1 c1 m2 c2 m3 c3) 2 = c2 ∧
    unpackM (pack4 m0 c0 m1 c1 m2 c2 m3 c3) 3 = m3 ∧ unpackC (pack4 m0 c0 m1 c1 m2 c2 m3 c3) 3 = c3 := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
  all_goals { simp only [unpackM, unpackC, pack4, pack1, pow50]; omega }

lemma wColor_mem_WList330 {fV : Fin 8 → Fin 10} {fE : Fin 10 → Fin 5} {fD : Fin 4 → Fin 5}
    (hw : WColor fV fE fD) :
    pack4 (fV 1) (fD 0) (fV 2) (fD 1) (fV 6) (fD 2) (fV 7) (fD 3) ∈ WList330 := by
  obtain ⟨h01, h02, h12, _, _, _⟩ := hw.v0
  obtain ⟨p, hp, hp0, hp1, hp2⟩ := exists_permTup_map3 (fE 0) (fE 1) (fE 2) h01 h02 h12
  let fV' := fun u => permPair10 p (fV u)
  let fE' := fun e => applyP5 p (fE e)
  let fD' := fun d => applyP5 p (fD d)
  have hw' : WColor fV' fE' fD' := {
    v0 := normalVertex_perm p hp hw.v0, v1 := normalVertex_perm p hp hw.v1,
    v2 := normalVertex_perm p hp hw.v2, v3 := normalVertex_perm p hp hw.v3,
    v4 := normalVertex_perm p hp hw.v4, v5 := normalVertex_perm p hp hw.v5,
    v6 := normalVertex_perm p hp hw.v6, v7 := normalVertex_perm p hp hw.v7,
    c01 := by simp [fV', compat_permPair10 p hp, hw.c01],
    c02 := by simp [fV', compat_permPair10 p hp, hw.c02],
    c05 := by simp [fV', compat_permPair10 p hp, hw.c05],
    c56 := by simp [fV', compat_permPair10 p hp, hw.c56],
    c57 := by simp [fV', compat_permPair10 p hp, hw.c57],
    c14 := by simp [fV', compat_permPair10 p hp, hw.c14],
    c64 := by simp [fV', compat_permPair10 p hp, hw.c64],
    c43 := by simp [fV', compat_permPair10 p hp, hw.c43],
    c23 := by simp [fV', compat_permPair10 p hp, hw.c23],
    c37 := by simp [fV', compat_permPair10 p hp, hw.c37] }
  have hm0 : fV' 0 = 9 := by
    obtain ⟨_, _, _, q0, q1, q2⟩ := hw'.v0
    change inPair (fV' 0) (fE' 0) = false at q0
    change inPair (fV' 0) (fE' 1) = false at q1
    change inPair (fV' 0) (fE' 2) = false at q2
    have : fE' 0 = 0 := hp0; have : fE' 1 = 1 := hp1; have : fE' 2 = 2 := hp2
    rw [‹fE' 0 = 0›] at q0; rw [‹fE' 1 = 1›] at q1; rw [‹fE' 2 = 2›] at q2
    have huniq : ∀ m : Fin 10, inPair m 0 = false → inPair m 1 = false → inPair m 2 = false → m = 9 := by decide
    exact huniq (fV' 0) q0 q1 q2
  have hcanon := w_canon_mem hw' hm0 hp0 hp1 hp2
  have hexp := WCanon_S5_expand (invPermTup p) (invPermTup_mem p hp) _ hcanon
  obtain ⟨u0m, u0c, u1m, u1c, u2m, u2c, u3m, u3c⟩ :=
    unpack_pack4 (fV' 1) (fD' 0) (fV' 2) (fD' 1) (fV' 6) (fD' 2) (fV' 7) (fD' 3)
  rw [u0m, u0c, u1m, u1c, u2m, u2c, u3m, u3c] at hexp
  simp only [fV', fD', invPermTup_pair p hp, invPermTup_apply p hp] at hexp
  exact hexp

/-! ### Part 4: Embedding W₀..W₅, F₁/F₂/F₃ reductions, and full contradiction -/

def wPhiList : List (List (Fin 52)) := [
  [4, 5, 6, 37, 38, 39, 40, 41],
  [0, 2, 3, 50, 51, 1, 48, 49],
  [16, 14, 15, 23, 17, 26, 18, 27],
  [32, 11, 36, 43, 33, 44, 34, 47],
  [7, 9, 12, 29, 8, 30, 10, 42],
  [20, 13, 19, 24, 22, 25, 21, 28],
]
def wIntList : List (List (Fin 78)) := [
  [9, 10, 11, 67, 68, 13, 66, 64, 15, 65],
  [1, 2, 0, 3, 4, 6, 75, 77, 8, 76],
  [32, 35, 37, 40, 53, 33, 38, 39, 36, 50],
  [26, 57, 58, 61, 73, 27, 59, 60, 63, 72],
  [16, 17, 18, 23, 55, 19, 20, 21, 29, 54],
  [30, 42, 45, 47, 52, 31, 46, 49, 43, 51],
]
def wDangList : List (List (Fin 78)) := [
  [12, 14, 69, 70],
  [5, 7, 71, 69],
  [34, 28, 41, 14],
  [25, 44, 41, 5],
  [22, 28, 24, 71],
  [22, 44, 48, 12],
]

lemma wPhi_len : wPhiList.length = 6 ∧ ∀ l ∈ wPhiList, l.length = 8 := by decide
lemma wInt_len : wIntList.length = 6 ∧ ∀ l ∈ wIntList, l.length = 10 := by decide
lemma wDang_len : wDangList.length = 6 ∧ ∀ l ∈ wDangList, l.length = 4 := by decide

def wPhi (k : Fin 6) (u : Fin 8) : Fin 52 :=
  (wPhiList[k.1]'(by rw [wPhi_len.1]; exact k.2))[u.1]'(by rw [wPhi_len.2 _ (List.getElem_mem _)]; exact u.2)
def wInt (k : Fin 6) (i : Fin 10) : Fin 78 :=
  (wIntList[k.1]'(by rw [wInt_len.1]; exact k.2))[i.1]'(by rw [wInt_len.2 _ (List.getElem_mem _)]; exact i.2)
def wDang (k : Fin 6) (j : Fin 4) : Fin 78 :=
  (wDangList[k.1]'(by rw [wDang_len.1]; exact k.2))[j.1]'(by rw [wDang_len.2 _ (List.getElem_mem _)]; exact j.2)

def tmplSlotEdges (k : Fin 6) (u : Fin 8) : Fin 78 × Fin 78 × Fin 78 :=
  match u with
  | 0 => (wInt k 0, wInt k 1, wInt k 2)
  | 1 => (wInt k 0, wInt k 5, wDang k 0)
  | 2 => (wInt k 1, wInt k 8, wDang k 1)
  | 3 => (wInt k 8, wInt k 7, wInt k 9)
  | 4 => (wInt k 5, wInt k 6, wInt k 7)
  | 5 => (wInt k 2, wInt k 3, wInt k 4)
  | 6 => (wInt k 3, wInt k 6, wDang k 2)
  | 7 => (wInt k 4, wInt k 9, wDang k 3)

lemma normalVertex_of_inc3 {color : Fin 78 → Fin 5} {miss : Fin 52 → Fin 10}
    (hn : ∀ v : Fin 52, NormalVertex (miss v) (color (inc3 v 0)) (color (inc3 v 1)) (color (inc3 v 2)))
    (v : Fin 52) {e0 e1 e2 : Fin 78}
    (hd01 : e0 ≠ e1) (hd02 : e0 ≠ e2) (hd12 : e1 ≠ e2)
    (hm0 : e0 = inc3 v 0 ∨ e0 = inc3 v 1 ∨ e0 = inc3 v 2)
    (hm1 : e1 = inc3 v 0 ∨ e1 = inc3 v 1 ∨ e1 = inc3 v 2)
    (hm2 : e2 = inc3 v 0 ∨ e2 = inc3 v 1 ∨ e2 = inc3 v 2) :
    NormalVertex (miss v) (color e0) (color e1) (color e2) := by
  obtain ⟨c01, c02, c12, p0, p1, p2⟩ := hn v
  have hcol_inj : ∀ x y : Fin 78,
      (x = inc3 v 0 ∨ x = inc3 v 1 ∨ x = inc3 v 2) →
      (y = inc3 v 0 ∨ y = inc3 v 1 ∨ y = inc3 v 2) →
      x ≠ y → color x ≠ color y := by
    intro x y hx hy hne hceq
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact hne rfl | exact c01 hceq | exact c02 hceq | exact c12 hceq |
              exact c01 hceq.symm | exact c02 hceq.symm | exact c12 hceq.symm
  have hp : ∀ x : Fin 78, (x = inc3 v 0 ∨ x = inc3 v 1 ∨ x = inc3 v 2) → inPair (miss v) (color x) = false := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
  exact ⟨hcol_inj _ _ hm0 hm1 hd01, hcol_inj _ _ hm0 hm2 hd02, hcol_inj _ _ hm1 hm2 hd12,
    hp _ hm0, hp _ hm1, hp _ hm2⟩

def wPairFst : Fin 10 → Fin 8 | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 5 | 4 => 5 | 5 => 1 | 6 => 6 | 7 => 4 | 8 => 2 | 9 => 3
def wPairSnd : Fin 10 → Fin 8 | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 4 | 6 => 4 | 7 => 3 | 8 => 3 | 9 => 7

lemma wCompat_check : ∀ (k : Fin 6) (i : Fin 10),
    edgeMatches (wInt k i) (wPhi k (wPairFst i)) (wPhi k (wPairSnd i)) = true := by decide

lemma wSlots_check : ∀ (k : Fin 6) (u : Fin 8),
    let s := tmplSlotEdges k u; let v := wPhi k u
    s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2 ∧
    (s.1 = inc3 v 0 ∨ s.1 = inc3 v 1 ∨ s.1 = inc3 v 2) ∧
    (s.2.1 = inc3 v 0 ∨ s.2.1 = inc3 v 1 ∨ s.2.1 = inc3 v 2) ∧
    (s.2.2 = inc3 v 0 ∨ s.2.2 = inc3 v 1 ∨ s.2.2 = inc3 v 2) := by decide

lemma wCompat_of_edge {miss : Fin 52 → Fin 10}
    (hc : ∀ e : Fin 78, compat (miss (eFst e)) (miss (eSnd e)) = true)
    {k : Fin 6} {a b : Fin 8} {i : Fin 10}
    (hm : edgeMatches (wInt k i) (wPhi k a) (wPhi k b) = true) :
    compat (miss (wPhi k a)) (miss (wPhi k b)) = true := by
  have h0 := hc (wInt k i)
  simp only [edgeMatches, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hm
  rcases hm.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [← h1, ← h2]
  · rw [← h1, ← h2, compat_symm]; exact h0

lemma compat_between {miss : Fin 52 → Fin 10}
    (hc : ∀ e : Fin 78, compat (miss (eFst e)) (miss (eSnd e)) = true)
    (e : Fin 78) (u v : Fin 52) (hm : edgeMatches e u v = true) :
    compat (miss u) (miss v) = true := by
  have h0 := hc e
  simp only [edgeMatches, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hm
  rcases hm.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [← h1, ← h2]
  · rw [← h1, ← h2, compat_symm]; exact h0

lemma w_boundary_mem {color : Fin 78 → Fin 5} {miss : Fin 52 → Fin 10}
    (h : NormalAssign color miss) (k : Fin 6) :
    pack4 (miss (wPhi k 1)) (color (wDang k 0))
          (miss (wPhi k 2)) (color (wDang k 1))
          (miss (wPhi k 6)) (color (wDang k 2))
          (miss (wPhi k 7)) (color (wDang k 3)) ∈ WList330 := by
  have hv : ∀ u : Fin 8, NormalVertex (miss (wPhi k u)) (color (tmplSlotEdges k u).1)
      (color (tmplSlotEdges k u).2.1) (color (tmplSlotEdges k u).2.2) := by
    intro u
    have hsc := wSlots_check k u
    exact normalVertex_of_inc3 h.1 (wPhi k u) hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1 hsc.2.2.2.2.1 hsc.2.2.2.2.2
  have he : ∀ i : Fin 10, compat (miss (wPhi k (wPairFst i))) (miss (wPhi k (wPairSnd i))) = true :=
    fun i => wCompat_of_edge h.2 (wCompat_check k i)
  exact @wColor_mem_WList330 (fun u => miss (wPhi k u)) (fun i => color (wInt k i)) (fun j => color (wDang k j)) {
    v0 := by simpa [tmplSlotEdges] using hv 0, v1 := by simpa [tmplSlotEdges] using hv 1,
    v2 := by simpa [tmplSlotEdges] using hv 2, v3 := by simpa [tmplSlotEdges] using hv 3,
    v4 := by simpa [tmplSlotEdges] using hv 4, v5 := by simpa [tmplSlotEdges] using hv 5,
    v6 := by simpa [tmplSlotEdges] using hv 6, v7 := by simpa [tmplSlotEdges] using hv 7,
    c01 := by simpa [wPairFst, wPairSnd] using he 0, c02 := by simpa [wPairFst, wPairSnd] using he 1,
    c05 := by simpa [wPairFst, wPairSnd] using he 2, c56 := by simpa [wPairFst, wPairSnd] using he 3,
    c57 := by simpa [wPairFst, wPairSnd] using he 4, c14 := by simpa [wPairFst, wPairSnd] using he 5,
    c64 := by simpa [wPairFst, wPairSnd] using he 6, c43 := by simpa [wPairFst, wPairSnd] using he 7,
    c23 := by simpa [wPairFst, wPairSnd] using he 8, c37 := by simpa [wPairFst, wPairSnd] using he 9 }

def compatList (m : Fin 10) : List (Fin 10) :=
  match m with
  | 0 => [0, 7, 8, 9]
  | 1 => [1, 5, 6, 9]
  | 2 => [2, 4, 6, 8]
  | 3 => [3, 4, 5, 7]
  | 4 => [2, 3, 4, 9]
  | 5 => [1, 3, 5, 8]
  | 6 => [1, 2, 6, 7]
  | 7 => [0, 3, 6, 7]
  | 8 => [0, 2, 5, 8]
  | 9 => [0, 1, 4, 9]

lemma mem_compatList : ∀ m1 m2 : Fin 10, compat m1 m2 = true → m2 ∈ compatList m1 := by
  decide

def uniqueMiss (c0 c1 c2 : Fin 5) : Fin 10 :=
  match c0.1 * 25 + c1.1 * 5 + c2.1 with
  | 7 => 9
  | 8 => 8
  | 9 => 7
  | 11 => 9
  | 13 => 6
  | 14 => 5
  | 16 => 8
  | 17 => 6
  | 19 => 4
  | 21 => 7
  | 22 => 5
  | 23 => 4
  | 27 => 9
  | 28 => 8
  | 29 => 7
  | 35 => 9
  | 38 => 3
  | 39 => 2
  | 40 => 8
  | 42 => 3
  | 44 => 1
  | 45 => 7
  | 47 => 2
  | 48 => 1
  | 51 => 9
  | 53 => 6
  | 54 => 5
  | 55 => 9
  | 58 => 3
  | 59 => 2
  | 65 => 6
  | 66 => 3
  | 69 => 0
  | 70 => 5
  | 71 => 2
  | 73 => 0
  | 76 => 8
  | 77 => 6
  | 79 => 4
  | 80 => 8
  | 82 => 3
  | 84 => 1
  | 85 => 6
  | 86 => 3
  | 89 => 0
  | 95 => 4
  | 96 => 1
  | 97 => 0
  | 101 => 7
  | 102 => 5
  | 103 => 4
  | 105 => 7
  | 107 => 2
  | 108 => 1
  | 110 => 5
  | 111 => 2
  | 113 => 0
  | 115 => 4
  | 116 => 1
  | 117 => 0
  | _ => 0

lemma uniqueMiss_eq : ∀ (m : Fin 10) (c0 c1 c2 : Fin 5),
    c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
    inPair m c0 = false → inPair m c1 = false → inPair m c2 = false →
    uniqueMiss c0 c1 c2 = m := by decide

lemma uniqueMiss_of_normalVertex {m : Fin 10} {c0 c1 c2 : Fin 5} (h : NormalVertex m c0 c1 c2) :
    uniqueMiss c0 c1 c2 = m := by
  obtain ⟨h01, h02, h12, m0, m1, m2⟩ := h
  exact uniqueMiss_eq m c0 c1 c2 h01 h02 h12 m0 m1 m2

def F1List116 : List Nat := [257396, 257696, 259470, 260246, 262170, 285706, 286197, 295906, 296247, 338129, 339006, 350883, 351256, 767347, 770447, 771470, 772997, 774170, 785702, 786196, 795902, 796246, 813089, 814502, 825843, 826752, 1755118, 1757324, 1765318, 1767374, 1778073, 1779145, 1780623, 1782095, 1786223, 1825227, 1826768, 1850486, 1851268, 2255114, 2257323, 2265314, 2267373, 2290824, 2291395, 2293374, 2294345, 2296174, 2312682, 2314514, 2337941, 2339014, 2572906, 2582956, 2597652, 2607702, 2903064, 2905614, 2926024, 2933674, 2935714, 2936224, 2990118, 2992324, 2992818, 2994874, 3040818, 3043368, 3051023, 3058418, 3058673, 3061223, 3115114, 3117323, 3117814, 3119873, 3385441, 3386514, 3655843, 3656752, 4007986, 4008768, 4168089, 4169502, 4522682, 4524514, 4903383, 4903756, 5145227, 5146768, 5415629, 5416506, 5693318, 5705564, 5715868, 5728114, 5757652, 5760202, 5808206, 5808697, 5810906, 5811247, 5864797, 5867347, 5867602, 5869897, 5895406, 5897956, 5933202, 5933696, 5935902, 5936246, 5989796, 5990306, 5992346, 5994896]
def F2List116 : List Nat := [257395, 322633, 324759, 332629, 334758, 380195, 381956, 418083, 418735, 487652, 505245, 507156, 530829, 531190, 612702, 770309, 772808, 1020409, 1022908, 1024183, 1112947, 1113970, 1117945, 1118952, 1145459, 1146479, 1147958, 1237997, 1239170, 1242995, 1244152, 1426289, 1427052, 1457667, 1459579, 1616533, 1766170, 2051543, 2051802, 2072712, 2074333, 2241279, 2266220, 2552297, 2573533, 2574859, 2583529, 2584858, 2925706, 2926197, 2975212, 2976833, 2993670, 3050906, 3051247, 3087667, 3089579, 3118720, 3146279, 3198396, 3198758, 3223070, 3224118, 3396379, 3411543, 3411802, 3448858, 3449546, 3630447, 3631470, 3675445, 3676452, 3697958, 3774033, 3833146, 3834009, 3858320, 3858864, 4024133, 4046289, 4047052, 4084109, 4084296, 4130497, 4131670, 4175495, 4176652, 4207909, 4491633, 4505820, 4506364, 4583329, 4583690, 4890152, 5116379, 5130570, 5131618, 5198083, 5198735, 5390202, 5645133, 5647259, 5647629, 5649758, 5739797, 5743520, 5744795, 5864847, 5869845, 5896033, 5897359, 5898529, 5899858, 5987602, 5989897, 5994895]
def F3List116 : List Nat := [257604, 260103, 382654, 385153, 387193, 487696, 489470, 490195, 491956, 507704, 509489, 510203, 612746, 614670, 615245, 617156, 767345, 847843, 849754, 857839, 859753, 1015445, 1016452, 1040643, 1041225, 1112906, 1140495, 1141652, 1153389, 1153680, 1237956, 1494543, 1551606, 1551779, 1607916, 1609139, 1756170, 2119289, 2176356, 2177033, 2222961, 2223893, 2256220, 2552296, 2598543, 2599804, 2608539, 2609803, 2925702, 2926196, 2950461, 2951393, 2991170, 3050902, 3051246, 3062916, 3064139, 3116220, 3244593, 3390870, 3391814, 3483389, 3483680, 3630406, 3869339, 4015620, 4017068, 4098143, 4098725, 4130456, 4384289, 4448120, 4449568, 4473347, 4474253, 4509339, 4536356, 4537033, 4599047, 4599303, 4890196, 4891970, 4925195, 4926956, 4972703, 5012043, 5083370, 5084314, 5108097, 5109504, 5137093, 5171606, 5171779, 5233797, 5234554, 5390246, 5392170, 5425245, 5427156, 5482654, 5632843, 5634754, 5635339, 5637253, 5739796, 5741020, 5742295, 5758543, 5759804, 5761039, 5762303, 5862806, 5864846, 5867345, 5989896, 5992395]
def F12List94 : List Nat := [255320, 256006, 362847, 364856, 473224, 473423, 473668, 473714, 608224, 608423, 608668, 608714, 765320, 766006, 1020320, 1021006, 1072646, 1073218, 1073414, 1073674, 1073723, 1074802, 1074847, 1074896, 1082820, 1083506, 1147820, 1148506, 1197820, 1198506, 1207646, 1208218, 1208414, 1208674, 1208723, 1209802, 1209847, 1209896, 1477820, 1478506, 2090320, 2091006, 2550320, 2551006, 2617847, 2619856, 3187820, 3188506, 3442820, 3443506, 3645146, 3645718, 3645914, 3646174, 3646223, 3647302, 3647347, 3647396, 3647820, 3648506, 3825320, 3826006, 4080320, 4081006, 4145320, 4146006, 4147646, 4148218, 4148414, 4148674, 4148723, 4149802, 4149847, 4149896, 4540320, 4541006, 4883224, 4883423, 4883668, 4883714, 5152820, 5153506, 5385724, 5385923, 5386168, 5386214, 5630347, 5632356, 5737820, 5738506, 5925347, 5927356, 5992820, 5993506]

def F1By0 (idx : Nat) : List Nat :=
  match idx with
  | 2 => [785702, 795902, 814502, 826752, 2597652, 2607702, 3656752, 4169502, 5757652, 5760202, 5867602, 5933202, 5935902]
  | 6 => [285706, 295906, 339006, 351256, 2572906, 2582956, 4903756, 5416506, 5808206, 5810906, 5895406, 5897956, 5990306]
  | 14 => [2255114, 2265314, 2314514, 2339014, 2903064, 2905614, 2935714, 3115114, 3117814, 3386514, 4524514, 5705564, 5728114]
  | 18 => [1755118, 1765318, 1826768, 1851268, 2990118, 2992818, 3040818, 3043368, 3058418, 4008768, 5146768, 5693318, 5715868]
  | 20 => [259470, 262170, 771470, 774170]
  | 23 => [1778073, 1780623, 1786223, 2257323, 2267373, 3051023, 3058673, 3061223, 3117323, 3119873]
  | 24 => [1757324, 1767374, 2290824, 2293374, 2296174, 2926024, 2933674, 2936224, 2992324, 2994874]
  | 27 => [1825227, 5145227]
  | 29 => [338129, 5415629]
  | 32 => [2312682, 4522682]
  | 33 => [350883, 4903383]
  | 36 => [1850486, 4007986]
  | 39 => [813089, 4168089]
  | 41 => [2337941, 3385441]
  | 43 => [825843, 3655843]
  | 45 => [1779145, 1782095, 2291395, 2294345]
  | 46 => [257396, 257696, 260246, 786196, 796246, 5933696, 5936246, 5989796, 5992346, 5994896]
  | 47 => [286197, 296247, 767347, 770447, 772997, 5808697, 5811247, 5864797, 5867347, 5869897]
  | _ => []
def F2By0 (idx : Nat) : List Nat :=
  match idx with
  | 2 => [487652, 612702, 1118952, 1244152, 1427052, 2051802, 3411802, 3676452, 4047052, 4176652, 4890152, 5390202, 5987602]
  | 6 => [381956, 507156, 2925706, 3050906]
  | 8 => [334758, 772808, 1022908, 1147958, 2584858, 3198758, 3448858, 3697958, 5649758, 5899858]
  | 9 => [324759, 770309, 1020409, 1145459, 2574859, 3834009, 4084109, 4207909, 5647259, 5897359]
  | 12 => [2072712, 2975212]
  | 14 => [3858864, 4506364]
  | 17 => [1457667, 3087667]
  | 18 => [3224118, 5131618]
  | 20 => [1113970, 1239170, 1766170, 2266220, 2993670, 3118720, 3223070, 3631470, 3858320, 4131670, 4505820, 5130570, 5743520]
  | 29 => [332629, 530829, 1146479, 1459579, 2241279, 2583529, 3089579, 3146279, 3396379, 4583329, 5116379, 5647629, 5898529]
  | 33 => [322633, 418083, 1024183, 1616533, 2074333, 2573533, 2976833, 3774033, 4024133, 4491633, 5198083, 5645133, 5896033]
  | 35 => [418735, 5198735]
  | 39 => [1426289, 4046289]
  | 40 => [531190, 4583690]
  | 43 => [2051543, 3411543]
  | 45 => [257395, 380195, 505245, 1117945, 1242995, 3675445, 4175495, 5744795, 5869845, 5994895]
  | 46 => [3198396, 3449546, 3833146, 4084296]
  | 47 => [1112947, 1237997, 2552297, 2926197, 3051247, 3630447, 4130497, 5739797, 5864847, 5989897]
  | _ => []
def F3By0 (idx : Nat) : List Nat :=
  match idx with
  | 2 => [1016452, 1141652, 2925702, 3050902]
  | 3 => [260103, 385153, 510203, 859753, 2609803, 4474253, 4599303, 4972703, 5637253, 5762303]
  | 4 => [257604, 382654, 507704, 849754, 2599804, 5109504, 5234554, 5482654, 5634754, 5759804]
  | 6 => [491956, 617156, 1112906, 1237956, 1551606, 2176356, 3630406, 4130456, 4536356, 4926956, 5171606, 5427156, 5862806]
  | 11 => [2222961, 2950461]
  | 14 => [3391814, 5084314]
  | 16 => [1607916, 3062916]
  | 18 => [4017068, 4449568]
  | 20 => [489470, 614670, 1756170, 2256220, 2991170, 3116220, 3390870, 4015620, 4448120, 4891970, 5083370, 5392170, 5741020]
  | 25 => [1041225, 4098725]
  | 29 => [1551779, 5171779]
  | 30 => [1153680, 3483680]
  | 33 => [2177033, 4537033]
  | 39 => [509489, 857839, 1153389, 1609139, 2119289, 2608539, 3064139, 3483389, 3869339, 4384289, 4509339, 5635339, 5761039]
  | 43 => [387193, 847843, 1040643, 1494543, 2223893, 2598543, 2951393, 3244593, 4098143, 5012043, 5137093, 5632843, 5758543]
  | 45 => [490195, 615245, 767345, 1015445, 1140495, 4925195, 5425245, 5742295, 5867345, 5992395]
  | 46 => [487696, 612746, 2552296, 2926196, 3051246, 4890196, 5390246, 5739796, 5864846, 5989896]
  | 47 => [4473347, 4599047, 5108097, 5233797]
  | _ => []

lemma mem_F1_of_by0 (x : Nat) (hx : (F1By0 (x % 50)).contains x = true) : x ∈ F1List116 := by
  have hsub : ((List.range 50).all fun k => (F1By0 k).all fun y => F1List116.contains y) = true := by decide
  rw [List.all_eq_true] at hsub
  have hb := hsub (x % 50) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  rw [List.all_eq_true] at hb
  exact List.contains_iff_mem.mp (hb x (List.contains_iff_mem.mp hx))

lemma mem_F2_of_by0 (x : Nat) (hx : (F2By0 (x % 50)).contains x = true) : x ∈ F2List116 := by
  have hsub : ((List.range 50).all fun k => (F2By0 k).all fun y => F2List116.contains y) = true := by decide
  rw [List.all_eq_true] at hsub
  have hb := hsub (x % 50) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  rw [List.all_eq_true] at hb
  exact List.contains_iff_mem.mp (hb x (List.contains_iff_mem.mp hx))

lemma mem_F3_of_by0 (x : Nat) (hx : (F3By0 (x % 50)).contains x = true) : x ∈ F3List116 := by
  have hsub : ((List.range 50).all fun k => (F3By0 k).all fun y => F3List116.contains y) = true := by decide
  rw [List.all_eq_true] at hsub
  have hb := hsub (x % 50) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  rw [List.all_eq_true] at hb
  exact List.contains_iff_mem.mp (hb x (List.contains_iff_mem.mp hx))

def checkF1Step (sa : Nat) : Bool :=
  let mja := unpackM sa 2; let cja := unpackC sa 2
  let mjua := unpackM sa 3; let cjua := unpackC sa 3
  (compatList mja).all fun mjb =>
    (WBySlotMC 3 (mjb.1 * 5 + cja.1)).all fun sb =>
      let mjub := unpackM sb 1; let cjub := unpackC sb 1
      if cjua == 0 || cjub == 0 || cjua == cjub then true else
      let mj := uniqueMiss 0 cjua cjub
      if !(compat mj 9 && compat mjua mj && compat mjub mj) then true else
      let pk := pack4 (unpackM sa 0) (unpackC sa 0) (unpackM sa 1) (unpackC sa 1)
                      (unpackM sb 0) (unpackC sb 0) (unpackM sb 2) (unpackC sb 2)
      (F1By0 (pk % 50)).contains pk

lemma check_F1 : ∀ sa ∈ WList330, checkF1Step sa = true := forall_WList330 (by decide)

def checkF2Step (sa : Nat) : Bool :=
  let mja := unpackM sa 2; let cja := unpackC sa 2
  let mjua := unpackM sa 0; let cjua := unpackC sa 0
  (compatList mja).all fun mjb =>
    (WBySlotMC 2 (mjb.1 * 5 + cja.1)).all fun sb =>
      let mjub := unpackM sb 0; let cjub := unpackC sb 0
      if cjua == 1 || cjub == 1 || cjua == cjub then true else
      let mj := uniqueMiss 1 cjua cjub
      if !(compat mj 9 && compat mjua mj && compat mjub mj) then true else
      let pk := pack4 (unpackM sa 3) (unpackC sa 3) (unpackM sa 1) (unpackC sa 1)
                      (unpackM sb 3) (unpackC sb 3) (unpackM sb 1) (unpackC sb 1)
      (F2By0 (pk % 50)).contains pk

lemma check_F2 : ∀ sa ∈ WList330, checkF2Step sa = true := forall_WList330 (by decide)

def checkF3Step (sa : Nat) : Bool :=
  let mja := unpackM sa 0; let cja := unpackC sa 0
  let mjua := unpackM sa 2; let cjua := unpackC sa 2
  (compatList mja).all fun mjb =>
    (WBySlotMC 0 (mjb.1 * 5 + cja.1)).all fun sb =>
      let mjub := unpackM sb 2; let cjub := unpackC sb 2
      if cjua == 2 || cjub == 2 || cjua == cjub then true else
      let mj := uniqueMiss 2 cjua cjub
      if !(compat mj 9 && compat mjua mj && compat mjub mj) then true else
      let pk := pack4 (unpackM sa 1) (unpackC sa 1) (unpackM sa 3) (unpackC sa 3)
                      (unpackM sb 1) (unpackC sb 1) (unpackM sb 3) (unpackC sb 3)
      (F3By0 (pk % 50)).contains pk

lemma check_F3 : ∀ sa ∈ WList330, checkF3Step sa = true := forall_WList330 (by decide)

def F2ByC02 (idx : Nat) : List Nat :=
  match idx with
  | 0 => [1113970, 1239170, 3675445, 4175495]
  | 1 => [1766170, 2266220]
  | 2 => [257395, 380195, 418735, 505245, 531190, 1117945, 1242995, 2993670, 3118720, 3631470, 4131670, 4505820, 5130570, 5743520, 5744795, 5869845, 5994895]
  | 3 => [3858320, 4583690]
  | 4 => [3223070, 5198735]
  | 5 => [2925706, 3050906]
  | 7 => [381956, 507156]
  | 8 => [3833146, 4084296]
  | 9 => [3198396, 3449546]
  | 10 => [487652, 612702, 1112947, 1237997, 1427052, 2051802, 2552297, 2926197, 2975212, 3051247, 3087667, 3676452, 4176652, 5739797, 5864847, 5987602, 5989897]
  | 11 => [4890152, 5390202]
  | 12 => [1118952, 1244152, 3630447, 4130497]
  | 13 => [1457667, 4047052]
  | 14 => [2072712, 3411802]
  | 15 => [2051543, 2976833]
  | 16 => [1616533, 4491633]
  | 17 => [418083, 5131618]
  | 18 => [334758, 2584858, 5645133, 5896033]
  | 19 => [322633, 772808, 1022908, 1024183, 1147958, 2074333, 2573533, 3198758, 3224118, 3411543, 3448858, 3697958, 3774033, 4024133, 5198083, 5649758, 5899858]
  | 20 => [1426289, 3089579]
  | 21 => [2241279, 5116379]
  | 22 => [530829, 4506364]
  | 23 => [332629, 770309, 1020409, 1145459, 1146479, 1459579, 2583529, 3146279, 3396379, 3834009, 3858864, 4046289, 4084109, 4207909, 4583329, 5647259, 5897359]
  | 24 => [324759, 2574859, 5647629, 5898529]
  | _ => []

lemma mem_F2ByC02 : ∀ f ∈ F2List116, f ∈ F2ByC02 ((unpackC f 0).1 * 5 + (unpackC f 2).1) := by decide

def F3ByC31 (idx : Nat) : List Nat :=
  match idx with
  | 0 => [2552296, 2598543, 2608539, 4384289, 4474253, 5012043, 5109504, 5634754, 5637253, 5739796, 5741020, 5742295]
  | 1 => [2599804, 2609803, 3244593, 3869339, 4449568, 4473347, 5084314, 5108097, 5632843, 5635339]
  | 2 => [4448120, 5083370]
  | 5 => [849754, 859753, 1494543, 2119289, 4537033, 4599047, 5171779, 5233797, 5758543, 5761039]
  | 6 => [767345, 847843, 857839, 4509339, 4599303, 5137093, 5234554, 5759804, 5762303, 5862806, 5864846, 5867345]
  | 7 => [4536356, 5171606]
  | 10 => [1551779, 2177033]
  | 11 => [3391814, 4017068]
  | 12 => [257604, 260103, 1551606, 1609139, 2176356, 2223893, 3390870, 3483389, 4015620, 4098143, 5989896, 5992395]
  | 13 => [1607916, 3483680]
  | 14 => [2222961, 4098725]
  | 17 => [1040643, 2951393]
  | 18 => [382654, 385153, 387193, 487696, 490195, 1015445, 1112906, 2926196, 2991170, 5392170, 5427156, 5482654]
  | 19 => [489470, 491956, 1016452, 1041225, 2256220, 2925702, 2950461, 4130456, 5390246, 5425245]
  | 22 => [1153389, 3064139]
  | 23 => [614670, 617156, 1141652, 1153680, 1756170, 3050902, 3062916, 3630406, 4890196, 4925195]
  | 24 => [507704, 509489, 510203, 612746, 615245, 1140495, 1237956, 3051246, 3116220, 4891970, 4926956, 4972703]
  | _ => []

lemma mem_F3ByC31 : ∀ f ∈ F3List116, f ∈ F3ByC31 ((unpackC f 3).1 * 5 + (unpackC f 1).1) := by decide

lemma check_F12 : (F1List116.all fun f1 =>
    (F2ByC02 ((unpackC f1 1).1 * 5 + (unpackC f1 2).1)).all fun f2 =>
      if !(compat (unpackM f1 1) (unpackM f2 0) && compat (unpackM f1 2) (unpackM f2 2)) then true else
      F12List94.contains (pack4 (unpackM f1 0) (unpackC f1 0) (unpackM f1 3) (unpackC f1 3)
        (unpackM f2 1) (unpackC f2 1) (unpackM f2 3) (unpackC f2 3))) = true := by decide

lemma check_empty : (F12List94.all fun a =>
    (F3ByC31 ((unpackC a 0).1 * 5 + (unpackC a 1).1)).all fun f3 =>
      !(unpackC a 0 == unpackC f3 3 && compat (unpackM a 0) (unpackM f3 3) &&
        unpackC a 1 == unpackC f3 1 && compat (unpackM a 1) (unpackM f3 1) &&
        unpackC a 2 == unpackC f3 0 && compat (unpackM a 2) (unpackM f3 0) &&
        unpackC a 3 == unpackC f3 2 && compat (unpackM a 3) (unpackM f3 2))) = true := by decide

lemma no_normal_coloring_of_normalized {color : Fin 78 → Fin 5} {miss : Fin 52 → Fin 10}
    (hn : NormalAssign color miss) (hm45 : miss 45 = 9)
    (hc74 : color 74 = 0) (hc56 : color 56 = 1) (hc62 : color 62 = 2) : False := by
  have hw0 : pack4 (miss 5) (color 12) (miss 6) (color 14) (miss 40) (color 69) (miss 41) (color 70) ∈ WList330 := by
    have h := w_boundary_mem hn 0
    simpa only [show wPhi 0 1 = 5 from by decide, show wDang 0 0 = 12 from by decide, show wPhi 0 2 = 6 from by decide, show wDang 0 1 = 14 from by decide, show wPhi 0 6 = 40 from by decide, show wDang 0 2 = 69 from by decide, show wPhi 0 7 = 41 from by decide, show wDang 0 3 = 70 from by decide] using h
  have hw1 : pack4 (miss 2) (color 5) (miss 3) (color 7) (miss 48) (color 71) (miss 49) (color 69) ∈ WList330 := by
    have h := w_boundary_mem hn 1
    simpa only [show wPhi 1 1 = 2 from by decide, show wDang 1 0 = 5 from by decide, show wPhi 1 2 = 3 from by decide, show wDang 1 1 = 7 from by decide, show wPhi 1 6 = 48 from by decide, show wDang 1 2 = 71 from by decide, show wPhi 1 7 = 49 from by decide, show wDang 1 3 = 69 from by decide] using h
  have hw2 : pack4 (miss 14) (color 34) (miss 15) (color 28) (miss 18) (color 41) (miss 27) (color 14) ∈ WList330 := by
    have h := w_boundary_mem hn 2
    simpa only [show wPhi 2 1 = 14 from by decide, show wDang 2 0 = 34 from by decide, show wPhi 2 2 = 15 from by decide, show wDang 2 1 = 28 from by decide, show wPhi 2 6 = 18 from by decide, show wDang 2 2 = 41 from by decide, show wPhi 2 7 = 27 from by decide, show wDang 2 3 = 14 from by decide] using h
  have hw3 : pack4 (miss 11) (color 25) (miss 36) (color 44) (miss 34) (color 41) (miss 47) (color 5) ∈ WList330 := by
    have h := w_boundary_mem hn 3
    simpa only [show wPhi 3 1 = 11 from by decide, show wDang 3 0 = 25 from by decide, show wPhi 3 2 = 36 from by decide, show wDang 3 1 = 44 from by decide, show wPhi 3 6 = 34 from by decide, show wDang 3 2 = 41 from by decide, show wPhi 3 7 = 47 from by decide, show wDang 3 3 = 5 from by decide] using h
  have hw4 : pack4 (miss 9) (color 22) (miss 12) (color 28) (miss 10) (color 24) (miss 42) (color 71) ∈ WList330 := by
    have h := w_boundary_mem hn 4
    simpa only [show wPhi 4 1 = 9 from by decide, show wDang 4 0 = 22 from by decide, show wPhi 4 2 = 12 from by decide, show wDang 4 1 = 28 from by decide, show wPhi 4 6 = 10 from by decide, show wDang 4 2 = 24 from by decide, show wPhi 4 7 = 42 from by decide, show wDang 4 3 = 71 from by decide] using h
  have hw5 : pack4 (miss 13) (color 22) (miss 19) (color 44) (miss 21) (color 48) (miss 28) (color 12) ∈ WList330 := by
    have h := w_boundary_mem hn 5
    simpa only [show wPhi 5 1 = 13 from by decide, show wDang 5 0 = 22 from by decide, show wPhi 5 2 = 19 from by decide, show wDang 5 1 = 44 from by decide, show wPhi 5 6 = 21 from by decide, show wDang 5 2 = 48 from by decide, show wPhi 5 7 = 28 from by decide, show wDang 5 3 = 12 from by decide] using h
  have hv46 : NormalVertex (miss 46) 0 (color 70) (color 7) := by
    rw [← hc74]
    exact normalVertex_of_inc3 hn.1 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv31 : NormalVertex (miss 31) 1 (color 34) (color 25) := by
    rw [← hc56]
    exact normalVertex_of_inc3 hn.1 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv35 : NormalVertex (miss 35) 2 (color 24) (color 48) := by
    rw [← hc62]
    exact normalVertex_of_inc3 hn.1 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf1 : pack4 (miss 5) (color 12) (miss 6) (color 14) (miss 2) (color 5) (miss 48) (color 71) ∈ F1List116 := by
    have hc := check_F1 _ hw0
    simp only [checkF1Step, List.all_eq_true] at hc
    obtain ⟨u0m, u0c, u1m, u1c, u2m, u2c, u3m, u3c⟩ := unpack_pack4 (miss 5) (color 12) (miss 6) (color 14) (miss 40) (color 69) (miss 41) (color 70)
    obtain ⟨v0m, v0c, v1m, v1c, v2m, v2c, v3m, v3c⟩ := unpack_pack4 (miss 2) (color 5) (miss 3) (color 7) (miss 48) (color 71) (miss 49) (color 69)
    rw [u2m, u2c, u3m, u3c, u0m, u0c, u1m, u1c] at hc
    have h1 := hc (miss 49) (mem_compatList _ _ (compat_between hn.2 69 40 49 (by decide)))
    have hw1b := mem_WBySlotMC 3 _ hw1
    have hw1b' : pack4 (miss 2) (color 5) (miss 3) (color 7) (miss 48) (color 71) (miss 49) (color 69) ∈ WBySlotMC 3 ((miss 49).1 * 5 + (color 69).1) := by
      simpa only [v3m, v3c, pack1] using hw1b
    have h2 := h1 _ hw1b'
    rw [v1m, v1c, v0m, v0c, v2m, v2c] at h2
    have ⟨d01, d02, d12, _⟩ := hv46
    have hif : (color 70 == 0 || color 7 == 0 || color 70 == color 7) = false := by
      simp [d01.symm, d02.symm, d12]
    have hum : uniqueMiss 0 (color 70) (color 7) = miss 46 := uniqueMiss_of_normalVertex hv46
    have hcm1 : compat (miss 46) 9 = true := hm45 ▸ compat_between hn.2 74 46 45 (by decide)
    have hcm2 : compat (miss 41) (miss 46) = true := compat_between hn.2 70 41 46 (by decide)
    have hcm3 : compat (miss 3) (miss 46) = true := compat_between hn.2 7 3 46 (by decide)
    simp only [hif, Bool.false_eq_true, ↓reduceIte, hum, hcm1, hcm2, hcm3, Bool.and_self, Bool.not_true] at h2
    exact mem_F1_of_by0 _ h2
  have hf2 : pack4 (miss 27) (color 14) (miss 15) (color 28) (miss 47) (color 5) (miss 36) (color 44) ∈ F2List116 := by
    have hc := check_F2 _ hw2
    simp only [checkF2Step, List.all_eq_true] at hc
    obtain ⟨u0m, u0c, u1m, u1c, u2m, u2c, u3m, u3c⟩ := unpack_pack4 (miss 14) (color 34) (miss 15) (color 28) (miss 18) (color 41) (miss 27) (color 14)
    obtain ⟨v0m, v0c, v1m, v1c, v2m, v2c, v3m, v3c⟩ := unpack_pack4 (miss 11) (color 25) (miss 36) (color 44) (miss 34) (color 41) (miss 47) (color 5)
    rw [u2m, u2c, u0m, u0c, u3m, u3c, u1m, u1c] at hc
    have h1 := hc (miss 34) (mem_compatList _ _ (compat_between hn.2 41 18 34 (by decide)))
    have hw3b := mem_WBySlotMC 2 _ hw3
    have hw3b' : pack4 (miss 11) (color 25) (miss 36) (color 44) (miss 34) (color 41) (miss 47) (color 5) ∈ WBySlotMC 2 ((miss 34).1 * 5 + (color 41).1) := by
      simpa only [v2m, v2c, pack1] using hw3b
    have h2 := h1 _ hw3b'
    rw [v0m, v0c, v3m, v3c, v1m, v1c] at h2
    have ⟨d01, d02, d12, _⟩ := hv31
    have hif : (color 34 == 1 || color 25 == 1 || color 34 == color 25) = false := by
      simp [d01.symm, d02.symm, d12]
    have hum : uniqueMiss 1 (color 34) (color 25) = miss 31 := uniqueMiss_of_normalVertex hv31
    have hcm1 : compat (miss 31) 9 = true := hm45 ▸ compat_between hn.2 56 31 45 (by decide)
    have hcm2 : compat (miss 14) (miss 31) = true := compat_between hn.2 34 14 31 (by decide)
    have hcm3 : compat (miss 11) (miss 31) = true := compat_between hn.2 25 11 31 (by decide)
    simp only [hif, Bool.false_eq_true, ↓reduceIte, hum, hcm1, hcm2, hcm3, Bool.and_self, Bool.not_true] at h2
    exact mem_F2_of_by0 _ h2
  have hf3 : pack4 (miss 12) (color 28) (miss 42) (color 71) (miss 19) (color 44) (miss 28) (color 12) ∈ F3List116 := by
    have hc := check_F3 _ hw4
    simp only [checkF3Step, List.all_eq_true] at hc
    obtain ⟨u0m, u0c, u1m, u1c, u2m, u2c, u3m, u3c⟩ := unpack_pack4 (miss 9) (color 22) (miss 12) (color 28) (miss 10) (color 24) (miss 42) (color 71)
    obtain ⟨v0m, v0c, v1m, v1c, v2m, v2c, v3m, v3c⟩ := unpack_pack4 (miss 13) (color 22) (miss 19) (color 44) (miss 21) (color 48) (miss 28) (color 12)
    rw [u0m, u0c, u2m, u2c, u1m, u1c, u3m, u3c] at hc
    have h1 := hc (miss 13) (mem_compatList _ _ (compat_between hn.2 22 9 13 (by decide)))
    have hw5b := mem_WBySlotMC 0 _ hw5
    have hw5b' : pack4 (miss 13) (color 22) (miss 19) (color 44) (miss 21) (color 48) (miss 28) (color 12) ∈ WBySlotMC 0 ((miss 13).1 * 5 + (color 22).1) := by
      simpa only [v0m, v0c, pack1] using hw5b
    have h2 := h1 _ hw5b'
    rw [v2m, v2c, v1m, v1c, v3m, v3c] at h2
    have ⟨d01, d02, d12, _⟩ := hv35
    have hif : (color 24 == 2 || color 48 == 2 || color 24 == color 48) = false := by
      simp [d01.symm, d02.symm, d12]
    have hum : uniqueMiss 2 (color 24) (color 48) = miss 35 := uniqueMiss_of_normalVertex hv35
    have hcm1 : compat (miss 35) 9 = true := hm45 ▸ compat_between hn.2 62 35 45 (by decide)
    have hcm2 : compat (miss 10) (miss 35) = true := compat_between hn.2 24 10 35 (by decide)
    have hcm3 : compat (miss 21) (miss 35) = true := compat_between hn.2 48 21 35 (by decide)
    simp only [hif, Bool.false_eq_true, ↓reduceIte, hum, hcm1, hcm2, hcm3, Bool.and_self, Bool.not_true] at h2
    exact mem_F3_of_by0 _ h2
  have hf12 : pack4 (miss 5) (color 12) (miss 48) (color 71) (miss 15) (color 28) (miss 36) (color 44) ∈ F12List94 := by
    have hc := check_F12
    simp only [List.all_eq_true] at hc
    obtain ⟨u0m, u0c, u1m, u1c, u2m, u2c, u3m, u3c⟩ := unpack_pack4 (miss 5) (color 12) (miss 6) (color 14) (miss 2) (color 5) (miss 48) (color 71)
    obtain ⟨v0m, v0c, v1m, v1c, v2m, v2c, v3m, v3c⟩ := unpack_pack4 (miss 27) (color 14) (miss 15) (color 28) (miss 47) (color 5) (miss 36) (color 44)
    have hf2b := mem_F2ByC02 _ hf2
    have hf2b' : pack4 (miss 27) (color 14) (miss 15) (color 28) (miss 47) (color 5) (miss 36) (color 44) ∈ F2ByC02 ((color 14).1 * 5 + (color 5).1) := by
      simpa only [v0c, v2c] using hf2b
    have h2 := hc _ hf1 _ (by simpa only [u1c, u2c] using hf2b')
    rw [u1m, v0m, u2m, v2m, u0m, u0c, u3m, u3c, v1m, v1c, v3m, v3c] at h2
    have hc1 : compat (miss 6) (miss 27) = true := compat_between hn.2 14 6 27 (by decide)
    have hc2 : compat (miss 2) (miss 47) = true := compat_between hn.2 5 2 47 (by decide)
    simp only [hc1, hc2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
    exact List.contains_iff_mem.mp h2
  have hbot := check_empty
  simp only [List.all_eq_true] at hbot
  obtain ⟨a0m, a0c, a1m, a1c, a2m, a2c, a3m, a3c⟩ := unpack_pack4 (miss 5) (color 12) (miss 48) (color 71) (miss 15) (color 28) (miss 36) (color 44)
  obtain ⟨b0m, b0c, b1m, b1c, b2m, b2c, b3m, b3c⟩ := unpack_pack4 (miss 12) (color 28) (miss 42) (color 71) (miss 19) (color 44) (miss 28) (color 12)
  have hf3b := mem_F3ByC31 _ hf3
  have hf3b' : pack4 (miss 12) (color 28) (miss 42) (color 71) (miss 19) (color 44) (miss 28) (color 12) ∈ F3ByC31 ((color 12).1 * 5 + (color 71).1) := by
    simpa only [b3c, b1c] using hf3b
  have hfin := hbot _ hf12 _ (by simpa only [a0c, a1c] using hf3b')
  rw [a0m, a0c, a1m, a1c, a2m, a2c, a3m, a3c, b0m, b0c, b1m, b1c, b2m, b2c, b3m, b3c] at hfin
  have hca : compat (miss 5) (miss 28) = true := compat_between hn.2 12 5 28 (by decide)
  have hcb : compat (miss 48) (miss 42) = true := compat_between hn.2 71 48 42 (by decide)
  have hcc : compat (miss 15) (miss 12) = true := compat_between hn.2 28 15 12 (by decide)
  have hcd : compat (miss 36) (miss 19) = true := compat_between hn.2 44 36 19 (by decide)
  simp [hca, hcb, hcc, hcd] at hfin

end OMA.P_mo_333948

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333948.main) := by
  intro hmain
  obtain ⟨color0, hnorm⟩ := hmain 52 78 OMA.P_mo_333948.G
    OMA.P_mo_333948.G_cubic OMA.P_mo_333948.G_bridgeless OMA.P_mo_333948.G_ham
  obtain ⟨color, miss, hn, hm45, hc74, hc56, hc62⟩ :=
    OMA.P_mo_333948.normalAssign_normalized_of_isNormalColoring hnorm
  exact OMA.P_mo_333948.no_normal_coloring_of_normalized hn hm45 hc74 hc56 hc62
