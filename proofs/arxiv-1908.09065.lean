import OMAStatements.S_arxiv_1908_09065

open OMA.S_arxiv_1908_09065

/- The three blocks of the witness consist of a center with four neighbors
and two edges among those neighbors. Six degree-two marked vertices link
the blocks. This is the construction in Figure 2 of the source paper. -/

private abbrev Vertex := Fin 21

private def neighbors : Vertex → List Vertex :=
  ![[1, 2, 3, 4], [0, 3, 15], [0, 4, 16],
    [0, 1, 20], [0, 2, 19], [6, 7, 8, 9],
    [5, 8, 17], [5, 9, 18], [5, 6, 16],
    [5, 7, 15], [11, 12, 13, 14], [10, 13, 19],
    [10, 14, 20], [10, 11, 18], [10, 12, 17],
    [1, 9], [2, 8], [6, 14],
    [7, 13], [4, 11], [3, 12]]

private def witnesses : List (List Vertex) :=
  [[15, 1, 0, 2, 16, 8, 5, 9],
   [17, 6, 5, 7, 18, 13, 10, 14],
   [15, 1, 0, 2, 16, 8, 6, 17, 14, 10, 13, 18, 7, 9],
   [15, 1, 0, 4, 19, 11, 10, 14, 17, 6, 5, 9],
   [16, 2, 4, 19, 11, 10, 14, 17, 6, 8],
   [15, 1, 0, 4, 19, 11, 13, 18, 7, 9],
   [16, 2, 4, 19, 11, 13, 18, 7, 5, 8],
   [15, 1, 3, 20, 12, 14, 17, 6, 5, 9],
   [16, 2, 0, 3, 20, 12, 14, 17, 6, 8],
   [15, 1, 3, 20, 12, 10, 13, 18, 7, 9],
   [16, 2, 0, 3, 20, 12, 10, 13, 18, 7, 5, 8],
   [19, 4, 0, 3, 20, 12, 10, 11],
   [15, 1, 3, 20, 12, 10, 11, 19, 4, 2, 16, 8, 5, 9],
   [17, 6, 5, 7, 18, 13, 11, 19, 4, 0, 3, 20, 12, 14],
   [15, 1, 3, 20, 12, 14, 17, 6, 8, 16, 2, 4, 19, 11, 13, 18, 7, 9]]

private theorem neighbors_symm : ∀ u v : Vertex, v ∈ neighbors u ↔ u ∈ neighbors v := by
  decide +kernel

private theorem neighbors_loopless : ∀ u : Vertex, u ∉ neighbors u := by decide +kernel

private def graph : SimpleGraph Vertex where
  Adj u v := v ∈ neighbors u
  symm := ⟨fun u v => (neighbors_symm u v).mp⟩
  loopless := ⟨neighbors_loopless⟩

private def marked : List Vertex := [15, 16, 17, 18, 19, 20]

/-- Enumerate vertex-simple extensions of a reverse path, keeping those
that close at the root and have at least three vertices. -/
private def enumerate (r : Vertex) : ℕ → Vertex → List Vertex → List (List Vertex)
  | 0, u, seen =>
      if 3 ≤ seen.length ∧ r ∈ neighbors u then [seen] else []
  | k + 1, u, seen =>
      (if 3 ≤ seen.length ∧ r ∈ neighbors u then [seen] else []) ++
        (neighbors u).flatMap fun v =>
          if v ∈ seen then [] else enumerate r k v (v :: seen)

private theorem enumerate_complete (r : Vertex) (remaining : List Vertex)
    (u : Vertex) (seen : List Vertex) (fuel : ℕ)
    (hPath : Closes graph r u remaining) (hSimple : remaining.Nodup)
    (hDisjoint : ∀ v ∈ remaining, v ∉ seen)
    (hLength : 3 ≤ (remaining.reverse ++ seen).length) (hFuel : remaining.length ≤ fuel) :
    remaining.reverse ++ seen ∈ enumerate r fuel u seen := by
  induction remaining generalizing u seen fuel with
  | nil =>
      change r ∈ neighbors u at hPath
      simp only [List.reverse_nil, List.nil_append] at hLength ⊢
      cases fuel <;> simp [enumerate, hPath, hLength]
  | cons v rest ih =>
      cases fuel with
      | zero => simp at hFuel
      | succ fuel =>
          have hv : v ∉ seen := hDisjoint v (by simp)
          have hNodup := List.nodup_cons.mp hSimple
          change v ∈ neighbors u ∧ Closes graph r v rest at hPath
          apply List.mem_append_right
          apply List.mem_flatMap.mpr
          refine ⟨v, hPath.1, ?_⟩
          rw [if_neg hv]
          have hDisjoint' : ∀ w ∈ rest, w ∉ v :: seen := by
            intro w hw hw'
            rcases List.mem_cons.mp hw' with rfl | hws
            · exact hNodup.1 hw
            · exact hDisjoint w (List.mem_cons_of_mem _ hw) hws
          have hLength' : 3 ≤ (rest.reverse ++ v :: seen).length := by
            simpa [List.reverse_cons, List.append_assoc] using hLength
          have hFuel' : rest.length ≤ fuel := by simpa using hFuel
          simpa [List.reverse_cons, List.append_assoc] using
            ih v (v :: seen) fuel hPath.2 hNodup.2 hDisjoint' hLength' hFuel'

private def closesTest (r : Vertex) : Vertex → List Vertex → Bool
  | u, [] => decide (r ∈ neighbors u)
  | u, v :: tail => decide (v ∈ neighbors u) && closesTest r v tail

private theorem closesTest_iff (r u : Vertex) (tail : List Vertex) :
    closesTest r u tail = true ↔ Closes graph r u tail := by
  induction tail generalizing u with
  | nil => simp [closesTest, Closes, graph]
  | cons v tail ih => simp [closesTest, Closes, graph, ih]

private def valid : List Vertex → Bool
  | [] => false
  | r :: rest => decide (r ∈ marked ∧ 3 ≤ (r :: rest).length ∧ (r :: rest).Nodup) &&
      closesTest r r rest

private theorem valid_witnesses : witnesses.all valid = true := by decide +kernel

private theorem witness_cycle {p : List Vertex} (hp : p ∈ witnesses) :
    RootCycle graph marked.toFinset p := by
  have h := List.all_eq_true.mp valid_witnesses p hp
  cases p with
  | nil => simp [valid] at h
  | cons r rest =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨r, rest, rfl, List.mem_toFinset.mpr h.1.1, h.1.2.1, h.1.2.2,
        (closesTest_iff r r rest).mp h.2⟩

private def containsWitness (p : List Vertex) : Bool :=
  witnesses.any fun q => q.all fun v => p.contains v

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
private theorem covers_cycles :
    marked.all (fun r => (enumerate r 20 r [r]).all containsWitness) = true := by
  decide +kernel

private theorem some_witness {p : List Vertex} (hp : RootCycle graph marked.toFinset p) :
    ∃ q ∈ witnesses, ∀ v ∈ q, v ∈ p := by
  obtain ⟨r, rest, rfl, hr, hlen, hn, hclose⟩ := hp
  have hfuel : rest.length ≤ 20 := by
    have h : rest.length < 21 := by simpa using hn.length_le_card
    omega
  have hrev : rest.reverse ++ [r] ∈ enumerate r 20 r [r] := by
    refine enumerate_complete r rest r [r] 20 hclose
      (List.nodup_cons.mp hn).2 ?_ ?_ hfuel
    · intro v hv hvr
      have he : v = r := by simpa using hvr
      subst v
      exact (List.nodup_cons.mp hn).1 hv
    · simpa [Nat.add_comm] using hlen
  have hc := List.all_eq_true.mp (List.all_eq_true.mp covers_cycles r
    (List.mem_toFinset.mp hr)) _ hrev
  obtain ⟨q, hq, hsub⟩ := List.any_eq_true.mp hc
  refine ⟨q, hq, ?_⟩
  intro v hv
  simpa [or_comm] using List.all_eq_true.mp hsub v hv

private theorem witness_overlap :
    witnesses.all (fun p => witnesses.all (fun q => p.any q.contains)) = true := by
  decide +kernel

private def avoids (a b c : Vertex) (p : List Vertex) : Bool :=
  !(p.contains a || p.contains b || p.contains c)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
private theorem avoids_triples :
    ∀ a b c : Vertex, witnesses.any (avoids a b c) = true := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_09065.main := by
  refine ⟨graph, marked.toFinset, ?_, ?_, ?_⟩
  · refine ⟨[15, 1, 0, 2, 16, 8, 5, 9], witness_cycle ?_⟩
    decide
  · intro p q hp hq
    obtain ⟨p', hp', hpSub⟩ := some_witness hp
    obtain ⟨q', hq', hqSub⟩ := some_witness hq
    obtain ⟨v, hvp, hvq⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp witness_overlap p' hp') q' hq')
    exact ⟨v, hpSub v hvp, hqSub v (by simpa using hvq)⟩
  · intro T hT
    obtain ⟨U, hTU, _, hU⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ T) hT (by decide : 3 ≤ (Finset.univ : Finset Vertex).card)
    obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hU
    obtain ⟨p, hp, hav⟩ := List.any_eq_true.mp (avoids_triples a b c)
    have habc : a ∉ p ∧ b ∉ p ∧ c ∉ p := by
      simpa [avoids, and_assoc] using hav
    refine ⟨p, witness_cycle hp, ?_⟩
    intro v hv hvt
    have hmem := hTU hvt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact habc.1 hv
    · exact habc.2.1 hv
    · exact habc.2.2 hv
