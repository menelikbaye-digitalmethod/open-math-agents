import OMAStatements.S_oeis_a194433

/-!
# Dyadic frontier and collision reduction for the plus-seeded toothpick automaton

Omar E. Pol proposed the conjecture in OEIS A194433 for the rule described in A194432.
The registered model was merged in upstream PR #53783.
-- Credit: @sturdy4days
The outer column follows an XOR recurrence. Two equal time increments cancel the central terms.
The oblique faces follow a second XOR recurrence. Every fresh leaf on the eight faces is one of eight extremal tips.
H1 controls an isolated raw proposal. H2 controls competing proposals after old crossings.
Both are predicates about the structure before the dyadic generation.
-/

namespace OMA.R_oeis_a194433_R1

open OMA.S_oeis_a194433

/-- If a single raw edge reaches a previously empty point inside the dyadic octagon,
its diagonal crosses an edge already present. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let n := 2^k
    let S := structureAt (n-1)
    ∀ w : Point, (|w.1| < (n:ℤ) ∧ |w.2| < (n:ℤ) ∧ |w.1|+|w.2| < (n:ℤ)+(n:ℤ)/2) → w ∉ vertices S → ∀ u : Point,
      mkEdge w u ∈ rawCandidates S →
      (∀ v : Point, mkEdge w v ∈ rawCandidates S → v=u) →
      (isDiag (mkEdge w u) = true ∧ oppDiag (mkEdge w u) ∈ S)

/-- If more than one raw edge reaches a previously empty point inside the dyadic
octagon, any unobstructed proposal has a second, distinct unobstructed proposal. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let n := 2^k
    let S := structureAt (n-1)
    ∀ w : Point, (|w.1| < (n:ℤ) ∧ |w.2| < (n:ℤ) ∧ |w.1|+|w.2| < (n:ℤ)+(n:ℤ)/2) → w ∉ vertices S → ∀ u : Point,
      mkEdge w u ∈ rawCandidates S → ¬(isDiag (mkEdge w u) = true ∧ oppDiag (mkEdge w u) ∈ S) →
      (∃ v : Point, v ≠ u ∧ mkEdge w v ∈ rawCandidates S) →
      ∃ t : Point, t ≠ u ∧ mkEdge w t ∈ rawCandidates S ∧ ¬(isDiag (mkEdge w t) = true ∧ oppDiag (mkEdge w t) ∈ S)

theorem mk_cases :
    ∀ (p q : Point), mkEdge p q = (p,q) ∨ mkEdge p q = (q,p) := by
  exact fun (p q : Point) => by
    unfold mkEdge
    split <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mk_swap :
    ∀ (p q : Point), mkEdge q p = mkEdge p q := by
  exact fun (p q : Point) => by
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp only [mkEdge, ptLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    split <;> split <;> simp_all [Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem canon_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (p q : Point), Canonical (mkEdge p q) := by
  intro Canonical
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [Canonical,h]
    · unfold Canonical
      rw [h]
      exact (mk_swap p q).trans h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem turn_mk :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := by
  intro rot turn
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [turn,h]
    · simp [turn,h,mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem turn_four :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := by
  intro rot turn Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @OMA.R_oeis_a194433_R1.turn_mk
  exact fun (e : Edge) (he : Canonical e) => by
    let x := e.1
    let y := e.2
    have first : turn e = mkEdge (rot x) (rot y) := rfl
    have second := congrArg (fun z => turn (turn z)) (turn_mk (rot x) (rot y))
    have third := congrArg turn (turn_mk (rot (rot x)) (rot (rot y)))
    have fourth := turn_mk (rot (rot (rot x))) (rot (rot (rot y)))
    exact (congrArg (fun z => turn (turn (turn z))) first).trans
      (second.trans (third.trans (fourth.trans (by simpa only [x,y,rot,neg_neg] using he))))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mem_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := by
  intro rot turn Closed Canonical
  have turn_four : ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := @OMA.R_oeis_a194433_R1.turn_four
  exact fun {S : Finset Edge} (h : Closed S) (e : Edge) (he : Canonical e) => by
    refine ⟨fun ht => ?_, h e⟩
    simpa only [turn_four e he] using h _ (h _ (h _ ht))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_mk :
    ∀ (p q : Point), isDiag (mkEdge p q) = (p.1 != q.1 && p.2 != q.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h <;> rw [h] <;> simp only [isDiag]
    congr 1 <;> exact bne_comm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (e : Edge), isDiag (turn e) = isDiag e := by
  intro rot turn
  exact fun (e : Edge) => by
    unfold turn
    rw [diag_mk]
    apply Bool.eq_iff_iff.mpr
    simp [rot,isDiag,and_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opp_mk :
    ∀ (p q : Point), oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
  exact fun (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [oppDiag,h]
    · simpa [oppDiag,h] using mk_swap (p.1,q.2) (q.1,p.2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opp_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := by
  intro rot turn
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @OMA.R_oeis_a194433_R1.turn_mk
  exact fun (e : Edge) => by
    change turn (mkEdge _ _) = oppDiag (mkEdge (rot e.1) (rot e.2))
    rw [turn_mk,opp_mk]
    exact mk_swap _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbor_iff :
    ∀ (S : Finset Edge) (v u : Point), u ∈ neighbors S v ↔ ∃ e ∈ S,
          (e.1 = v ∧ e.2 = u) ∨ (e.1 = u ∧ e.2 = v) := by
  exact fun (S : Finset Edge) (v u : Point) => by
    simp only [neighbors,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨e,⟨he,hv⟩,hu⟩
      refine ⟨e,he,?_⟩
      split at hu <;> grind
    · rintro ⟨e,he,h|h⟩
      · exact ⟨e,⟨he,Or.inl h.1⟩,by simp [h.1,h.2]⟩
      · exact ⟨e,⟨he,Or.inr h.2⟩,by grind⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbor_mk :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := by
  intro Canonical
  exact fun {S : Finset Edge} (canon : ∀ e ∈ S, Canonical e) (v u : Point) => by
    rw [neighbor_iff]
    constructor
    · rintro ⟨e,he,h|h⟩
      · rw [←h.1,←h.2,canon e he]
        exact he
      · rw [mk_swap,←h.1,←h.2,canon e he]
        exact he
    · intro h
      refine ⟨_,h,?_⟩
      rcases mk_cases v u with hh|hh <;> simp [hh]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem rot_inj :
    let rot (p : Point) : Point := (-p.2, p.1)
    Function.Injective rot := by
  intro rot
  exact by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simpa [rot, Prod.ext_iff, and_comm] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbors_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (v : Point), neighbors S (rot v) = (neighbors S v).image rot := by
  intro rot turn Closed Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @OMA.R_oeis_a194433_R1.turn_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @OMA.R_oeis_a194433_R1.mem_turn
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have rot_inj : Function.Injective rot := @OMA.R_oeis_a194433_R1.rot_inj
  exact fun {S : Finset Edge} (hc : Closed S) (canon : ∀ e ∈ S, Canonical e)
      (v : Point) => by
    ext u
    let w : Point := (u.2,-u.1)
    have rw' : rot w = u := by simp [w,rot]
    rw [←rw',neighbor_mk canon,←turn_mk,mem_turn hc (mkEdge v w) (canon_mk _ _),←neighbor_mk canon]
    constructor
    · exact Finset.mem_image_of_mem _
    · rintro hm
      obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hm
      rwa [←rot_inj h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_iff :
    ∀ (S : Finset Edge) (v : Point), v ∈ vertices S ↔ ∃ u, u ∈ neighbors S v := by
  exact fun (S : Finset Edge) (v : Point) => by
    simp only [vertices, Finset.mem_biUnion, Finset.mem_insert,Finset.mem_singleton,neighbor_iff]
    grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dirs_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := by
  intro rot
  exact fun (d b : Point) (hd : d ≠ (0,0)) (hb : b ∈ branchDirs d) => by
    obtain ⟨x,y⟩ := d
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp_all [rot,branchDirs,Prod.ext_iff] <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_witness :
    ∀ (S : Finset Edge) (e : Edge), e ∈ rawCandidates S ↔
        ∃ v ∈ vertices S, (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e := by
  exact fun (S : Finset Edge) (e : Edge) => by
    simp only [rawCandidates, Finset.mem_biUnion]
    constructor
    · rintro ⟨v,hv,hh⟩
      split at hh
      · exact ⟨v,hv,by assumption,by simpa only [Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using hh⟩
      · simp at hh
    · rintro ⟨v,hv,hd,hh⟩
      exact ⟨v,hv,by simpa only [hd,if_true,Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] using hh⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
        (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := by
  intro rot turn Closed Canonical
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @OMA.R_oeis_a194433_R1.turn_mk
  have rot_inj : Function.Injective rot := @OMA.R_oeis_a194433_R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @OMA.R_oeis_a194433_R1.neighbors_turn
  have dirs_turn : ∀ (d b : Point) (_hd : d ≠ (0,0)) (_hb : b ∈ branchDirs d), rot b ∈ branchDirs (rot d) := @OMA.R_oeis_a194433_R1.dirs_turn
  exact fun {S : Finset Edge} (hc : Closed S) (canon : ∀ e ∈ S, Canonical e)
      (loops : ∀ e ∈ S, e.1 ≠ e.2) => by
    intro e he
    obtain ⟨v,hv,hd,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 he
    have hu' : rot u ∈ neighbors S (rot v) := by
      rw [neighbors_turn hc canon]
      exact Finset.mem_image_of_mem _ hu
    have hd' : (neighbors S (rot v)).card = 1 := by
      rw [neighbors_turn hc canon,Finset.card_image_of_injective _ rot_inj,hd]
    have hv' : rot v ∈ vertices S := (vertex_iff _ _).2 ⟨_,hu'⟩
    have huv : v ≠ u := by
      rintro rfl
      obtain ⟨f,hf,h|h⟩ := (neighbor_iff _ _ _).1 hu <;> exact loops f hf (h.1.trans h.2.symm)
    have hdiff : (v.1-u.1,v.2-u.2) ≠ (0,0) := by
      simp only [ne_eq,Prod.ext_iff] at huv ⊢
      grind
    have hh := dirs_turn _ _ hdiff hb
    apply (raw_witness _ _).2
    refine ⟨_,hv',hd',_,hu',rot b,?_,?_⟩
    · convert hh using 2; simp [rot]; omega
    · rw [turn_mk]
      simp [rot,add_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_canon :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := by
  intro Canonical
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ rawCandidates S) => by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := (raw_witness _ _).1 h
    exact canon_mk _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem free_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @OMA.R_oeis_a194433_R1.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @OMA.R_oeis_a194433_R1.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @OMA.R_oeis_a194433_R1.opp_turn
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @OMA.R_oeis_a194433_R1.raw_canon
  exact fun {S : Finset Edge} (hc : Closed S) (hr : Closed (rawCandidates S)) => by
    intro e he
    obtain ⟨he,hn,hx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hr _ he,?_,?_⟩
    · exact fun h => hn ((mem_turn hc _ (raw_canon he)).1 h)
    · rw [diag_turn,←opp_turn,mem_turn hc (oppDiag e) (canon_mk _ _)]
      exact hx

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_closed :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := by
  intro rot turn Closed
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have mem_turn : ∀ {S : Finset Edge} (_h : Closed S) (e : Edge) (_he : Canonical e), turn e ∈ S ↔ e ∈ S := @OMA.R_oeis_a194433_R1.mem_turn
  have diag_turn : ∀ (e : Edge), isDiag (turn e) = isDiag e := @OMA.R_oeis_a194433_R1.diag_turn
  have opp_turn : ∀ (e : Edge), turn (oppDiag e) = oppDiag (turn e) := @OMA.R_oeis_a194433_R1.opp_turn
  exact fun {S : Finset Edge} (hf : Closed (freeCandidates S)) => by
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hf _ he,?_⟩
    rw [diag_turn,←opp_turn,mem_turn hf (oppDiag e) (canon_mk _ _)]
    exact hx

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_unit :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
        (_h : e ∈ rawCandidates S), UnitEdge e := by
  intro UnitEdge
  exact fun {S : Finset Edge} (hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (h : e ∈ rawCandidates S) => by
    obtain ⟨v,_,_,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 h
    obtain ⟨f,hf,h⟩ := (neighbor_iff _ _ _).1 hu
    have hf' := hs _ hf
    have hbds : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := by
      unfold UnitEdge at hf'
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have valid : -1 ≤ b.1 ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 ∧ b.2 ≤ 1 ∧ (b.1 ≠ 0 ∨ b.2 ≠ 0) := by
      by_cases hx : v.1-u.1=0 <;> by_cases hy : v.2-u.2=0 <;>
        simp [branchDirs,hx,hy] at hb <;> rcases hb with rfl|rfl <;> dsimp <;> omega
    rcases mk_cases v (v.1+b.1,v.2+b.2) with hh|hh <;>
      rw [hh] <;> simp only [UnitEdge,ne_eq,Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_raw :
    ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ addedEdges S), e ∈ rawCandidates S := by
  exact fun {S : Finset Edge} {e : Edge} (h : e ∈ addedEdges S) => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := by
  intro rot turn Closed Canonical UnitEdge Invariants
  have raw_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (_loops : ∀ e ∈ S, e.1 ≠ e.2), Closed (rawCandidates S) := @OMA.R_oeis_a194433_R1.raw_closed
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @OMA.R_oeis_a194433_R1.raw_canon
  have free_closed : ∀ {S : Finset Edge} (_hc : Closed S) (_hr : Closed (rawCandidates S)), Closed (freeCandidates S) := @OMA.R_oeis_a194433_R1.free_closed
  have added_closed : ∀ {S : Finset Edge} (_hf : Closed (freeCandidates S)), Closed (addedEdges S) := @OMA.R_oeis_a194433_R1.added_closed
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @OMA.R_oeis_a194433_R1.raw_unit
  exact fun {S : Finset Edge} (hs : Invariants S) => by
    obtain ⟨hc,hcan,hu⟩ := hs
    exact ⟨added_closed (free_closed hc (raw_closed hc hcan (fun e he => (hu e he).2.2.2.2))),
      fun _ he => raw_canon (added_raw he),fun _ he => raw_unit hu (added_raw he)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem structure_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    ∀ (n : ℕ), Invariants (structureAt n) := by
  intro rot turn Closed Canonical UnitEdge Invariants
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @OMA.R_oeis_a194433_R1.added_invariants
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,Invariants,Closed]
      rcases n with _|n
      · change Closed initialCross ∧ (∀ e ∈ initialCross, Canonical e) ∧ ∀ e ∈ initialCross, UnitEdge e
        constructor
        · intro e he
          simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he
          rcases he with rfl|rfl|rfl|rfl <;> decide
        constructor <;> intro e he <;>
          simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he <;>
          rcases he with rfl|rfl|rfl|rfl <;> first | exact canon_mk _ _ | (unfold UnitEdge; decide)
      · obtain ⟨hc,hcan,hu⟩ := ih (n+1) (by omega)
        obtain ⟨hac,hacan,hau⟩ := added_invariants ⟨hc,hcan,hu⟩
        change Invariants (structureAt (n+1) ∪ addedEdges (structureAt (n+1)))
        refine ⟨?_,?_,?_⟩
        · intro e he
          rcases Finset.mem_union.mp he with he|he
          · exact Finset.mem_union_left _ (hc _ he)
          · exact Finset.mem_union_right _ (hac _ he)
        · intro e he
          exact (Finset.mem_union.mp he).elim (hcan e) (hacan e)
        · intro e he
          exact (Finset.mem_union.mp he).elim (hu e) (hau e)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mirror_twice :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := by
  intro mirror
  exact fun (b : Bool) (p : Point) => by
    cases b <;> simp [mirror]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mirrored_mk :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := by
  intro mirror mirrored
  exact fun (b : Bool) (p q : Point) => by
    rcases mk_cases p q with h|h
    · simp [mirrored,h]
    · simp [mirrored,h,mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mem_mirrored :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := by
  intro Canonical EdgeMapClosed mirror mirrored
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @OMA.R_oeis_a194433_R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @OMA.R_oeis_a194433_R1.mirrored_mk
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (he : Canonical e) => by
    refine ⟨fun h => ?_,hc _⟩
    have hh := hc _ h
    change mirrored b (mkEdge (mirror b e.1) (mirror b e.2)) ∈ S at hh
    rwa [mirrored_mk,mirror_twice,mirror_twice,he] at hh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem neighbors_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @OMA.R_oeis_a194433_R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @OMA.R_oeis_a194433_R1.mirrored_mk
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @OMA.R_oeis_a194433_R1.mem_mirrored
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (canon : ∀ e ∈ S, Canonical e) (v : Point) => by
    ext u
    let w := mirror b u
    have hw : mirror b w = u := mirror_twice b u
    rw [←hw,neighbor_mk canon,←mirrored_mk,mem_mirrored hc _ (canon_mk _ _),←neighbor_mk canon]
    constructor
    · exact Finset.mem_image_of_mem _
    · intro h
      obtain ⟨z,hz,hh⟩ := Finset.mem_image.mp h
      have h' := congrArg (mirror b) hh
      rw [mirror_twice,mirror_twice] at h'
      rwa [←h']

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dirs_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := by
  intro mirror
  exact fun (t : Bool) (d b : Point) (hb : b ∈ branchDirs d) => by
    obtain ⟨x,y⟩ := d
    cases t <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp_all [mirror,branchDirs] <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
        (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @OMA.R_oeis_a194433_R1.mirror_twice
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @OMA.R_oeis_a194433_R1.mirrored_mk
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @OMA.R_oeis_a194433_R1.neighbors_mirror
  have dirs_mirror : ∀ (t : Bool) (d b : Point) (_hb : b ∈ branchDirs d), mirror t b ∈ branchDirs (mirror t d) := @OMA.R_oeis_a194433_R1.dirs_mirror
  exact fun {t : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror t) S)
      (canon : ∀ e ∈ S, Canonical e) => by
    intro e he
    obtain ⟨v,_,hd,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 he
    have hu' : mirror t u ∈ neighbors S (mirror t v) := by
      rw [neighbors_mirror hc canon]
      exact Finset.mem_image_of_mem _ hu
    have hd' : (neighbors S (mirror t v)).card = 1 := by
      rw [neighbors_mirror hc canon,Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice t)),hd]
    have hh := dirs_mirror t _ _ hb
    apply (raw_witness _ _).2
    refine ⟨_,(vertex_iff _ _).2 ⟨_,hu'⟩,hd',_,hu',mirror t b,?_,?_⟩
    · cases t <;> convert hh using 2 <;> simp [mirror] <;> omega
    · change _ = mirrored t _
      rw [mirrored_mk]
      cases t <;> simp [mirror,add_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_mirrored :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := by
  intro mirror mirrored
  exact fun (b : Bool) (e : Edge) => by
    unfold mirrored
    rw [diag_mk]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [mirror,isDiag]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opp_mirrored :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
    ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := by
  intro mirror mirrored
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @OMA.R_oeis_a194433_R1.mirrored_mk
  exact fun (b : Bool) (e : Edge) => by
    change mirrored b (mkEdge _ _) = oppDiag (mkEdge (mirror b e.1) (mirror b e.2))
    rw [mirrored_mk,opp_mk]
    cases b <;> rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_mirror :
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
        (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := by
  intro Canonical EdgeMapClosed mirror
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have canon_mk : ∀ (p q : Point), Canonical (mkEdge p q) := @OMA.R_oeis_a194433_R1.canon_mk
  have raw_canon : ∀ {S : Finset Edge} {e : Edge} (_h : e ∈ rawCandidates S), Canonical e := @OMA.R_oeis_a194433_R1.raw_canon
  have mem_mirrored : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (e : Edge) (_he : Canonical e), mirrored b e ∈ S ↔ e ∈ S := @OMA.R_oeis_a194433_R1.mem_mirrored
  have raw_mirror : ∀ {t : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror t) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror t) (rawCandidates S) := @OMA.R_oeis_a194433_R1.raw_mirror
  have diag_mirrored : ∀ (b : Bool) (e : Edge), isDiag (mirrored b e) = isDiag e := @OMA.R_oeis_a194433_R1.diag_mirrored
  have opp_mirrored : ∀ (b : Bool) (e : Edge), mirrored b (oppDiag e) = oppDiag (mirrored b e) := @OMA.R_oeis_a194433_R1.opp_mirrored
  exact fun {b : Bool} {S : Finset Edge} (hc : EdgeMapClosed (mirror b) S)
      (canon : ∀ e ∈ S, Canonical e) => by
    have hr := raw_mirror hc canon
    have hf : EdgeMapClosed (mirror b) (freeCandidates S) := by
      intro e he
      obtain ⟨he,hn,hx⟩ := Finset.mem_filter.mp he
      change mirrored b e ∈ freeCandidates S
      refine Finset.mem_filter.mpr ⟨hr _ he,?_,?_⟩
      · exact fun h => hn ((mem_mirrored hc _ (raw_canon he)).1 h)
      · rwa [diag_mirrored,←opp_mirrored,mem_mirrored hc (oppDiag e) (canon_mk _ _)]
    intro e he
    obtain ⟨he,hx⟩ := Finset.mem_filter.mp he
    change mirrored b e ∈ addedEdges S
    refine Finset.mem_filter.mpr ⟨hf _ he,?_⟩
    rwa [diag_mirrored,←opp_mirrored,mem_mirrored hf (oppDiag e) (canon_mk _ _)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_reflection :
    let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
      ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := by
  intro EdgeMapClosed mirror
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @OMA.R_oeis_a194433_R1.added_mirror
  exact fun (b : Bool) (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,EdgeMapClosed]
      rcases n with _|n
      · change EdgeMapClosed (mirror b) initialCross
        intro e he
        simp only [initialCross,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl <;> cases b <;> decide
      · have hc := ih (n+1) (by omega)
        have can := (structure_invariants (n+1)).2.1
        intro e he
        rcases Finset.mem_union.mp he with he|he
        · exact Finset.mem_union_left _ (hc _ he)
        · exact Finset.mem_union_right _ (added_mirror hc can _ he)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem in_mk_edge :
    ∀ {p q t u : Point} (_h : mkEdge p q = mkEdge t u), (p = t ∧ q = u) ∨ (p = u ∧ q = t) := by
  exact fun {p q t u : Point} (h : mkEdge p q = mkEdge t u) => by
    rcases mk_cases p q with hh|hh <;> rcases mk_cases t u with h'|h' <;>
      rw [hh,h'] at h <;> simp only [Prod.mk.injEq] at h <;> tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem unit_neighbor :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
        {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := by
  intro UnitEdge
  exact fun {S : Finset Edge} (h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (hv : u ∈ neighbors S v) => by
    obtain ⟨e,he,hp⟩ := (neighbor_iff _ _ _).1 hv
    have hh := h _ he
    unfold UnitEdge at hh
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem direction_bounds :
    ∀ {v u b : Point}
        (_lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), -1 ≤ b.1 ∧ b.1 ≤ 1 ∧ -1 ≤ b.2 ∧ b.2 ≤ 1 := by
  exact fun {v u b : Point}
      (lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    by_cases hx : v.1-u.1=0 <;> by_cases hy : v.2-u.2=0 <;>
      simp [branchDirs,hx,hy] at hb <;> rcases hb with rfl|rfl <;> dsimp <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bound_next :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let FrontBound (n : ℕ) (p q : Point) : Prop :=
      p.1 ≤ n ∧ (p.1 = n →
        p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
        (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
        (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
    ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := by
  intro peak FrontBound
  exact fun {n : ℕ} {v u b : Point} (hv : FrontBound n v u)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (width : b.1 ≤ 1) => by
    obtain ⟨lim,front⟩ := hv
    unfold FrontBound
    simp only [Nat.cast_add,Nat.cast_one]
    refine ⟨by omega,fun eq => ?_⟩
    have f : v.1 = n := by omega
    have bx : b.1 = 1 := by omega
    obtain ⟨hy,par,ux,shape,tip⟩ := front f
    have dx : v.1-u.1=1 := by omega
    split at shape
    next ev =>
      simp [branchDirs,dx,shape] at hb
      rcases hb with rfl|rfl <;> simp only at * <;>
        unfold peak at * <;> push_cast <;> split <;> omega
    next ev =>
      have ny : v.2-u.2 ≠ 0 := by omega
      simp [branchDirs,dx,ny] at hb
      rcases hb with rfl|rfl <;> simp only at * <;>
        unfold peak at * <;> push_cast <;> split <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bounds_at :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let FrontBound (n : ℕ) (p q : Point) : Prop :=
      p.1 ≤ n ∧ (p.1 = n →
        p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
        (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
        (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
    ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := by
  intro peak FrontBound
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @OMA.R_oeis_a194433_R1.unit_neighbor
  have bound_next : ∀ {n : ℕ} {v u b : Point} (_hv : FrontBound n v u)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) (_width : b.1 ≤ 1), FrontBound (n+1) (v.1+b.1,v.2+b.2) v := @OMA.R_oeis_a194433_R1.bound_next
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|n
      · simp [structureAt,neighbors]
      rcases n with _|n
      · intro p q h
        obtain ⟨e,he,h⟩ := (neighbor_iff _ _ _).1 h
        simp only [structureAt,initialCross,Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl|rfl|rfl <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          unfold FrontBound peak <;> decide
      · let t := n+1
        have hold := ih t (by dsimp [t]; omega)
        intro p q h
        obtain ⟨e,he,hpair⟩ := (neighbor_iff _ _ _).1 h
        change e ∈ structureAt t ∪ addedEdges (structureAt t) at he
        rcases Finset.mem_union.mp he with he|he
        · have hbefore := hold p q ((neighbor_iff _ _ _).2 ⟨_,he,hpair⟩)
          refine ⟨by have := hbefore.1; dsimp [t] at *; omega,?_⟩
          intro eq
          have := hbefore.1
          dsimp [t] at *
          omega
        · obtain ⟨v,_,_,u,hu,b,hb,rfl⟩ := (raw_witness _ _).1 (added_raw he)
          have hv := hold v u hu
          have wh := (direction_bounds (unit_neighbor (structure_invariants t).2.2 hu) hb).2.1
          let z : Point := (v.1+b.1,v.2+b.2)
          have hz : FrontBound (t+1) z v := bound_next hv hb wh
          have hvz : FrontBound (t+1) v z := by
            have hl := hv.1
            constructor <;> dsimp [t] at * <;> omega
          rcases mk_cases v z with hh|hh <;>
            change (mkEdge v z).1 = p ∧ (mkEdge v z).2 = q ∨ (mkEdge v z).1 = q ∧ (mkEdge v z).2 = p at hpair <;>
            rw [hh] at hpair <;> rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact hz | exact hvz

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_bound :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := by
  intro peak
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @OMA.R_oeis_a194433_R1.bounds_at
  exact fun {p : Point} {n : ℕ} (hp : p ∈ vertices (structureAt n)) => by
    obtain ⟨u,hu⟩ := (vertex_iff _ _).1 hp
    obtain ⟨hx,hf⟩ := bounds_at n p u hu
    exact ⟨hx,fun h => ⟨(hf h).1,(hf h).2.1⟩⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem tip_neighbors :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := by
  intro peak frontPoint frontPrev
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @OMA.R_oeis_a194433_R1.bounds_at
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n) => by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro h
      have hh := ((bounds_at n _ _ h).2 rfl)
      exact Prod.ext hh.2.2.1 (hh.2.2.2.2 rfl)
    · rintro rfl
      exact (neighbor_mk (structure_invariants n).2.1 _ _).2 hp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_from_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := by
  intro peak frontPoint frontPrev
  have tip_neighbors : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := @OMA.R_oeis_a194433_R1.tip_neighbors
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)) => by
    have hq := tip_neighbors hp
    have hn : frontPrev n ∈ neighbors (structureAt n) (frontPoint n) := by simp [hq]
    apply (raw_witness _ _).2
    refine ⟨_,(vertex_iff _ _).2 ⟨_,hn⟩,by simp [hq],_,hn,_,?_,rfl⟩
    simpa [frontPoint,frontPrev] using hb

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem edge_absent :
    ∀ {n : ℕ} {p q : Point} (_h : q ∉ vertices (structureAt n)), mkEdge p q ∉ structureAt n := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  exact fun {n : ℕ} {p q : Point} (h : q ∉ vertices (structureAt n)) => by
    intro he
    apply h
    apply (vertex_iff _ _).2
    refine ⟨p,(neighbor_mk (structure_invariants n).2.1 _ _).2 ?_⟩
    rwa [mk_swap]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_absent :
    ∀ {S : Finset Edge} {p q : Point} (_hp : p ∉ vertices S) (_hq : q ∉ vertices S), mkEdge p q ∉ rawCandidates S := by
  exact fun {S : Finset Edge} {p q : Point} (hp : p ∉ vertices S) (hq : q ∉ vertices S) => by
    intro he
    obtain ⟨v,hv,_,_,_,b,_,eq⟩ := (raw_witness _ _).1 he
    rcases in_mk_edge eq with hh|hh
    · exact hp (hh.1 ▸ hv)
    · exact hq (hh.1 ▸ hv)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diagonal_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := by
  intro peak frontPoint frontPrev
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @OMA.R_oeis_a194433_R1.raw_from_tip
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (odd : n%2 ≠ 0) (s : ℤ) (hs : s=1 ∨ s= -1) => by
    let e := mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s)
    have hb : (1,s) ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2) := by
      have he : peak n - ((n:ℤ)-1)/2 = 0 := by unfold peak; omega
      simpa [branchDirs,he] using hs
    have hr : e ∈ rawCandidates (structureAt n) := raw_from_tip hp _ hb
    have right (y : ℤ) : ((n:ℤ)+1,y) ∉ vertices (structureAt n) := by
      intro h
      have hx := (vertex_bound h).1
      dsimp at hx
      omega
    have across : ((n:ℤ),peak n+s) ∉ vertices (structureAt n) := by
      intro h
      have hx := ((vertex_bound h).2 rfl).2
      dsimp only at hx
      omega
    have id : oppDiag e = mkEdge ((n:ℤ),peak n+s) ((n:ℤ)+1,peak n) := opp_mk _ _
    have hfree : e ∈ freeCandidates (structureAt n) := by
      refine Finset.mem_filter.mpr ⟨hr,edge_absent (right _),?_⟩
      rintro ⟨_,ho⟩
      rw [id] at ho
      exact edge_absent (right _) ho
    refine Finset.mem_filter.mpr ⟨hfree,?_⟩
    rintro ⟨_,ho⟩
    change oppDiag e ∈ freeCandidates (structureAt n) at ho
    rw [id] at ho
    exact raw_absent across (right _) (Finset.mem_filter.mp ho).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem axial_tip :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
        (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := by
  intro peak frontPoint frontPrev
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
  have raw_from_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (b : Point) (_hb : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ rawCandidates (structureAt n) := @OMA.R_oeis_a194433_R1.raw_from_tip
  exact fun {n : ℕ} (hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (even : n%2 = 0) (b : Point) (hb : b=(1,0) ∨ b=(0,1)) => by
    let e := mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2)
    have hd : b ∈ branchDirs (1,peak n - ((n:ℤ)-1)/2) := by
      have ho : peak n - ((n:ℤ)-1)/2 = 1 := by unfold peak; omega
      simpa [branchDirs,ho] using hb
    have hr : e ∈ rawCandidates (structureAt n) := raw_from_tip hp _ hd
    have dn : isDiag e = false := by
      dsimp only [e]
      rw [diag_mk]
      rcases hb with rfl|rfl <;> simp [frontPoint]
    have noVertex : ((n:ℤ)+b.1,peak n+b.2) ∉ vertices (structureAt n) := by
      intro h
      have lim := vertex_bound h
      rcases hb with rfl|rfl <;> simp at lim
    have hf : e ∈ freeCandidates (structureAt n) := Finset.mem_filter.mpr ⟨hr,edge_absent noVertex,by simp [dn]⟩
    change e ∈ addedEdges (structureAt n)
    exact Finset.mem_filter.mpr ⟨hf,by simp [dn]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem peak_link :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
    ∀ (n : ℕ) (_hn : 1 ≤ n), mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n := by
  intro peak frontPoint frontPrev
  have diagonal_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := @OMA.R_oeis_a194433_R1.diagonal_tip
  have axial_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := @OMA.R_oeis_a194433_R1.axial_tip
  exact fun (n : ℕ) (hn : 1 ≤ n) => by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => decide
      | succ t =>
        have h0 := ih (by omega)
        let m := t+1
        change mkEdge (frontPoint (m+1)) (frontPrev (m+1)) ∈ structureAt m ∪ addedEdges (structureAt m)
        apply Finset.mem_union_right
        rw [mk_swap]
        have hprev : frontPrev (m+1) = frontPoint m := by
          apply Prod.ext <;> simp [frontPrev, frontPoint, peak]
        rw [hprev]
        by_cases he : m%2 ≠ 0
        · convert diagonal_tip h0 he 1 (Or.inl rfl) using 2
          apply Prod.ext <;> simp [frontPoint,peak] <;> omega
        · have hh := axial_tip h0 (by omega) (1,0) (Or.inl rfl)
          convert hh using 2
          apply Prod.ext <;> simp [frontPoint,peak] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem column_dirs :
    ∀ {n : ℕ} {z d : ℤ} {u : Point}
        (_hu : u ∈ neighbors (structureAt n) ((n:ℤ),z)), (1,d) ∈ branchDirs ((n:ℤ)-u.1,z-u.2) ↔
          (if n%2=0 then d=0 else d= -1 ∨ d=1) := by
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  let FrontBound (n : ℕ) (p q : Point) : Prop :=
    p.1 ≤ n ∧ (p.1 = n →
      p.2 ≤ peak n ∧ p.2 % 2 = peak n % 2 ∧ q.1 = (n:ℤ)-1 ∧
      (if n%2 ≠ 0 then q.2 = p.2 else q.2 = p.2-1 ∨ q.2 = p.2+1) ∧
      (p.2 = peak n → q.2 = ((n:ℤ)-1)/2))
  have bounds_at : ∀ (n : ℕ), ∀ p q, q ∈ neighbors (structureAt n) p → FrontBound n p q := @OMA.R_oeis_a194433_R1.bounds_at
  exact fun {n : ℕ} {z d : ℤ} {u : Point}
      (hu : u ∈ neighbors (structureAt n) ((n:ℤ),z)) => by
    have h := ((bounds_at n _ _ hu).2 rfl)
    obtain ⟨_,_,ux,shape,_⟩ := h
    dsimp only at ux shape
    have dx : (n:ℤ)-u.1=1 := by omega
    rw [dx]
    split at shape
    next odd =>
      have dy : z-u.2 = 0 := by omega
      simp [branchDirs,dy,odd,or_comm]
    next even =>
      have dy : z-u.2 ≠ 0 := by omega
      have ev : n%2=0 := by omega
      simp [branchDirs,dy,ev]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem right_absent :
    ∀ (n : ℕ) (y : ℤ), ((n:ℤ)+1,y) ∉ vertices (structureAt n) := by
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
  exact fun (n : ℕ) (y : ℤ) => by
    intro h
    have ht := (vertex_bound h).1
    dsimp only at ht
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem structure_next :
    ∀ {n : ℕ} (_hn : 1 ≤ n), structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  exact fun {n : ℕ} (hn : 1 ≤ n) => by
    cases n <;> first | omega | rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outgoing_column_added :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
        (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := by
  intro ColumnLeaf
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
  exact fun {n : ℕ} {z y : ℤ} (leaf : ColumnLeaf n z)
      (step : if n%2=0 then y=z else y=z-1 ∨ y=z+1) => by
    let e := mkEdge ((n:ℤ),z) ((n:ℤ)+1,y)
    obtain ⟨u, only⟩ := Finset.card_eq_one.mp leaf
    have hu : u ∈ neighbors (structureAt n) ((n:ℤ),z) := by simp [only]
    have hv : ((n:ℤ),z) ∈ vertices (structureAt n) := (vertex_iff _ _).2 ⟨u,hu⟩
    have hd := (column_dirs (d := y-z) hu).2 (by by_cases ev : n%2=0 <;> simp only [ev,if_true,if_false] at step ⊢ <;> omega)
    have raw : e ∈ rawCandidates (structureAt n) := by
      apply (raw_witness _ _).2
      exact ⟨_,hv,leaf,u,hu,(1,y-z),hd,by simp [e]⟩
    have other : oppDiag e = mkEdge ((n:ℤ),y) ((n:ℤ)+1,z) := opp_mk _ _
    have free : e ∈ freeCandidates (structureAt n) := by
      apply Finset.mem_filter.mpr
      refine ⟨raw,edge_absent (right_absent n y),?_⟩
      rintro ⟨_, h⟩
      exact edge_absent (right_absent n z) (other ▸ h)
    change e ∈ addedEdges (structureAt n)
    apply Finset.mem_filter.mpr
    refine ⟨free,?_⟩
    rintro ⟨diag, h⟩
    rw [other] at h
    have different : z ≠ y := by simpa [e,diag_mk] using diag
    have across : ((n:ℤ),y) ∉ vertices (structureAt n) := by
      intro hy
      have hz' := ((vertex_bound hv).2 rfl).2
      have hy' := ((vertex_bound hy).2 rfl).2
      dsimp only at hz' hy'
      split at step <;> omega
    exact raw_absent across (right_absent n z) (Finset.mem_filter.mp h).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem column_neighbors :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {n : ℕ} (_hn : 1 ≤ n) (y : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v=((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n%2=0 then y=z else y=z-1 ∨ y=z+1) := by
  intro ColumnLeaf
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @OMA.R_oeis_a194433_R1.unit_neighbor
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
  have outgoing_column_added : ∀ {n : ℕ} {z y : ℤ} (_leaf : ColumnLeaf n z)
      (_step : if n%2=0 then y=z else y=z-1 ∨ y=z+1), mkEdge ((n:ℤ),z) ((n:ℤ)+1,y) ∈ addedEdges (structureAt n) := @OMA.R_oeis_a194433_R1.outgoing_column_added
  exact fun {n : ℕ} (hn : 1 ≤ n) (y : ℤ) (v : Point) => by
    rw [neighbor_mk (structure_invariants _).2.1, mk_swap, structure_next hn, Finset.mem_union]
    constructor
    · rintro (old | new)
      · exact False.elim (edge_absent (right_absent n y) old)
      obtain ⟨s, hs, leaf, u, hu, b, dir, eq⟩ := (raw_witness _ _).1 (added_raw new)
      have bound := (vertex_bound hs).1
      have width := (direction_bounds (unit_neighbor (structure_invariants n).2.2 hu) dir).2.1
      rcases in_mk_edge eq with ⟨rfl, target⟩ | ⟨bad, _⟩
      · have tx := congrArg Prod.fst target
        have ty := congrArg Prod.snd target
        dsimp only at tx ty
        have sx : s.1=(n:ℤ) := by omega
        have bx : b.1=1 := by omega
        refine ⟨s.2, Prod.ext sx rfl, ?_, ?_⟩
        · change (neighbors (structureAt n) ((n:ℤ),s.2)).card = 1
          rwa [← sx]
        · have dir' : (1,b.2) ∈ branchDirs ((n:ℤ)-u.1,s.2-u.2) := by rwa [← sx, ← bx]
          have hu' : u ∈ neighbors (structureAt n) ((n:ℤ),s.2) := by rwa [← sx]
          have d := (column_dirs hu').1 dir'
          by_cases ev : n%2=0 <;> simp only [ev,if_true,if_false] at d ⊢ <;> omega
      · rw [bad] at hs
        exact False.elim (right_absent n y hs)
    · rintro ⟨z,rfl,leaf,step⟩
      exact Or.inr (outgoing_column_added leaf step)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_zero :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := by
  intro bit
  exact fun (y : ℤ) => rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_succ :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := by
  intro bit
  exact fun (t : ℕ) (y : ℤ) => rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem power_step :
    ∀ (f : ℕ → ℤ → ZMod 2)
        (_step : ∀ t y, f (t+1) y = f t (y-1)+f t (y+1))
        (j t : ℕ) (y : ℤ), f (t+2^j) y = f t (y-(2:ℤ)^j)+f t (y+(2:ℤ)^j) := by
  exact fun (f : ℕ → ℤ → ZMod 2)
      (step : ∀ t y, f (t+1) y = f t (y-1)+f t (y+1))
      (j t : ℕ) (y : ℤ) => by
    induction j generalizing t y with
    | zero => simpa using step t y
    | succ j ih =>
      have time : t+2^(j+1) = (t+2^j)+2^j := by rw [pow_succ]; omega
      rw [time, ih, ih, ih]
      have left : y-(2:ℤ)^j-2^j = y-2^(j+1) := by ring
      have right : y+(2:ℤ)^j+2^j = y+2^(j+1) := by ring
      rw [left, right, sub_add_cancel, add_sub_cancel_right]
      have two : (2 : ZMod 2) = 0 := by decide
      linear_combination f t y * two

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_at_power :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := by
  intro bit
  have bit_zero : ∀ (y : ℤ), bit 0 y = if y=0 then 1 else 0 := @OMA.R_oeis_a194433_R1.bit_zero
  have bit_succ : ∀ (t : ℕ) (y : ℤ), bit (t+1) y = bit t (y-1)+bit t (y+1) := @OMA.R_oeis_a194433_R1.bit_succ
  exact fun (j : ℕ) (y : ℤ) => by
    have h := power_step bit bit_succ j 0 y
    simp only [zero_add, bit_zero] at h
    have positive : (0 : ℤ) < 2^j := pow_pos (by decide) _
    rw [h]
    split_ifs <;> first | decide | omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem bit_succ_ne_zero :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
          (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := by
  intro bit
  exact fun (t : ℕ) (y : ℤ) => by
    have law : ∀ a b : ZMod 2, a+b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) := by decide
    exact law _ _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_next :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
          (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := by
  intro ColumnLeaf ColumnNeighborLaw
  exact fun {n : ℕ} (law : ColumnNeighborLaw n) (y : ℤ) => by
    classical
    let N := neighbors (structureAt (n+1)) ((n:ℤ)+1,y)
    change N.card = 1 ↔ _
    by_cases even : n%2 = 0
    · rw [if_pos even]
      have mem (v : Point) : v ∈ N ↔ v = ((n:ℤ),y) ∧ ColumnLeaf n y := by
        rw [show (v ∈ N) ↔ _ from law y v]
        simp [even]
      by_cases l : ColumnLeaf n y
      · have e : N = {((n:ℤ),y)} := by ext v; simp [mem,l]
        simp [e,l]
      · have e : N = ∅ := by ext v; simp [mem,l]
        simp [e,l]
    · rw [if_neg even]
      let a : Point := (n,y-1)
      let b : Point := (n,y+1)
      have distinct : a ≠ b := by
        intro h
        have hh := congrArg Prod.snd h
        dsimp [a,b] at hh
        omega
      have mem (v : Point) : v ∈ N ↔
          (v=a ∧ ColumnLeaf n (y-1)) ∨ (v=b ∧ ColumnLeaf n (y+1)) := by
        rw [show (v ∈ N) ↔ _ from law y v]
        simp only [even, if_false]
        constructor
        · rintro ⟨z,rfl,l,h|h⟩
          · have zz : z = y+1 := by omega
            exact Or.inr ⟨by rw [zz],zz ▸ l⟩
          · have zz : z = y-1 := by omega
            exact Or.inl ⟨by rw [zz],zz ▸ l⟩
        · rintro (⟨rfl,l⟩|⟨rfl,l⟩)
          · exact ⟨y-1,rfl,l,Or.inr (by omega)⟩
          · exact ⟨y+1,rfl,l,Or.inl (by omega)⟩
      have e : N = (if ColumnLeaf n (y-1) then {a} else ∅) ∪
          (if ColumnLeaf n (y+1) then {b} else ∅) := by
        ext v
        by_cases l : ColumnLeaf n (y-1) <;> by_cases r : ColumnLeaf n (y+1) <;> simp [mem,l,r]
      rw [e]
      by_cases l : ColumnLeaf n (y-1) <;> by_cases r : ColumnLeaf n (y+1) <;>
        simp [l,r,Xor,distinct]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_one :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := by
  intro ColumnLeaf
  exact fun (y : ℤ) => by
    have vertices_one : vertices (structureAt 1) =
        {((0,0) : Point), (1,0), (-1,0), (0,1), (0,-1)} := by decide +kernel
    constructor
    · intro leaf
      change (neighbors (structureAt 1) (1,y)).card=1 at leaf
      have ne : (neighbors (structureAt 1) (1,y)).Nonempty := Finset.card_pos.mp (by omega)
      have v := (vertex_iff (structureAt 1) (1,y)).2 ne
      rw [vertices_one] at v
      simpa using v
    · rintro rfl
      unfold ColumnLeaf
      decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_iff_bit :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ y : ℤ, ColumnLeaf n y ↔ bit (n/2) y ≠ 0 := by
  intro ColumnLeaf bit ColumnNeighborLaw
  have bit_succ_ne_zero : ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @OMA.R_oeis_a194433_R1.bit_succ_ne_zero
  have columnLeaf_next : ∀ {n : ℕ} (_law : ColumnNeighborLaw n) (y : ℤ), ColumnLeaf (n+1) y ↔
        (if n%2=0 then ColumnLeaf n y else Xor (ColumnLeaf n (y-1)) (ColumnLeaf n (y+1))) := @OMA.R_oeis_a194433_R1.columnLeaf_next
  have columnLeaf_one : ∀ (y : ℤ), ColumnLeaf 1 y ↔ y=0 := @OMA.R_oeis_a194433_R1.columnLeaf_one
  exact fun (laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (hn : 1 ≤ n) => by
    induction n,hn using Nat.le_induction with
    | base => intro y; simp [columnLeaf_one,bit]
    | succ n hn ih =>
      intro y
      rw [columnLeaf_next (laws n hn)]
      by_cases h : n % 2 = 0
      · rw [if_pos h,show (n+1)/2=n/2 by omega,ih]
      · rw [if_neg h,show (n+1)/2=n/2+1 by omega,bit_succ_ne_zero]
        simp only [Xor,ih,not_not]
        tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem columnLeaf_dyadic :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    let ColumnNeighborLaw (n : ℕ) : Prop :=
      ∀ (y : ℤ) (v : Point),
        v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
          ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
            (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
    ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
        {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := by
  intro ColumnLeaf ColumnNeighborLaw
  let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @OMA.R_oeis_a194433_R1.bit_at_power
  have columnLeaf_iff_bit : ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ y : ℤ, ColumnLeaf n y ↔ bit (n/2) y ≠ 0 := @OMA.R_oeis_a194433_R1.columnLeaf_iff_bit
  exact fun (laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
      {k : ℕ} (hk : 1 ≤ k) (y : ℤ) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have positive : 1 ≤ (2:ℕ)^(j+1) := Nat.one_le_pow _ _ (by decide)
    rw [columnLeaf_iff_bit laws positive, pow_succ, Nat.mul_div_cancel _ (by decide : 0<2),
      bit_at_power]
    change (if y = -(2:ℤ)^j ∨ y = (2:ℤ)^j then (1:ZMod 2) else 0) ≠ 0 ↔ _
    split_ifs <;> simp_all

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outer_dyadic :
    let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
      (neighbors (structureAt n) ((n:ℤ),y)).card = 1
    ∀ {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := by
  intro ColumnLeaf
  let ColumnNeighborLaw (n : ℕ) : Prop :=
    ∀ (y : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
        ∃ z : ℤ, v = ((n:ℤ),z) ∧ ColumnLeaf n z ∧
          (if n % 2 = 0 then y=z else y=z-1 ∨ y=z+1)
  have column_neighbors : ∀ {n : ℕ} (_hn : 1 ≤ n) (y : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) ((n:ℤ)+1,y) ↔
        ∃ z : ℤ, v=((n:ℤ),z) ∧ ColumnLeaf n z ∧
          (if n%2=0 then y=z else y=z-1 ∨ y=z+1) := @OMA.R_oeis_a194433_R1.column_neighbors
  have columnLeaf_dyadic : ∀ (_laws : ∀ n, 1 ≤ n → ColumnNeighborLaw n)
      {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := @OMA.R_oeis_a194433_R1.columnLeaf_dyadic
  exact fun {k : ℕ} (hk : 1 ≤ k) (y : ℤ) => columnLeaf_dyadic (fun _ hn => column_neighbors hn) hk y

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem raw_of_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := by
  intro Proposes
  exact fun {S v e} (h : Proposes S v e) => by
    obtain ⟨hh,u,hu,b,hb,h⟩ := h
    exact (raw_witness _ _).2 ⟨v,(vertex_iff _ _).2 ⟨u,hu⟩,hh,u,hu,b,hb,h⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem exists_proposes :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := by
  intro Proposes
  exact fun {S e} (h : e ∈ rawCandidates S) => by
    obtain ⟨v,_,hf⟩ := (raw_witness _ _).1 h
    exact ⟨v,hf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem local_turn :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
        color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := by
  intro UnitEdge color nextColor
  exact fun {v u b : Point} (hv : UnitEdge (mkEdge v u))
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    have lim : -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 ∧ v ≠ u := by
      rcases mk_cases v u with he|he <;> rw [he] at hv <;>
        simp only [UnitEdge,ne_eq,Prod.ext_iff] at hv ⊢ <;> omega
    rw [diag_mk,diag_mk]
    by_cases hx : v.1 = u.1 <;> by_cases hy : v.2 = u.2 <;>
      simp_all [branchDirs,sub_eq_zero] <;> rcases hb with rfl|rfl <;>
      simp_all [color,nextColor,Prod.ext_iff] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem free_origin :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
        (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
          color v = c ∧ color z = nextColor t c := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile nextColor
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have local_turn : ∀ {v u b : Point} (_hv : UnitEdge (mkEdge v u))
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = !(isDiag (mkEdge v u)) ∧
      color (v.1+b.1,v.2+b.2) = nextColor (isDiag (mkEdge v u)) (color v) := @OMA.R_oeis_a194433_R1.local_turn
  exact fun {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c)
      (prop : Proposes S v e) (he : e ∈ freeCandidates S) => by
    have fresh := age v e prop he
    obtain ⟨_,u,hu,b,hb,rfl⟩ := prop
    obtain ⟨ht,hc⟩ := prof v fresh u hu
    have hu' := (neighbor_mk inv.2.1 v u).1 hu
    have turn := local_turn (inv.2.2 _ hu') hb
    rw [ht,hc] at turn
    exact ⟨_,rfl,(vertex_iff _ _).2 ⟨u,hu⟩,turn.1,hc,turn.2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem diag_source_color :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
        (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile
  let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @OMA.R_oeis_a194433_R1.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @OMA.R_oeis_a194433_R1.free_origin
  exact fun {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c)
      (he : e ∈ freeCandidates S) (hd : isDiag e = true) => by
    obtain ⟨v,hv⟩ := exists_proposes (Finset.mem_filter.mp he).1
    obtain ⟨z,rfl,_,ht,hv,hz⟩ := free_origin inv age prof hv he
    cases t <;> simp_all [nextColor]
    rcases mk_cases v z with h|h <;> simp_all

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opposite_changes_color :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := by
  intro UnitEdge color
  exact fun {e : Edge} (unit : UnitEdge e) (diag : isDiag e = true) => by
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag
    unfold UnitEdge at unit
    unfold oppDiag
    rcases mk_cases (e.1.1,e.2.2) (e.2.1,e.1.2) with h|h <;>
      rw [h] <;> dsimp [color] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem opposite_is_diagonal :
    ∀ {e : Edge} (_diag : isDiag e = true), isDiag (oppDiag e) = true := by
  exact fun {e : Edge} (diag : isDiag e = true) => by
    rw [oppDiag,diag_mk]
    simp only [isDiag,Bool.and_eq_true,bne_iff_ne] at diag ⊢
    exact ⟨diag.1,diag.2.symm⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem free_eq_added :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile
  have raw_unit : ∀ {S : Finset Edge} (_hs : ∀ e ∈ S, UnitEdge e) {e : Edge}
      (_h : e ∈ rawCandidates S), UnitEdge e := @OMA.R_oeis_a194433_R1.raw_unit
  have diag_source_color : ∀ {S old : Finset Edge} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_he : e ∈ freeCandidates S) (_hd : isDiag e = true), color e.1 = c := @OMA.R_oeis_a194433_R1.diag_source_color
  have opposite_changes_color : ∀ {e : Edge} (_unit : UnitEdge e) (_diag : isDiag e = true), color (oppDiag e).1 ≠ color e.1 := @OMA.R_oeis_a194433_R1.opposite_changes_color
  exact fun {S old : Finset Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c) => by
    ext e
    constructor
    · exact fun h => (Finset.mem_filter.mp h).1
    intro he
    refine Finset.mem_filter.mpr ⟨he,?_⟩
    rintro ⟨hd,hcross⟩
    have hu := raw_unit inv.2.2 (Finset.mem_filter.mp he).1
    have hc := diag_source_color inv age prof he hd
    have hc' := diag_source_color inv age prof hcross (opposite_is_diagonal hd)
    exact opposite_changes_color hu hd (hc'.trans hc.symm)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_profile :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
        (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := by
  intro rot turn Closed Canonical UnitEdge Invariants color Proposes AllFreeFresh Profile nextColor
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @OMA.R_oeis_a194433_R1.exists_proposes
  have free_origin : ∀ {S old : Finset Edge} {v : Point} {e : Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c)
      (_prop : Proposes S v e) (_he : e ∈ freeCandidates S), ∃ z, mkEdge v z = e ∧ v ∈ vertices S ∧ isDiag e = !t ∧
        color v = c ∧ color z = nextColor t c := @OMA.R_oeis_a194433_R1.free_origin
  exact fun {S old : Finset Edge} {t : Bool} {c : ℤ}
      (inv : Invariants S) (age : AllFreeFresh S old) (prof : Profile S old t c) => by
    intro p hp q hq
    obtain ⟨e,he,hpq⟩ := (neighbor_iff _ _ _).1 hq
    rcases Finset.mem_union.mp he with he|he
    · exact False.elim (hp ((vertex_iff _ _).2 ⟨q,(neighbor_iff _ _ _).2 ⟨e,he,hpq⟩⟩))
    have hfree := (Finset.mem_filter.mp he).1
    obtain ⟨v,hv⟩ := exists_proposes (added_raw he)
    obtain ⟨z,rfl,hv,ht,_,hz⟩ := free_origin inv age prof hv hfree
    rcases mk_cases v z with hh|hh <;> rw [hh] at hpq <;>
      rcases hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first
      | exact False.elim (hp hv)
      | exact ⟨(congrArg isDiag (mk_swap _ _)).trans ht,hz⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_step :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := by
  intro Proposes AllFreeFresh
  have raw_of_proposes : ∀ {S v e} (_h : Proposes S v e), e ∈ rawCandidates S := @OMA.R_oeis_a194433_R1.raw_of_proposes
  exact fun {S : Finset Edge} (accepted : addedEdges S = freeCandidates S) => by
    intro v e proposal free old
    have inStep : S ⊆ step S := Finset.subset_union_left
    have inclusion : neighbors S v ⊆ neighbors (step S) v := by
      intro u hu
      obtain ⟨f, hf, ends⟩ := (neighbor_iff S v u).1 hu
      exact (neighbor_iff (step S) v u).2 ⟨f, inStep hf, ends⟩
    have positive := Finset.card_pos.mpr ((vertex_iff S v).1 old)
    have eqNeighbors : neighbors S v = neighbors (step S) v :=
      Finset.eq_of_subset_of_card_le inclusion (proposal.1 ▸ positive)
    have earlier : Proposes S v e := by
      unfold Proposes at proposal ⊢
      rwa [eqNeighbors]
    obtain ⟨_, absent, clear⟩ := Finset.mem_filter.mp free
    have wasFree : e ∈ freeCandidates S := by
      exact Finset.mem_filter.mpr ⟨raw_of_proposes earlier, fun h => absent (inStep h),
        fun h => clear ⟨h.1, inStep h.2⟩⟩
    exact absent (Finset.mem_union_right S (accepted.symm ▸ wasFree))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem seed_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    Profile (structureAt 2) (structureAt 1) true 1 := by
  intro color Profile
  exact by
    have check : ∀ v ∈ vertices (structureAt 2) \ vertices (structureAt 1),
        ∀ u ∈ neighbors (structureAt 2) v,
          isDiag (mkEdge v u) = true ∧ color v = 1 := by decide +kernel
    intro v fresh u hu
    have seen := (vertex_iff (structureAt 2) v).2 ⟨u, hu⟩
    exact check v (Finset.mem_sdiff.mpr ⟨seen, fresh⟩) u hu

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_orientation :
    ∀ (n : ℕ), Bool.not (decide (n % 2 = 0)) = decide ((n + 1) % 2 = 0) := by
  exact fun (n : ℕ) => by
    by_cases he : n % 2 = 0
    · have ho : (n + 1) % 2 ≠ 0 := by omega
      simp [he, ho]
    · have ho : (n + 1) % 2 = 0 := by omega
      simp [he, ho]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_color_formula :
    let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
    ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
          ((((n + 2) / 2 : ℕ) : ℤ) % 2) := by
  intro nextColor
  exact fun (n : ℕ) => by
    by_cases he : n % 2 = 0
    · simp only [nextColor, he, decide_true, if_true]
      omega
    · simp only [nextColor, he, decide_false, Bool.false_eq_true, if_false]
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stages_from_two :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
        Profile (structureAt (k + 2)) (structureAt (k + 1))
          (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := by
  intro color Proposes AllFreeFresh Profile
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let nextColor (diag : Bool) (c : ℤ) := if diag then (c+1)%2 else c
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @OMA.R_oeis_a194433_R1.free_eq_added
  have next_profile : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), Profile (step S) S (!t) (nextColor t c) := @OMA.R_oeis_a194433_R1.next_profile
  have fresh_step : ∀ {S : Finset Edge} (_accepted : addedEdges S = freeCandidates S), AllFreeFresh (step S) S := @OMA.R_oeis_a194433_R1.fresh_step
  have seed_profile : Profile (structureAt 2) (structureAt 1) true 1 := @OMA.R_oeis_a194433_R1.seed_profile
  have next_color_formula : ∀ (n : ℕ), nextColor (decide (n % 2 = 0)) ((((n + 1) / 2 : ℕ) : ℤ) % 2) =
        ((((n + 2) / 2 : ℕ) : ℤ) % 2) := @OMA.R_oeis_a194433_R1.next_color_formula
  exact fun (k : ℕ) => by
    induction k with
    | zero =>
      exact ⟨fresh_step (S := structureAt 1) (by decide +kernel), seed_profile⟩
    | succ k ih =>
      have inv := structure_invariants (k + 2)
      have profile := next_profile inv ih.1 ih.2
      rw [next_orientation, next_color_formula] at profile
      exact ⟨fresh_step (free_eq_added inv ih.1 ih.2), profile⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_age :
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := by
  intro Proposes AllFreeFresh
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stages_from_two : ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
      Profile (structureAt (k + 2)) (structureAt (k + 1))
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @OMA.R_oeis_a194433_R1.stages_from_two
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (stages_from_two k).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
          ((((n + 1) / 2 : ℕ) : ℤ) % 2) := by
  intro color Profile
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  have stages_from_two : ∀ (k : ℕ), AllFreeFresh (structureAt (k + 2)) (structureAt (k + 1)) ∧
      Profile (structureAt (k + 2)) (structureAt (k + 1))
        (decide ((k + 2) % 2 = 0)) ((((k + 2 + 1) / 2 : ℕ) : ℤ) % 2) := @OMA.R_oeis_a194433_R1.stages_from_two
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (stages_from_two k).2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem no_same_stage_cross :
    ∀ (n : ℕ), addedEdges (structureAt n) = freeCandidates (structureAt n) := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have free_eq_added : ∀ {S old : Finset Edge} {t : Bool} {c : ℤ}
      (_inv : Invariants S) (_age : AllFreeFresh S old) (_prof : Profile S old t c), addedEdges S = freeCandidates S := @OMA.R_oeis_a194433_R1.free_eq_added
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @OMA.R_oeis_a194433_R1.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @OMA.R_oeis_a194433_R1.stage_profile
  exact fun (n : ℕ) => by
    rcases n with _ | _ | n
    · decide +kernel
    · decide +kernel
    · exact free_eq_added (structure_invariants _) (stage_age _ (by omega)) (stage_profile _ (by omega))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem anchored_mk_injective :
    ∀ (v : Point), Function.Injective (mkEdge v) := by
  exact fun (v : Point) => by
    intro x y h
    rcases mk_cases v x with hx|hx <;> rcases mk_cases v y with hy|hy <;>
      rw [hx,hy] at h <;> simp only [Prod.mk.injEq] at h <;> grind

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem leafBranches_card :
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    ∀ {S : Finset Edge} {v : Point} (_hd : (neighbors S v).card = 1)
        (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), (leafBranches S v).card = 2 := by
  intro leafBranches
  exact fun {S : Finset Edge} {v : Point} (hd : (neighbors S v).card = 1)
      (diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2) => by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hd
    obtain ⟨dx, dy⟩ := diag u (by simp [hu])
    have different : mkEdge v (v.1 + (v.1-u.1),v.2) ≠ mkEdge v (v.1,v.2 + (v.2-u.2)) := by
      intro eq
      have h := congrArg Prod.fst (anchored_mk_injective v eq)
      dsimp only at h
      omega
    simp [leafBranches, hu, branchDirs, sub_ne_zero.mpr dx, sub_ne_zero.mpr dy, different]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem leafBranches_added :
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    ∀ {S : Finset Edge} {v : Point} (_hv : v ∈ vertices S)
        (_hd : (neighbors S v).card = 1) (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), leafBranches S v ⊆ addedEdges S := by
  intro leafBranches
  exact fun {S : Finset Edge} {v : Point} (hv : v ∈ vertices S)
      (hd : (neighbors S v).card = 1) (diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2) => by
    intro e he
    simp only [leafBranches, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at he
    obtain ⟨u,hu,b,hb,rfl⟩ := he
    have raw := (raw_witness _ _).2 ⟨v,hv,hd,u,hu,b,hb,rfl⟩
    obtain ⟨dx,dy⟩ := diag u hu
    have axis : v.1 = v.1 + b.1 ∨ v.2 = v.2 + b.2 := by
      simp [branchDirs, sub_ne_zero.mpr dx, sub_ne_zero.mpr dy] at hb
      rcases hb with rfl|rfl <;> simp
    have fresh : mkEdge v (v.1 + b.1,v.2 + b.2) ∉ S := by
      intro existing
      have next : (v.1 + b.1,v.2 + b.2) ∈ neighbors S v := by
        apply (neighbor_iff _ _ _).2
        refine ⟨_,existing,?_⟩
        rcases mk_cases v (v.1 + b.1,v.2 + b.2) with h|h <;> simp [h]
      exact axis.elim (diag _ next).1 (diag _ next).2
    have axial : isDiag (mkEdge v (v.1+b.1,v.2+b.2)) = false := by
      rw [diag_mk]
      rcases axis with h|h <;> simp [← h]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨raw, fresh, by simp [axial]⟩, by simp [axial]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mem_freshLeaves :
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := by
  intro freshLeaves
  exact fun {S old : Finset Edge} {v : Point} => by
    simp [freshLeaves, and_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem incoming_diagonal :
    ∀ {v u : Point} (_hd : isDiag (mkEdge v u) = true), v.1 ≠ u.1 ∧ v.2 ≠ u.2 := by
  exact fun {v u : Point} (hd : isDiag (mkEdge v u) = true) => by
    rcases mk_cases v u with h|h <;> simpa [h, isDiag, ne_comm] using hd

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem branch_changes_color :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    ∀ {S : Finset Edge} (_unit : ∀ e ∈ S, UnitEdge e)
        {v u b : Point} (_hu : u ∈ neighbors S v) (_hd : isDiag (mkEdge v u) = true)
        (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), color (v.1+b.1,v.2+b.2) ≠ color v := by
  intro UnitEdge color
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @OMA.R_oeis_a194433_R1.unit_neighbor
  exact fun {S : Finset Edge} (unit : ∀ e ∈ S, UnitEdge e)
      {v u b : Point} (hu : u ∈ neighbors S v) (hd : isDiag (mkEdge v u) = true)
      (hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)) => by
    have lim := unit_neighbor unit hu
    obtain ⟨hx,hy⟩ := incoming_diagonal hd
    have dx : v.1-u.1 ≠ 0 := by omega
    have dy : v.2-u.2 ≠ 0 := by omega
    simp [branchDirs,dx,dy] at hb
    rcases hb with rfl|rfl <;> unfold color <;> dsimp <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem branch_witness :
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    ∀ (S : Finset Edge) (v : Point) (e : Edge), e ∈ leafBranches S v ↔ ∃ u ∈ neighbors S v, ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2),
          mkEdge v (v.1+b.1,v.2+b.2) = e := by
  intro leafBranches
  exact fun (S : Finset Edge) (v : Point) (e : Edge) => by
    simp only [leafBranches, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_branches_pairwise_disjoint :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {c : ℤ}
        (_unit : ∀ e ∈ S, UnitEdge e) (_phase : Profile S old true c), ((freshLeaves S old : Finset Point) : Set Point).PairwiseDisjoint (leafBranches S) := by
  intro UnitEdge color Profile leafBranches freshLeaves
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @OMA.R_oeis_a194433_R1.mem_freshLeaves
  have branch_changes_color : ∀ {S : Finset Edge} (_unit : ∀ e ∈ S, UnitEdge e)
      {v u b : Point} (_hu : u ∈ neighbors S v) (_hd : isDiag (mkEdge v u) = true)
      (_hb : b ∈ branchDirs (v.1-u.1,v.2-u.2)), color (v.1+b.1,v.2+b.2) ≠ color v := @OMA.R_oeis_a194433_R1.branch_changes_color
  have branch_witness : ∀ (S : Finset Edge) (v : Point) (e : Edge), e ∈ leafBranches S v ↔ ∃ u ∈ neighbors S v, ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2),
        mkEdge v (v.1+b.1,v.2+b.2) = e := @OMA.R_oeis_a194433_R1.branch_witness
  exact fun {S old : Finset Edge} {c : ℤ}
      (unit : ∀ e ∈ S, UnitEdge e) (phase : Profile S old true c) => by
    intro v hfv w hfw vw
    apply Finset.disjoint_left.mpr
    intro e ev ew
    obtain ⟨u,hu,b,hb,eb⟩ := (branch_witness _ _ _).mp ev
    obtain ⟨t,ht,d,_,ed⟩ := (branch_witness _ _ _).mp ew
    obtain ⟨hd,hvcolor⟩ := phase v (mem_freshLeaves.mp hfv).2.1 u hu
    have hwcolor := (phase w (mem_freshLeaves.mp hfw).2.1 t ht).2
    have flip := branch_changes_color unit hu hd hb
    rcases in_mk_edge (eb.trans ed.symm) with eq|eq
    · exact vw eq.1
    · exact flip (by rw [eq.2, hvcolor, hwcolor])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_eq_fresh_branches :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
      (neighbors S v).biUnion fun u ↦
        (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {c : ℤ}
        (_sources : AllFreeFresh S old) (_phase : Profile S old true c), addedEdges S = (freshLeaves S old).biUnion (leafBranches S) := by
  intro color Proposes AllFreeFresh Profile leafBranches freshLeaves
  have exists_proposes : ∀ {S e} (_h : e ∈ rawCandidates S), ∃ v, Proposes S v e := @OMA.R_oeis_a194433_R1.exists_proposes
  have leafBranches_added : ∀ {S : Finset Edge} {v : Point} (_hv : v ∈ vertices S)
      (_hd : (neighbors S v).card = 1) (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), leafBranches S v ⊆ addedEdges S := @OMA.R_oeis_a194433_R1.leafBranches_added
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @OMA.R_oeis_a194433_R1.mem_freshLeaves
  have branch_witness : ∀ (S : Finset Edge) (v : Point) (e : Edge), e ∈ leafBranches S v ↔ ∃ u ∈ neighbors S v, ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2),
        mkEdge v (v.1+b.1,v.2+b.2) = e := @OMA.R_oeis_a194433_R1.branch_witness
  exact fun {S old : Finset Edge} {c : ℤ}
      (sources : AllFreeFresh S old) (phase : Profile S old true c) => by
    ext e
    constructor
    · intro he
      have hf : e ∈ freeCandidates S := (Finset.mem_filter.mp he).1
      obtain ⟨v,prop⟩ := exists_proposes (added_raw he)
      have hv := sources v e prop hf
      obtain ⟨degree,h⟩ := prop
      have witness := h
      obtain ⟨u,hu,_⟩ := witness
      exact Finset.mem_biUnion.mpr ⟨v,mem_freshLeaves.mpr
        ⟨(vertex_iff _ _).mpr ⟨u,hu⟩,hv,degree⟩,(branch_witness _ _ _).mpr h⟩
    · intro he
      obtain ⟨v,hv,h⟩ := Finset.mem_biUnion.mp he
      obtain ⟨vertex,new,degree⟩ := mem_freshLeaves.mp hv
      exact leafBranches_added vertex degree (fun u hu => incoming_diagonal (phase v new u hu).1) h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem added_card_of_diagonal_profile :
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {S old : Finset Edge} {c : ℤ}
        (_unit : ∀ e ∈ S, UnitEdge e) (_sources : AllFreeFresh S old) (_phase : Profile S old true c), (addedEdges S).card = 2 * (freshLeaves S old).card := by
  intro UnitEdge color Proposes AllFreeFresh Profile freshLeaves
  let leafBranches (S : Finset Edge) (v : Point) : Finset Edge :=
    (neighbors S v).biUnion fun u ↦
      (branchDirs (v.1-u.1,v.2-u.2)).toFinset.image fun b ↦ mkEdge v (v.1+b.1,v.2+b.2)
  have leafBranches_card : ∀ {S : Finset Edge} {v : Point} (_hd : (neighbors S v).card = 1)
      (_diag : ∀ u ∈ neighbors S v, v.1 ≠ u.1 ∧ v.2 ≠ u.2), (leafBranches S v).card = 2 := @OMA.R_oeis_a194433_R1.leafBranches_card
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @OMA.R_oeis_a194433_R1.mem_freshLeaves
  have fresh_branches_pairwise_disjoint : ∀ {S old : Finset Edge} {c : ℤ}
      (_unit : ∀ e ∈ S, UnitEdge e) (_phase : Profile S old true c), ((freshLeaves S old : Finset Point) : Set Point).PairwiseDisjoint (leafBranches S) := @OMA.R_oeis_a194433_R1.fresh_branches_pairwise_disjoint
  have added_eq_fresh_branches : ∀ {S old : Finset Edge} {c : ℤ}
      (_sources : AllFreeFresh S old) (_phase : Profile S old true c), addedEdges S = (freshLeaves S old).biUnion (leafBranches S) := @OMA.R_oeis_a194433_R1.added_eq_fresh_branches
  exact fun {S old : Finset Edge} {c : ℤ}
      (unit : ∀ e ∈ S, UnitEdge e) (sources : AllFreeFresh S old) (phase : Profile S old true c) => by
    rw [added_eq_fresh_branches sources phase, Finset.card_biUnion (fresh_branches_pairwise_disjoint unit phase)]
    calc
      _ = ∑ _v ∈ freshLeaves S old, 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        obtain ⟨_,new,degree⟩ := mem_freshLeaves.mp hv
        exact leafBranches_card degree (fun u hu => incoming_diagonal (phase v new u hu).1)
      _ = _ := by simp [Nat.mul_comm]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem stage_count_of_diagonal_profile :
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
        (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
        (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 2 * (freshLeaves (structureAt n) (structureAt (n-1))).card := by
  intro color Proposes AllFreeFresh Profile freshLeaves
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have added_card_of_diagonal_profile : ∀ {S old : Finset Edge} {c : ℤ}
      (_unit : ∀ e ∈ S, UnitEdge e) (_sources : AllFreeFresh S old) (_phase : Profile S old true c), (addedEdges S).card = 2 * (freshLeaves S old).card := @OMA.R_oeis_a194433_R1.added_card_of_diagonal_profile
  exact fun {n : ℕ} (hn : 2 ≤ n) {c : ℤ}
      (sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (phase : Profile (structureAt n) (structureAt (n-1)) true c) => by
    have ha : a (n+1) = (addedEdges (structureAt n)).card := by
      cases n with
      | zero => omega
      | succ n => rfl
    exact ha.trans (added_card_of_diagonal_profile (structure_invariants n).2.2 sources phase)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_rot :
    let rot (p : Point) : Point := (-p.2, p.1)
    ∀ (n : ℕ) (v : Point), rot v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := by
  intro rot
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @OMA.R_oeis_a194433_R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  exact fun (n : ℕ) (v : Point) => by
    rw [vertex_iff,vertex_iff,neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1]
    exact Finset.image_nonempty

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem vertex_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (n : ℕ) (v : Point), mirror true v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := by
  intro mirror
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @OMA.R_oeis_a194433_R1.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @OMA.R_oeis_a194433_R1.stage_reflection
  exact fun (n : ℕ) (v : Point) => by
    rw [vertex_iff,vertex_iff,neighbors_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 v]
    exact Finset.image_nonempty

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_rot :
    let rot (p : Point) : Point := (-p.2, p.1)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ (n : ℕ) {v : Point}
        (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), rot v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := by
  intro rot freshLeaves
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have rot_inj : Function.Injective rot := @OMA.R_oeis_a194433_R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @OMA.R_oeis_a194433_R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @OMA.R_oeis_a194433_R1.mem_freshLeaves
  have vertex_rot : ∀ (n : ℕ) (v : Point), rot v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := @OMA.R_oeis_a194433_R1.vertex_rot
  exact fun (n : ℕ) {v : Point}
      (hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))) => by
    obtain ⟨hv,old,degree⟩ := mem_freshLeaves.mp hv
    refine mem_freshLeaves.mpr ⟨(vertex_rot n v).mpr hv,fun h => old ((vertex_rot _ v).mp h),?_⟩
    rw [neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1,
      Finset.card_image_of_injective _ rot_inj, degree]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_mirror :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    ∀ (n : ℕ) {v : Point}
        (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), mirror true v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := by
  intro mirror freshLeaves
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @OMA.R_oeis_a194433_R1.mirror_twice
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @OMA.R_oeis_a194433_R1.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @OMA.R_oeis_a194433_R1.stage_reflection
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @OMA.R_oeis_a194433_R1.mem_freshLeaves
  have vertex_mirror : ∀ (n : ℕ) (v : Point), mirror true v ∈ vertices (structureAt n) ↔ v ∈ vertices (structureAt n) := @OMA.R_oeis_a194433_R1.vertex_mirror
  exact fun (n : ℕ) {v : Point}
      (hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))) => by
    obtain ⟨hv,old,degree⟩ := mem_freshLeaves.mp hv
    refine mem_freshLeaves.mpr ⟨(vertex_mirror n v).mpr hv,fun h => old ((vertex_mirror _ v).mp h),?_⟩
    rw [neighbors_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 v,
      Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice true)), degree]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem frontierTips_subset :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (n : ℕ) (_hn : 2 ≤ n), frontierTips n ⊆ freshLeaves (structureAt n) (structureAt (n-1)) := by
  intro rot mirror peak frontPoint freshLeaves frontierTips
  let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
  have tip_neighbors : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n), neighbors (structureAt n) (frontPoint n) = {frontPrev n} := @OMA.R_oeis_a194433_R1.tip_neighbors
  have peak_link : ∀ (n : ℕ) (_hn : 1 ≤ n), mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n := @OMA.R_oeis_a194433_R1.peak_link
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @OMA.R_oeis_a194433_R1.mem_freshLeaves
  have fresh_rot : ∀ (n : ℕ) {v : Point}
      (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), rot v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := @OMA.R_oeis_a194433_R1.fresh_rot
  have fresh_mirror : ∀ (n : ℕ) {v : Point}
      (_hv : v ∈ freshLeaves (structureAt n) (structureAt (n-1))), mirror true v ∈ freshLeaves (structureAt n) (structureAt (n-1)) := @OMA.R_oeis_a194433_R1.fresh_mirror
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    have hg := tip_neighbors (peak_link n (by omega))
    have hv : frontPoint n ∈ freshLeaves (structureAt n) (structureAt (n-1)) := by
      refine mem_freshLeaves.mpr ⟨(vertex_iff _ _).mpr ⟨frontPrev n, by simp [hg]⟩,?_,by simp [hg]⟩
      intro old
      have bound := (vertex_bound old).1
      dsimp [frontPoint] at bound
      omega
    have hw := fresh_mirror n hv
    intro p hp
    simp only [frontierTips, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      repeat first | exact hv | exact hw | apply fresh_rot n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem frontierTips_card :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (n : ℕ) (_hn : 2 ≤ n), (frontierTips n).card = 8 := by
  intro rot mirror peak frontPoint frontierTips
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    simp only [frontierTips,frontPoint,peak,rot,mirror,neg_neg]
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
    rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem sixteen_iff_fresh_tips :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let color (v : Point) : ℤ := (v.1 + v.2) % 2
    let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
      (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
        ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
    let AllFreeFresh (S old : Finset Edge) : Prop :=
      ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
    let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
      ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
        isDiag (mkEdge v u) = diag ∧ color v = c
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
        (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
        (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 16 ↔ freshLeaves (structureAt n) (structureAt (n-1)) = frontierTips n := by
  intro rot mirror peak frontPoint color Proposes AllFreeFresh Profile freshLeaves frontierTips
  have stage_count_of_diagonal_profile : ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
      (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 2 * (freshLeaves (structureAt n) (structureAt (n-1))).card := @OMA.R_oeis_a194433_R1.stage_count_of_diagonal_profile
  have frontierTips_subset : ∀ (n : ℕ) (_hn : 2 ≤ n), frontierTips n ⊆ freshLeaves (structureAt n) (structureAt (n-1)) := @OMA.R_oeis_a194433_R1.frontierTips_subset
  have frontierTips_card : ∀ (n : ℕ) (_hn : 2 ≤ n), (frontierTips n).card = 8 := @OMA.R_oeis_a194433_R1.frontierTips_card
  exact fun {n : ℕ} (hn : 2 ≤ n) {c : ℤ}
      (sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (phase : Profile (structureAt n) (structureAt (n-1)) true c) => by
    have cnt := stage_count_of_diagonal_profile hn sources phase
    have tips := frontierTips_card n hn
    constructor
    · intro eq
      exact (Finset.eq_of_subset_of_card_le (frontierTips_subset n hn) (by omega)).symm
    · intro eq
      rw [eq,tips] at cnt
      exact cnt

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_iff_no_other_tip :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (k : ℕ) (_hk : 1 ≤ k), a (2^k+1) = 16 ↔
          freshLeaves (structureAt (2^k)) (structureAt (2^k-1)) ⊆ frontierTips (2^k) := by
  intro rot mirror peak frontPoint freshLeaves frontierTips
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @OMA.R_oeis_a194433_R1.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @OMA.R_oeis_a194433_R1.stage_profile
  have frontierTips_subset : ∀ (n : ℕ) (_hn : 2 ≤ n), frontierTips n ⊆ freshLeaves (structureAt n) (structureAt (n-1)) := @OMA.R_oeis_a194433_R1.frontierTips_subset
  have sixteen_iff_fresh_tips : ∀ {n : ℕ} (_hn : 2 ≤ n) {c : ℤ}
      (_sources : AllFreeFresh (structureAt n) (structureAt (n-1)))
      (_phase : Profile (structureAt n) (structureAt (n-1)) true c), a (n+1) = 16 ↔ freshLeaves (structureAt n) (structureAt (n-1)) = frontierTips n := @OMA.R_oeis_a194433_R1.sixteen_iff_fresh_tips
  exact fun (k : ℕ) (hk : 1 ≤ k) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hn : 2 ≤ (2:ℕ)^(j+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^j := by positivity
      omega
    have he : (2:ℕ)^(j+1) % 2 = 0 := by simp [pow_succ]
    have phase := stage_profile _ hn
    simp only [he, decide_true] at phase
    rw [sixteen_iff_fresh_tips hn (stage_age _ hn) phase]
    exact ⟨fun eq => eq.le, fun h => Finset.Subset.antisymm h (frontierTips_subset _ hn)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem frontierTips_coordinates :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ (n : ℕ) (x y : ℤ), (x,y) ∈ frontierTips n ↔
          ((x=n ∨ x= -(n:ℤ)) ∧ (y=peak n ∨ y= -peak n)) ∨
          ((y=n ∨ y= -(n:ℤ)) ∧ (x=peak n ∨ x= -peak n)) := by
  intro rot mirror peak frontPoint frontierTips
  exact fun (n : ℕ) (x y : ℤ) => by
    simp only [frontierTips,frontPoint,mirror,rot,neg_neg,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq]
    tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_peak :
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    ∀ {k : ℕ} (_hk : 1 ≤ k), peak (2^k) = (2:ℤ)^(k-1) := by
  intro peak
  exact fun {k : ℕ} (hk : 1 ≤ k) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    simp [peak,pow_succ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_boundary_tip :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    ∀ {k : ℕ} (_hk : 1≤k) (x y : ℤ)
        (_degree : (neighbors (structureAt (2^k)) (x,y)).card=1)
        (_face : x=((2^k:ℕ):ℤ) ∨ x= -((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) ∨ y= -((2^k:ℕ):ℤ)), (x,y) ∈ frontierTips (2^k) := by
  intro rot mirror peak frontPoint frontierTips
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let ColumnLeaf (n : ℕ) (y : ℤ) : Prop :=
    (neighbors (structureAt n) ((n:ℤ),y)).card = 1
  have rot_inj : Function.Injective rot := @OMA.R_oeis_a194433_R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @OMA.R_oeis_a194433_R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have outer_dyadic : ∀ {k : ℕ} (_hk : 1 ≤ k) (y : ℤ), ColumnLeaf (2^k) y ↔ y = -(2:ℤ)^(k-1) ∨ y=(2:ℤ)^(k-1) := @OMA.R_oeis_a194433_R1.outer_dyadic
  have frontierTips_coordinates : ∀ (n : ℕ) (x y : ℤ), (x,y) ∈ frontierTips n ↔
        ((x=n ∨ x= -(n:ℤ)) ∧ (y=peak n ∨ y= -peak n)) ∨
        ((y=n ∨ y= -(n:ℤ)) ∧ (x=peak n ∨ x= -peak n)) := @OMA.R_oeis_a194433_R1.frontierTips_coordinates
  have dyadic_peak : ∀ {k : ℕ} (_hk : 1 ≤ k), peak (2^k) = (2:ℤ)^(k-1) := @OMA.R_oeis_a194433_R1.dyadic_peak
  exact fun {k : ℕ} (hk : 1≤k) (x y : ℤ)
      (degree : (neighbors (structureAt (2^k)) (x,y)).card=1)
      (face : x=((2^k:ℕ):ℤ) ∨ x= -((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) ∨ y= -((2^k:ℕ):ℤ)) => by
    let n : ℕ := 2^k
    let degreeOne (a b : ℤ) := (neighbors (structureAt n) (a,b)).card=1
    have turnOne {a b : ℤ} (h : degreeOne a b) : degreeOne (-b) a := by
      change (neighbors (structureAt n) (rot (a,b))).card=1
      rw [neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1,
        Finset.card_image_of_injective _ rot_inj]
      exact h
    have right {a b : ℤ} (ha : a=(n:ℤ)) (deg : degreeOne a b) :
        b=peak n ∨ b= -peak n := by
      subst a
      have h := (outer_dyadic hk b).mp deg
      rw [← dyadic_peak hk] at h
      exact h.symm
    apply (frontierTips_coordinates n x y).mpr
    have h : degreeOne x y := degree
    rcases face with hx|hx|hy|hy
    · exact Or.inl ⟨Or.inl hx, right hx h⟩
    · have q := right (by omega : -x=(n:ℤ)) (turnOne (turnOne h))
      exact Or.inl ⟨Or.inr hx, by rcases q with q|q <;> omega⟩
    · have h3 := turnOne (turnOne (turnOne h))
      have q := right (by rw [neg_neg]; exact hy : - -y=(n:ℤ)) h3
      exact Or.inr ⟨Or.inl hy, by rcases q with q|q <;> omega⟩
    · exact Or.inr ⟨Or.inr hy, right (by omega : -y=(n:ℤ)) (turnOne h)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem birth_neighbor_iff :
    let obstructed (S : Finset Edge) (e : Edge) : Prop :=
      isDiag e = true ∧ oppDiag e ∈ S
    ∀ {m : ℕ} (_hm : 1 ≤ m) {w : Point} (_absent : w ∉ vertices (structureAt m))
        (u : Point), u ∈ neighbors (structureAt (m+1)) w ↔
        mkEdge w u ∈ rawCandidates (structureAt m) ∧ ¬obstructed (structureAt m) (mkEdge w u) := by
  intro obstructed
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  exact fun {m : ℕ} (hm : 1 ≤ m) {w : Point} (absent : w ∉ vertices (structureAt m))
      (u : Point) => by
    have ne : mkEdge w u ∉ structureAt m := by rw [mk_swap]; exact edge_absent absent
    rw [neighbor_mk (structure_invariants _).2.1, structure_next hm, Finset.mem_union,
      or_iff_right ne, no_same_stage_cross]
    simp [freeCandidates,obstructed,ne]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantHeight_succ :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := by
  intro slantHeight
  exact fun (n : ℕ) => by
    unfold slantHeight
    push_cast
    split <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantHeight_lt_succ :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ), slantHeight n < slantHeight (n + 1) := by
  intro slantHeight
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @OMA.R_oeis_a194433_R1.slantHeight_succ
  exact fun (n : ℕ) => by
    rw [slantHeight_succ]
    split <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem inherited :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ {n : ℕ} {v u : Point} (_below : v.1 + v.2 ≤ slantHeight n), SlantAt (n + 1) v u := by
  intro slantHeight SlantAt
  have slantHeight_lt_succ : ∀ (n : ℕ), slantHeight n < slantHeight (n + 1) := @OMA.R_oeis_a194433_R1.slantHeight_lt_succ
  exact fun {n : ℕ} {v u : Point} (below : v.1 + v.2 ≤ slantHeight n) => by
    have strict := below.trans_lt (slantHeight_lt_succ n)
    exact ⟨strict.le, fun e => (strict.ne e).elim⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem moving :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ {n : ℕ} {v b : Point} (_below : v.1 + v.2 ≤ slantHeight n)
        (_dx : b.1 ≤ 1) (_dy : b.2 ≤ 1) (_axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0), SlantAt (n + 1) (v.1 + b.1, v.2 + b.2) v := by
  intro slantHeight SlantAt
  have slantHeight_succ : ∀ (n : ℕ), slantHeight (n + 1) = slantHeight n + (if n % 2 = 0 then 1 else 2) := @OMA.R_oeis_a194433_R1.slantHeight_succ
  exact fun {n : ℕ} {v b : Point} (below : v.1 + v.2 ≤ slantHeight n)
      (dx : b.1 ≤ 1) (dy : b.2 ≤ 1) (axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0) => by
    unfold SlantAt
    rw [slantHeight_succ]
    by_cases even : n % 2 = 0
    · have odd : (n + 1) % 2 ≠ 0 := by omega
      simp only [even, odd, if_pos, if_false, add_sub_cancel_left]
      rcases axis even with h | h <;> omega
    · have even' : (n + 1) % 2 = 0 := by omega
      simp only [even, even', if_true, if_false, add_sub_cancel_left]
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem even_axes :
    ∀ {n : ℕ} (_positive : 0 < n) (_even : n % 2 = 0)
        {v u b : Point} (_hu : u ∈ neighbors (structureAt n) v)
        (_leaf : (neighbors (structureAt n) v).card = 1)
        (_dir : b ∈ branchDirs (v.1-u.1, v.2-u.2))
        (_added : mkEdge v (v.1+b.1, v.2+b.2) ∈ addedEdges (structureAt n)), b.1 = 0 ∨ b.2 = 0 := by
  let color (v : Point) : ℤ := (v.1 + v.2) % 2
  let Proposes (S : Finset Edge) (v : Point) (e : Edge) : Prop :=
    (neighbors S v).card = 1 ∧ ∃ u ∈ neighbors S v,
      ∃ b ∈ branchDirs (v.1-u.1,v.2-u.2), mkEdge v (v.1+b.1,v.2+b.2) = e
  let AllFreeFresh (S old : Finset Edge) : Prop :=
    ∀ v e, Proposes S v e → e ∈ freeCandidates S → v ∉ vertices old
  let Profile (S old : Finset Edge) (diag : Bool) (c : ℤ) : Prop :=
    ∀ v, v ∉ vertices old → ∀ u ∈ neighbors S v,
      isDiag (mkEdge v u) = diag ∧ color v = c
  have stage_age : ∀ (n : ℕ) (_hn : 2 ≤ n), AllFreeFresh (structureAt n) (structureAt (n - 1)) := @OMA.R_oeis_a194433_R1.stage_age
  have stage_profile : ∀ (n : ℕ) (_hn : 2 ≤ n), Profile (structureAt n) (structureAt (n - 1)) (decide (n % 2 = 0))
        ((((n + 1) / 2 : ℕ) : ℤ) % 2) := @OMA.R_oeis_a194433_R1.stage_profile
  exact fun {n : ℕ} (positive : 0 < n) (even : n % 2 = 0)
      {v u b : Point} (hu : u ∈ neighbors (structureAt n) v)
      (leaf : (neighbors (structureAt n) v).card = 1)
      (dir : b ∈ branchDirs (v.1-u.1, v.2-u.2))
      (added : mkEdge v (v.1+b.1, v.2+b.2) ∈ addedEdges (structureAt n)) => by
    have hn : 2 ≤ n := by omega
    have fresh := stage_age n hn v _ ⟨leaf, u, hu, b, dir, rfl⟩ (Finset.mem_filter.mp added).1
    have orientation := (stage_profile n hn v fresh u hu).1
    rw [diag_mk] at orientation
    simp only [even, decide_true, Bool.and_eq_true, bne_iff_ne] at orientation
    have nx : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr orientation.1
    have ny : v.2 - u.2 ≠ 0 := sub_ne_zero.mpr orientation.2
    simp [branchDirs, nx, ny] at dir
    rcases dir with rfl | rfl <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_at :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let SlantAt (n : ℕ) (v u : Point) : Prop :=
      v.1 + v.2 ≤ slantHeight n ∧
        (v.1 + v.2 = slantHeight n →
          if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
          else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
    ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := by
  intro slantHeight SlantAt
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have unit_neighbor : ∀ {S : Finset Edge} (_h : ∀ e ∈ S, UnitEdge e)
      {v u : Point} (_hv : u ∈ neighbors S v), -1 ≤ v.1-u.1 ∧ v.1-u.1 ≤ 1 ∧ -1 ≤ v.2-u.2 ∧ v.2-u.2 ≤ 1 := @OMA.R_oeis_a194433_R1.unit_neighbor
  have inherited : ∀ {n : ℕ} {v u : Point} (_below : v.1 + v.2 ≤ slantHeight n), SlantAt (n + 1) v u := @OMA.R_oeis_a194433_R1.inherited
  have moving : ∀ {n : ℕ} {v b : Point} (_below : v.1 + v.2 ≤ slantHeight n)
      (_dx : b.1 ≤ 1) (_dy : b.2 ≤ 1) (_axis : n % 2 = 0 → b.1 = 0 ∨ b.2 = 0), SlantAt (n + 1) (v.1 + b.1, v.2 + b.2) v := @OMA.R_oeis_a194433_R1.moving
  exact fun (n : ℕ) => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · simp [structureAt, neighbors]
      rcases n with _ | n
      · intro v u hu
        obtain ⟨e, he, ends⟩ := (neighbor_iff _ _ _).1 hu
        simp only [structureAt, initialCross, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold SlantAt slantHeight <;> decide
      · let t := n + 1
        have old := ih t (by dsimp [t]; omega)
        intro p q hp
        obtain ⟨e, he, ends⟩ := (neighbor_iff _ _ _).1 hp
        change e ∈ structureAt t ∪ addedEdges (structureAt t) at he
        rcases Finset.mem_union.mp he with he | he
        · exact inherited (old p q ((neighbor_iff _ _ _).2 ⟨e, he, ends⟩)).1
        · obtain ⟨v, _, leaf, u, hu, b, dir, rfl⟩ := (raw_witness _ _).1 (added_raw he)
          have start := (old v u hu).1
          have bd := direction_bounds (unit_neighbor (structure_invariants t).2.2 hu) dir
          let z : Point := (v.1+b.1, v.2+b.2)
          have hz : SlantAt (t+1) z v :=
            moving start bd.2.1 bd.2.2.2 (fun even => even_axes (by dsimp [t]; omega) even hu leaf dir he)
          have hv : SlantAt (t+1) v z := inherited start
          rcases mk_cases v z with eq | eq <;>
            change (mkEdge v z).1 = p ∧ (mkEdge v z).2 = q ∨ (mkEdge v z).1 = q ∧ (mkEdge v z).2 = p at ends <;>
            rw [eq] at ends <;> rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact hz | exact hv

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_vertex_bound :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := by
  intro slantHeight
  let SlantAt (n : ℕ) (v u : Point) : Prop :=
    v.1 + v.2 ≤ slantHeight n ∧
      (v.1 + v.2 = slantHeight n →
        if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @OMA.R_oeis_a194433_R1.slant_at
  exact fun {n : ℕ} {v : Point} (hv : v ∈ vertices (structureAt n)) => by
    obtain ⟨u, hu⟩ := (vertex_iff _ _).1 hv
    exact (slant_at n v u hu).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_neighbor_shape :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ {n : ℕ} {v u : Point}
        (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := by
  intro slantHeight
  let SlantAt (n : ℕ) (v u : Point) : Prop :=
    v.1 + v.2 ≤ slantHeight n ∧
      (v.1 + v.2 = slantHeight n →
        if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
        else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1))
  have slant_at : ∀ (n : ℕ), ∀ v u, u ∈ neighbors (structureAt n) v → SlantAt n v u := @OMA.R_oeis_a194433_R1.slant_at
  exact fun {n : ℕ} {v u : Point}
      (hu : u ∈ neighbors (structureAt n) v) (hv : v.1 + v.2 = slantHeight n) => (slant_at n v u hu).2 hv

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_point_sum :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := by
  intro slantPoint slantHeight
  exact fun (n : ℕ) (i : ℤ) => by
    simp only [slantPoint,slantHeight]
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem next_absent :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := by
  intro slantPoint
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @OMA.R_oeis_a194433_R1.slant_vertex_bound
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @OMA.R_oeis_a194433_R1.slant_point_sum
  exact fun (n : ℕ) (j : ℤ) => by
    intro hp
    have hh := slant_vertex_bound hp
    rw [slant_point_sum] at hh
    dsimp [slantHeight] at hh
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem outward_step :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    ∀ {n : ℕ} {i j : ℤ} {u : Point}
        (_hu : u ∈ neighbors (structureAt n) (slantPoint n i))
        (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), ((slantPoint (n+1) j).1-(slantPoint n i).1,(slantPoint (n+1) j).2-(slantPoint n i).2)
          ∈ branchDirs ((slantPoint n i).1-u.1,(slantPoint n i).2-u.2) := by
  intro slantPoint
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_neighbor_shape : ∀ {n : ℕ} {v u : Point}
      (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @OMA.R_oeis_a194433_R1.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @OMA.R_oeis_a194433_R1.slant_point_sum
  exact fun {n : ℕ} {i j : ℤ} {u : Point}
      (hu : u ∈ neighbors (structureAt n) (slantPoint n i))
      (hij : if n%2=0 then j=i ∨ j=i+1 else j=i) => by
    have h := slant_neighbor_shape hu (slant_point_sum n i)
    by_cases ev : n%2=0
    · simp only [ev,if_true] at h hij
      rw [h.1,h.2]
      simp only [branchDirs,one_ne_zero,if_false,List.mem_cons,List.not_mem_nil,or_false,
        Prod.mk.injEq,slantPoint,Nat.cast_add,Nat.cast_one]
      omega
    · simp only [ev,if_false] at h hij
      rcases h with h|h <;> rw [h.1,h.2] <;>
        simp only [branchDirs,one_ne_zero,if_false,if_true,List.mem_cons,List.not_mem_nil,or_false,
          Prod.mk.injEq,slantPoint,Nat.cast_add,Nat.cast_one] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_added :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ {n : ℕ} {i j : ℤ} (_leaf : SlantLeaf n i)
        (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), mkEdge (slantPoint n i) (slantPoint (n+1) j) ∈ addedEdges (structureAt n) := by
  intro slantPoint SlantLeaf
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @OMA.R_oeis_a194433_R1.slant_vertex_bound
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @OMA.R_oeis_a194433_R1.next_absent
  have outward_step : ∀ {n : ℕ} {i j : ℤ} {u : Point}
      (_hu : u ∈ neighbors (structureAt n) (slantPoint n i))
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), ((slantPoint (n+1) j).1-(slantPoint n i).1,(slantPoint (n+1) j).2-(slantPoint n i).2)
        ∈ branchDirs ((slantPoint n i).1-u.1,(slantPoint n i).2-u.2) := @OMA.R_oeis_a194433_R1.outward_step
  exact fun {n : ℕ} {i j : ℤ} (leaf : SlantLeaf n i)
      (hij : if n%2=0 then j=i ∨ j=i+1 else j=i) => by
    obtain ⟨u, unique⟩ := Finset.card_eq_one.mp leaf
    have hu : u ∈ neighbors (structureAt n) (slantPoint n i) := by simp [unique]
    let s := slantPoint n i
    let t := slantPoint (n+1) j
    have hs : s ∈ vertices (structureAt n) := (vertex_iff _ _).2 ⟨u,hu⟩
    have hraw : mkEdge s t ∈ rawCandidates (structureAt n) := by
      refine (raw_witness _ _).2 ⟨s,hs,leaf,u,hu,_,outward_step hu hij,?_⟩
      simp [s,t]
    rw [no_same_stage_cross]
    refine Finset.mem_filter.mpr ⟨hraw,edge_absent (next_absent n j),?_⟩
    rintro ⟨hd,hx⟩
    change oppDiag (mkEdge s t) ∈ _ at hx
    rw [opp_mk] at hx
    apply edge_absent (p := (s.1,t.2)) (q := (t.1,s.2)) _ hx
    intro hv
    have bound := slant_vertex_bound hv
    simp only [diag_mk,Bool.and_eq_true,bne_iff_ne] at hd
    dsimp [s,t,slantPoint,slantHeight] at hd bound
    split at hij <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_neighbors :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ {n : ℕ} (_hn : 1 ≤ n) (j : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔
          ∃ i : ℤ, v=slantPoint n i ∧ SlantLeaf n i ∧
            (if n%2=0 then j=i ∨ j=i+1 else j=i) := by
  intro slantPoint SlantLeaf
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  have neighbor_mk : ∀ {S : Finset Edge} (_canon : ∀ e ∈ S, Canonical e) (v u : Point), u ∈ neighbors S v ↔ mkEdge v u ∈ S := @OMA.R_oeis_a194433_R1.neighbor_mk
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have slant_neighbor_shape : ∀ {n : ℕ} {v u : Point}
      (_hu : u ∈ neighbors (structureAt n) v) (_hv : v.1 + v.2 = slantHeight n), if n % 2 = 0 then v.1 - u.1 = 1 ∧ v.2 - u.2 = 1
      else (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) := @OMA.R_oeis_a194433_R1.slant_neighbor_shape
  have slant_point_sum : ∀ (n : ℕ) (i : ℤ), (slantPoint n i).1 + (slantPoint n i).2 = slantHeight n := @OMA.R_oeis_a194433_R1.slant_point_sum
  have next_absent : ∀ (n : ℕ) (j : ℤ), slantPoint (n+1) j ∉ vertices (structureAt n) := @OMA.R_oeis_a194433_R1.next_absent
  have slant_added : ∀ {n : ℕ} {i j : ℤ} (_leaf : SlantLeaf n i)
      (_hij : if n%2=0 then j=i ∨ j=i+1 else j=i), mkEdge (slantPoint n i) (slantPoint (n+1) j) ∈ addedEdges (structureAt n) := @OMA.R_oeis_a194433_R1.slant_added
  exact fun {n : ℕ} (hn : 1 ≤ n) (j : ℤ) (v : Point) => by
    constructor
    · intro hv
      have shape := slant_neighbor_shape hv (slant_point_sum (n+1) j)
      let i := v.1-(n:ℤ)/2
      have pos : v = slantPoint n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i) := by
        dsimp [slantPoint] at shape
        dsimp [i,slantPoint]
        simp only [Prod.ext_iff]
        split at shape <;> split <;> omega
      refine ⟨i,pos.1,?_,pos.2⟩
      have he := (neighbor_mk (structure_invariants _).2.1 _ _).1 hv
      rw [mk_swap, structure_next hn] at he
      rcases Finset.mem_union.mp he with ho|ha
      · exact False.elim (edge_absent (next_absent n j) ho)
      obtain ⟨w,hw,hdeg,u,hu,b,hb,eq⟩ := (raw_witness _ _).1 (added_raw ha)
      rcases in_mk_edge eq with ⟨h,_⟩|⟨h,_⟩
      · simpa [SlantLeaf,h,pos.1] using hdeg
      · exact False.elim (next_absent n j (h ▸ hw))
    · rintro ⟨i,rfl,hl,hij⟩
      apply (neighbor_mk (structure_invariants _).2.1 _ _).2
      rw [mk_swap,structure_next hn]
      exact Finset.mem_union_right _ (slant_added hl hij)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantLeaf_next :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ {n : ℕ} (_law : SlantNeighborLaw n) (j : ℤ), SlantLeaf (n+1) j ↔
          (if n%2=0 then Xor (SlantLeaf n (j-1)) (SlantLeaf n j) else SlantLeaf n j) := by
  intro slantPoint SlantLeaf SlantNeighborLaw
  exact fun {n : ℕ} (law : SlantNeighborLaw n) (j : ℤ) => by
    classical
    let N := neighbors (structureAt (n+1)) (slantPoint (n+1) j)
    change N.card = 1 ↔ _
    by_cases he : n%2=0
    · rw [if_pos he]
      let a := slantPoint n (j-1)
      let b := slantPoint n j
      have distinct : a ≠ b := by
        intro h
        have eq := congrArg Prod.snd h
        dsimp [a,b,slantPoint] at eq
        omega
      have mem (v : Point) : v ∈ N ↔
          (v = a ∧ SlantLeaf n (j-1)) ∨ (v = b ∧ SlantLeaf n j) := by
        rw [show (v ∈ N) ↔ _ from law j v]
        simp only [he, if_true]
        constructor
        · rintro ⟨i,rfl,l,h|h⟩
          · subst j
            exact Or.inr ⟨rfl,l⟩
          · have eq : i=j-1 := by omega
            exact Or.inl ⟨by rw [eq],eq ▸ l⟩
        · rintro (⟨rfl,l⟩|⟨rfl,l⟩)
          · exact ⟨j-1,rfl,l,Or.inr (by omega)⟩
          · exact ⟨j,rfl,l,Or.inl rfl⟩
      have e : N = (if SlantLeaf n (j-1) then {a} else ∅) ∪ (if SlantLeaf n j then {b} else ∅) := by
        ext v
        by_cases l : SlantLeaf n (j-1) <;> by_cases r : SlantLeaf n j <;> simp [mem,l,r]
      rw [e]
      by_cases l : SlantLeaf n (j-1) <;> by_cases r : SlantLeaf n j <;> simp [Xor,l,r,distinct]
    · rw [if_neg he]
      have mem (v : Point) : v ∈ N ↔ v = slantPoint n j ∧ SlantLeaf n j := by
        rw [show (v ∈ N) ↔ _ from law j v]
        simp [he]
      by_cases l : SlantLeaf n j
      · have e : N = {slantPoint n j} := by ext v; simp [mem,l]
        simp [e,l]
      · have e : N = ∅ := by ext v; simp [mem,l]
        simp [e,l]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantLeaf_one :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ (i : ℤ), SlantLeaf 1 i ↔ i=0 ∨ i=1 := by
  intro slantPoint SlantLeaf
  exact fun (i : ℤ) => by
    have vertices_one : vertices (structureAt 1) =
        {((0,0) : Point), (1,0), (-1,0), (0,1), (0,-1)} := by decide +kernel
    constructor
    · intro h
      have leaf : (neighbors (structureAt 1) (slantPoint 1 i)).card = 1 := h
      have seen : (neighbors (structureAt 1) (slantPoint 1 i)).Nonempty := Finset.card_pos.mp (by omega)
      have mem := (vertex_iff _ _).mpr seen
      rw [vertices_one] at mem
      simp [slantPoint] at mem
      omega
    · rintro (rfl|rfl) <;> unfold SlantLeaf <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantLeaf_iff_bit :
    let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ i : ℤ, SlantLeaf n i ↔ bit ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ)) ≠ 0 := by
  intro bit slantPoint SlantLeaf SlantNeighborLaw
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @OMA.R_oeis_a194433_R1.bit_at_power
  have bit_succ_ne_zero : ∀ (t : ℕ) (y : ℤ), bit (t+1) y ≠ 0 ↔
        (bit t (y-1) ≠ 0 ∧ bit t (y+1) = 0) ∨ (bit t (y-1) = 0 ∧ bit t (y+1) ≠ 0) := @OMA.R_oeis_a194433_R1.bit_succ_ne_zero
  have slantLeaf_next : ∀ {n : ℕ} (_law : SlantNeighborLaw n) (j : ℤ), SlantLeaf (n+1) j ↔
        (if n%2=0 then Xor (SlantLeaf n (j-1)) (SlantLeaf n j) else SlantLeaf n j) := @OMA.R_oeis_a194433_R1.slantLeaf_next
  have slantLeaf_one : ∀ (i : ℤ), SlantLeaf 1 i ↔ i=0 ∨ i=1 := @OMA.R_oeis_a194433_R1.slantLeaf_one
  exact fun (laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (hn : 1 ≤ n) => by
    induction n,hn using Nat.le_induction with
    | base =>
      intro i
      have row := bit_at_power 0 (2*i-1)
      simp only [pow_zero] at row
      change SlantLeaf 1 i ↔ bit 1 (2*i-1) ≠ 0
      rw [slantLeaf_one,row]
      split_ifs <;> simp <;> omega
    | succ n hn ih =>
      intro i
      rw [slantLeaf_next (laws n hn)]
      by_cases he : n%2=0
      · rw [if_pos he,show (n+1+1)/2=(n+1)/2+1 by omega, bit_succ_ne_zero]
        simp only [Nat.cast_add, Nat.cast_one]
        have plus : 2*i-((((n+1)/2:ℕ):ℤ)+1)-1 = 2*(i-1)-(((n+1)/2:ℕ):ℤ) := by ring
        have minus : 2*i-((((n+1)/2:ℕ):ℤ)+1)+1 = 2*i-(((n+1)/2:ℕ):ℤ) := by ring
        rw [plus,minus]
        simp only [Xor,ih,not_not]
        tauto
      · rw [if_neg he,show (n+1+1)/2=(n+1)/2 by omega,ih]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slantLeaf_dyadic :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
      v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
        v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
    ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := by
  intro slantPoint SlantLeaf SlantNeighborLaw
  let bit : ℕ → ℤ → ZMod 2 := Nat.rec (fun y => if y=0 then 1 else 0) (fun _ f y => f (y-1)+f (y+1))
  have bit_at_power : ∀ (j : ℕ) (y : ℤ), bit (2^j) y = if y= -(2:ℤ)^j ∨ y=(2:ℤ)^j then 1 else 0 := @OMA.R_oeis_a194433_R1.bit_at_power
  have slantLeaf_iff_bit : ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {n : ℕ} (_hn : 1 ≤ n), ∀ i : ℤ, SlantLeaf n i ↔ bit ((n+1)/2) (2*i-(((n+1)/2:ℕ):ℤ)) ≠ 0 := @OMA.R_oeis_a194433_R1.slantLeaf_iff_bit
  exact fun (laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {k : ℕ} (hk : 1 ≤ k) (i : ℤ) => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have pos : 1 ≤ (2:ℕ)^(j+1) := Nat.one_le_pow _ _ (by decide)
    have time : ((2:ℕ)^(j+1)+1)/2 = 2^j := by rw [pow_succ]; omega
    rw [slantLeaf_iff_bit laws pos, time, bit_at_power]
    push_cast
    change (if 2*i-(2:ℤ)^j = -(2:ℤ)^j ∨ 2*i-(2:ℤ)^j = (2:ℤ)^j then (1:ZMod 2) else 0) ≠ 0 ↔ _
    split_ifs <;> simp <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem slant_face_dyadic :
    let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
    let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
      (neighbors (structureAt n) (slantPoint n i)).card = 1
    ∀ {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := by
  intro slantPoint SlantLeaf
  let SlantNeighborLaw (n : ℕ) : Prop := ∀ (j : ℤ) (v : Point),
    v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔ ∃ i : ℤ,
      v = slantPoint n i ∧ SlantLeaf n i ∧ (if n%2=0 then j=i ∨ j=i+1 else j=i)
  have slant_neighbors : ∀ {n : ℕ} (_hn : 1 ≤ n) (j : ℤ) (v : Point), v ∈ neighbors (structureAt (n+1)) (slantPoint (n+1) j) ↔
        ∃ i : ℤ, v=slantPoint n i ∧ SlantLeaf n i ∧
          (if n%2=0 then j=i ∨ j=i+1 else j=i) := @OMA.R_oeis_a194433_R1.slant_neighbors
  have slantLeaf_dyadic : ∀ (_laws : ∀ n, 1 ≤ n → SlantNeighborLaw n) {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := @OMA.R_oeis_a194433_R1.slantLeaf_dyadic
  exact fun {k : ℕ} (hk : 1 ≤ k) (i : ℤ) => slantLeaf_dyadic (fun _ hn => slant_neighbors hn) hk i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mirror_degree :
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    ∀ (n : ℕ) (b : Bool) (p : Point), (neighbors (structureAt n) (mirror b p)).card = (neighbors (structureAt n) p).card := by
  intro mirror
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have mirror_twice : ∀ (b : Bool) (p : Point), mirror b (mirror b p) = p := @OMA.R_oeis_a194433_R1.mirror_twice
  have neighbors_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e) (v : Point), neighbors S (mirror b v) = (neighbors S v).image (mirror b) := @OMA.R_oeis_a194433_R1.neighbors_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @OMA.R_oeis_a194433_R1.stage_reflection
  exact fun (n : ℕ) (b : Bool) (p : Point) => by
    rw [neighbors_mirror (stage_reflection b n) (structure_invariants n).2.1,
      Finset.card_image_of_injective _ (Function.LeftInverse.injective (mirror_twice b))]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem abs_degree :
    ∀ (n : ℕ) (x y : ℤ), (neighbors (structureAt n) (|x|,|y|)).card = (neighbors (structureAt n) (x,y)).card := by
  let mirror : Bool → Point → Point := fun
    | true, p => (p.1,-p.2)
    | false, p => (-p.1,p.2)
  have mirror_degree : ∀ (n : ℕ) (b : Bool) (p : Point), (neighbors (structureAt n) (mirror b p)).card = (neighbors (structureAt n) p).card := @OMA.R_oeis_a194433_R1.mirror_degree
  exact fun (n : ℕ) (x y : ℤ) => by
    have left : (neighbors (structureAt n) (|x|,y)).card = (neighbors (structureAt n) (x,y)).card := by
      by_cases h : 0 ≤ x
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (by omega : x < 0)]
        exact mirror_degree n false (x,y)
    rw [←left]
    by_cases h : 0 ≤ y
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (by omega : y < 0)]
      exact mirror_degree n true (|x|,y)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem seen_of_degree :
    ∀ {n : ℕ} {v : Point} (_h : (neighbors (structureAt n) v).card = 1), v ∈ vertices (structureAt n) := by
  exact fun {n : ℕ} {v : Point} (h : (neighbors (structureAt n) v).card = 1) => (vertex_iff _ _).mpr (Finset.card_pos.mp (by omega))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_slant_to_square :
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    ∀ {k : ℕ} (_hk : 1 ≤ k) (x y : ℤ)
        (_degree : (neighbors (structureAt (2^k)) (x,y)).card = 1)
        (_face : x+y=slantHeight (2^k)), x=((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) := by
  intro slantHeight
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  let slantPoint (n : ℕ) (i : ℤ) : Point := (i+(n:ℤ)/2, (n:ℤ)-i)
  let SlantLeaf (n : ℕ) (i : ℤ) : Prop :=
    (neighbors (structureAt n) (slantPoint n i)).card = 1
  have slant_face_dyadic : ∀ {k : ℕ} (_hk : 1 ≤ k) (i : ℤ), SlantLeaf (2^k) i ↔ i=0 ∨ i=(2:ℤ)^(k-1) := @OMA.R_oeis_a194433_R1.slant_face_dyadic
  exact fun {k : ℕ} (hk : 1 ≤ k) (x y : ℤ)
      (degree : (neighbors (structureAt (2^k)) (x,y)).card = 1)
      (face : x+y=slantHeight (2^k)) => by
    let n : ℕ := 2^k
    let i := (n:ℤ)-y
    have coordinates : slantPoint n i = (x,y) := by
      apply Prod.ext <;> dsimp [slantPoint,i,n,slantHeight] at * <;> omega
    have h : SlantLeaf n i := by
      unfold SlantLeaf
      simpa only [coordinates] using degree
    have half : peak n = (2:ℤ)^(k-1) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [n,peak,pow_succ]
    obtain hz|hh := (slant_face_dyadic hk i).mp h
    · right
      change (n:ℤ)-y=0 at hz
      change y=(n:ℤ)
      omega
    · rw [←half] at hh
      have he : x+y=slantHeight n := face
      dsimp [i,peak,slantHeight] at hh he
      have even : (n:ℤ)%2 = 0 := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp [n,pow_succ]
      left
      change x=(n:ℤ)
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem fresh_interior_iff_not_tip :
    let rot (p : Point) : Point := (-p.2, p.1)
    let mirror : Bool → Point → Point := fun
      | true, p => (p.1,-p.2)
      | false, p => (-p.1,p.2)
    let peak (n : ℕ) : ℤ := (n:ℤ)/2
    let frontPoint (n : ℕ) : Point := (n,peak n)
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let frontierTips (n : ℕ) : Finset Point :=
      let v := frontPoint n
      let w := mirror true v
      {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let StrictOctagon (n : ℕ) (p : Point) : Prop :=
      |p.1| < (n:ℤ) ∧ |p.2| < (n:ℤ) ∧ |p.1|+|p.2| < slantHeight n
    ∀ {k : ℕ} (_hk : 1 ≤ k) {v : Point}
        (_hv : v ∈ freshLeaves (structureAt (2^k)) (structureAt (2^k-1))), StrictOctagon (2^k) v ↔ v ∉ frontierTips (2^k) := by
  intro rot mirror peak frontPoint freshLeaves frontierTips slantHeight StrictOctagon
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have rot_inj : Function.Injective rot := @OMA.R_oeis_a194433_R1.rot_inj
  have neighbors_turn : ∀ {S : Finset Edge} (_hc : Closed S) (_canon : ∀ e ∈ S, Canonical e)
      (v : Point), neighbors S (rot v) = (neighbors S v).image rot := @OMA.R_oeis_a194433_R1.neighbors_turn
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @OMA.R_oeis_a194433_R1.structure_invariants
  have vertex_bound : ∀ {p : Point} {n : ℕ} (_hp : p ∈ vertices (structureAt n)), p.1 ≤ n ∧ (p.1=n → p.2 ≤ peak n ∧ p.2%2=peak n%2) := @OMA.R_oeis_a194433_R1.vertex_bound
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @OMA.R_oeis_a194433_R1.mem_freshLeaves
  have dyadic_boundary_tip : ∀ {k : ℕ} (_hk : 1≤k) (x y : ℤ)
      (_degree : (neighbors (structureAt (2^k)) (x,y)).card=1)
      (_face : x=((2^k:ℕ):ℤ) ∨ x= -((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) ∨ y= -((2^k:ℕ):ℤ)), (x,y) ∈ frontierTips (2^k) := @OMA.R_oeis_a194433_R1.dyadic_boundary_tip
  have slant_vertex_bound : ∀ {n : ℕ} {v : Point} (_hv : v ∈ vertices (structureAt n)), v.1 + v.2 ≤ slantHeight n := @OMA.R_oeis_a194433_R1.slant_vertex_bound
  have dyadic_slant_to_square : ∀ {k : ℕ} (_hk : 1 ≤ k) (x y : ℤ)
      (_degree : (neighbors (structureAt (2^k)) (x,y)).card = 1)
      (_face : x+y=slantHeight (2^k)), x=((2^k:ℕ):ℤ) ∨ y=((2^k:ℕ):ℤ) := @OMA.R_oeis_a194433_R1.dyadic_slant_to_square
  exact fun {k : ℕ} (hk : 1 ≤ k) {v : Point}
      (hv : v ∈ freshLeaves (structureAt (2^k)) (structureAt (2^k-1))) => by
    obtain ⟨x,y⟩ := v
    let n : ℕ := 2^k
    have degree : (neighbors (structureAt n) (x,y)).card = 1 := (mem_freshLeaves.mp hv).2.2
    have degAbs : (neighbors (structureAt n) (|x|,|y|)).card = 1 := (abs_degree n x y).trans degree
    have rotDeg : (neighbors (structureAt n) (-y,x)).card = 1 := by
      change (neighbors (structureAt n) (rot (x,y))).card = 1
      rw [neighbors_turn (structure_invariants n).1 (structure_invariants n).2.1,
        Finset.card_image_of_injective _ rot_inj,degree]
    have rotAbs := (abs_degree n (-y) x).trans rotDeg
    rw [abs_neg] at rotAbs
    have bx : |x| ≤ (n:ℤ) := (vertex_bound (seen_of_degree degAbs)).1
    have by' : |y| ≤ (n:ℤ) := (vertex_bound (seen_of_degree rotAbs)).1
    have bsum : |x| + |y| ≤ slantHeight n := slant_vertex_bound (seen_of_degree degAbs)
    change (|x| < (n:ℤ) ∧ |y| < (n:ℤ) ∧ |x|+|y| < slantHeight n) ↔ (x,y) ∉ frontierTips n
    constructor
    · intro h tip
      simp only [frontierTips,frontPoint,mirror,rot,neg_neg,Finset.mem_insert,Finset.mem_singleton,
        Prod.mk.injEq] at tip
      have hx := (abs_lt.mp h.1)
      have hy := (abs_lt.mp h.2.1)
      rcases tip with h|h|h|h|h|h|h|h <;> omega
    · intro away
      have off : ¬ (|x|=(n:ℤ) ∨ |y|=(n:ℤ)) := by
        intro he
        apply away
        apply dyadic_boundary_tip hk x y degree
        rcases he with h|h
        · by_cases hx : 0 ≤ x <;> simp [abs_of_nonneg, abs_of_neg, hx, show x < 0 ↔ ¬0 ≤ x by omega] at h <;> omega
        · by_cases hy : 0 ≤ y <;> simp [abs_of_nonneg, abs_of_neg, hy, show y < 0 ↔ ¬0 ≤ y by omega] at h <;> omega
      refine ⟨by omega, by omega, ?_⟩
      exact lt_of_le_of_ne bsum (fun e => off (dyadic_slant_to_square hk _ _ degAbs e))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem octagon_tests_iff_no_fresh_leaf :
    let freshLeaves (S old : Finset Edge) : Finset Point :=
      ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
    let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
    let StrictOctagon (n : ℕ) (p : Point) : Prop :=
      |p.1| < (n:ℤ) ∧ |p.2| < (n:ℤ) ∧ |p.1|+|p.2| < slantHeight n
    H1 ∧ H2 ↔
        ∀ k : ℕ, 1 ≤ k → ∀ w ∈ freshLeaves (structureAt (2^k)) (structureAt (2^k-1)),
          ¬StrictOctagon (2^k) w := by
  intro freshLeaves slantHeight StrictOctagon
  let obstructed (S : Finset Edge) (e : Edge) : Prop :=
    isDiag e = true ∧ oppDiag e ∈ S
  have mem_freshLeaves : ∀ {S old : Finset Edge} {v : Point}, v ∈ freshLeaves S old ↔ v ∈ vertices S ∧ v ∉ vertices old ∧ (neighbors S v).card = 1 := @OMA.R_oeis_a194433_R1.mem_freshLeaves
  have birth_neighbor_iff : ∀ {m : ℕ} (_hm : 1 ≤ m) {w : Point} (_absent : w ∉ vertices (structureAt m))
      (u : Point), u ∈ neighbors (structureAt (m+1)) w ↔
      mkEdge w u ∈ rawCandidates (structureAt m) ∧ ¬obstructed (structureAt m) (mkEdge w u) := @OMA.R_oeis_a194433_R1.birth_neighbor_iff
  exact by
    have bound {k : ℕ} (hk : 1 ≤ k) : 2 ≤ (2:ℕ)^k := by
      calc 2 = 2^(1:ℕ) := by decide
           _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    have law {k : ℕ} (hk : 1 ≤ k) {w : Point} (absent : w ∉ vertices (structureAt (2^k-1))) (v : Point) :
        v ∈ neighbors (structureAt (2^k)) w ↔
        mkEdge w v ∈ rawCandidates (structureAt (2^k-1)) ∧ ¬obstructed (structureAt (2^k-1)) (mkEdge w v) := by
      have hn := bound hk
      simpa only [show 2^k-1+1 = (2:ℕ)^k by omega] using
        birth_neighbor_iff (m := 2^k-1) (by omega) absent v
    constructor
    · rintro ⟨single, collision⟩ k hk w fresh off
      obtain ⟨_,absent,degree⟩ := mem_freshLeaves.mp fresh
      obtain ⟨u, only⟩ := Finset.card_eq_one.mp degree
      have memu : u ∈ neighbors (structureAt (2^k)) w := by simp [only]
      obtain ⟨raw,clear⟩ := (law hk absent u).mp memu
      by_cases unique : ∀ v : Point, mkEdge w v ∈ rawCandidates (structureAt (2^k-1)) → v = u
      · exact clear (single k hk w off absent u raw unique)
      · push Not at unique
        obtain ⟨v,hv,diff⟩ := unique
        obtain ⟨t,ne,rt,ct⟩ := collision k hk w off absent u raw clear ⟨v,diff,hv⟩
        exact ne (by simpa [only] using (law hk absent t).mpr ⟨rt,ct⟩)
    · intro interiors
      have another {k : ℕ} (hk : 1 ≤ k) {w : Point} (off : StrictOctagon (2^k) w)
          (absent : w ∉ vertices (structureAt (2^k-1))) {u : Point}
          (hu : u ∈ neighbors (structureAt (2^k)) w) : ∃ t : Point, t ≠ u ∧ t ∈ neighbors (structureAt (2^k)) w := by
        by_contra! no
        have eq : neighbors (structureAt (2^k)) w = {u} := by
          ext t
          simp only [Finset.mem_singleton]
          exact ⟨fun ht => by_contra fun ne => no t ne ht,fun h => h ▸ hu⟩
        exact interiors k hk w (mem_freshLeaves.mpr ⟨(vertex_iff _ _).2 ⟨u,hu⟩,absent,by simp [eq]⟩) off
      constructor
      · intro k hk
        dsimp only
        intro w off absent u raw unique
        by_contra clear
        obtain ⟨v,ne,hv⟩ := another hk off absent ((law hk absent u).mpr ⟨raw,clear⟩)
        exact ne (unique v ((law hk absent v).mp hv).1)
      · intro k hk
        dsimp only
        intro w off absent u raw clear _
        obtain ⟨v,ne,hv⟩ := another hk off absent ((law hk absent u).mpr ⟨raw,clear⟩)
        exact ⟨v,ne,(law hk absent v).mp hv⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem octagon_registered_iff_tests :
    (∀ k : ℕ, 1 ≤ k → a (2^k+1)=16) ↔ H1 ∧ H2 := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let mirror : Bool → Point → Point := fun
    | true, p => (p.1,-p.2)
    | false, p => (-p.1,p.2)
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  let frontPoint (n : ℕ) : Point := (n,peak n)
  let freshLeaves (S old : Finset Edge) : Finset Point :=
    ((vertices S) \ (vertices old)).filter fun v => (neighbors S v).card = 1
  let frontierTips (n : ℕ) : Finset Point :=
    let v := frontPoint n
    let w := mirror true v
    {v, rot v, rot (rot v), rot (rot (rot v)), w, rot w, rot (rot w), rot (rot (rot w))}
  let slantHeight (n : ℕ) : ℤ := (n : ℤ) + (n : ℤ) / 2
  let StrictOctagon (n : ℕ) (p : Point) : Prop :=
    |p.1| < (n:ℤ) ∧ |p.2| < (n:ℤ) ∧ |p.1|+|p.2| < slantHeight n
  have dyadic_iff_no_other_tip : ∀ (k : ℕ) (_hk : 1 ≤ k), a (2^k+1) = 16 ↔
        freshLeaves (structureAt (2^k)) (structureAt (2^k-1)) ⊆ frontierTips (2^k) := @OMA.R_oeis_a194433_R1.dyadic_iff_no_other_tip
  have fresh_interior_iff_not_tip : ∀ {k : ℕ} (_hk : 1 ≤ k) {v : Point}
      (_hv : v ∈ freshLeaves (structureAt (2^k)) (structureAt (2^k-1))), StrictOctagon (2^k) v ↔ v ∉ frontierTips (2^k) := @OMA.R_oeis_a194433_R1.fresh_interior_iff_not_tip
  have octagon_tests_iff_no_fresh_leaf : H1 ∧ H2 ↔
      ∀ k : ℕ, 1 ≤ k → ∀ w ∈ freshLeaves (structureAt (2^k)) (structureAt (2^k-1)),
        ¬StrictOctagon (2^k) w := @OMA.R_oeis_a194433_R1.octagon_tests_iff_no_fresh_leaf
  exact by
    rw [octagon_tests_iff_no_fresh_leaf]
    constructor
    · intro result k hk w fresh strict
      exact (fresh_interior_iff_not_tip hk fresh).mp strict
        ((dyadic_iff_no_other_tip k hk).mp (result k hk) fresh)
    · intro tests k hk
      apply (dyadic_iff_no_other_tip k hk).mpr
      intro w fresh
      by_contra outside
      exact tests k hk w fresh ((fresh_interior_iff_not_tip hk fresh).mpr outside)

theorem sector_rot :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    ∀ {p : Point} (_hne : p ≠ (0,0)), sector (-p.2,p.1) = sector p + 1 := by
  intro sector
  exact fun {p : Point} (hne : p ≠ (0,0)) => by
    obtain ⟨x,y⟩ := p
    have hn : ¬ (x=0 ∧ y=0) := fun ⟨hx,hy⟩ => hne (Prod.ext hx hy)
    simp only [sector]
    split_ifs <;> first | rfl | omega

theorem count_by_sectors :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    ∀ (S : Finset Edge) (f : Edge → Edge)
        (_closed : ∀ e ∈ S, f e ∈ S) (_inj : Set.InjOn f (S : Set Edge))
        (_step : ∀ e ∈ S, sector (doubleMid (f e)) = sector (doubleMid e) + 1), S.card = 4 * (sectorRepresentatives S).card := by
  intro sector doubleMid sectorRepresentatives
  exact fun (S : Finset Edge) (f : Edge → Edge)
      (closed : ∀ e ∈ S, f e ∈ S) (inj : Set.InjOn f (S : Set Edge))
      (step : ∀ e ∈ S, sector (doubleMid (f e)) = sector (doubleMid e) + 1) => by
    let q (e : Edge) := sector (doubleMid e)
    let L (i : Fin 4) := S.filter fun e => q e = i
    have inc (i : Fin 4) : (L i).card ≤ (L (i+1)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro e he
        obtain ⟨hs,hq⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨closed e hs,(step e hs).trans (congrArg (· + 1) hq)⟩
      · exact inj.mono (fun _ h => (Finset.mem_filter.mp h).1)
    have hi0 : (L 0).card ≤ (L 1).card := inc 0
    have hi1 : (L 1).card ≤ (L 2).card := inc 1
    have hi2 : (L 2).card ≤ (L 3).card := inc 2
    have hi3 : (L 3).card ≤ (L 0).card := inc 3
    have count := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=Finset.univ) (f:=q)
      (fun _ _ => Finset.mem_univ _)
    rw [Fin.sum_univ_four] at count
    change S.card = (L 0).card + (L 1).card + (L 2).card + (L 3).card at count
    change S.card = 4*(L 0).card
    omega

theorem doubleMid_turn :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    ∀ (e : Edge), doubleMid (turn e) = rot (doubleMid e) := by
  intro rot turn doubleMid
  exact fun (e : Edge) => by
    rcases mk_cases (rot e.1) (rot e.2) with h | h
    all_goals
      unfold turn
      rw [h]
      apply Prod.ext <;> dsimp [doubleMid, rot] <;> omega

theorem card_eq_four_mul_representatives :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    ∀ (S : Finset Edge) (_closed : Closed S)
        (_canon : ∀ e ∈ S, Canonical e)
        (_nonzero : ∀ e ∈ S, (e.1.1+e.2.1,e.1.2+e.2.2) ≠ (0,0)), S.card = 4 * (sectorRepresentatives S).card := by
  intro rot turn Closed Canonical sector doubleMid sectorRepresentatives
  have turn_four : ∀ (e : Edge) (_he : Canonical e), turn (turn (turn (turn e))) = e := @_root_.OMA.R_oeis_a194433_R1.turn_four
  have sector_rot : ∀ {p : Point} (_hne : p ≠ (0,0)), sector (-p.2,p.1) = sector p + 1 := @_root_.OMA.R_oeis_a194433_R1.sector_rot
  have count_by_sectors : ∀ (S : Finset Edge) (f : Edge → Edge)
      (_closed : ∀ e ∈ S, f e ∈ S) (_inj : Set.InjOn f (S : Set Edge))
      (_step : ∀ e ∈ S, sector (doubleMid (f e)) = sector (doubleMid e) + 1), S.card = 4 * (sectorRepresentatives S).card := @_root_.OMA.R_oeis_a194433_R1.count_by_sectors
  have doubleMid_turn : ∀ (e : Edge), doubleMid (turn e) = rot (doubleMid e) := @_root_.OMA.R_oeis_a194433_R1.doubleMid_turn
  exact fun (S : Finset Edge) (closed : Closed S)
      (canon : ∀ e ∈ S, Canonical e)
      (nonzero : ∀ e ∈ S, (e.1.1+e.2.1,e.1.2+e.2.2) ≠ (0,0)) => by
    apply count_by_sectors S turn closed
    · intro a ha b hb hab
      have h := congrArg (fun e => turn (turn (turn e))) hab
      exact (turn_four a (canon a ha)).symm.trans (h.trans (turn_four b (canon b hb)))
    · intro e he
      rw [doubleMid_turn]
      exact sector_rot (nonzero e he)

theorem representatives_eq_filter :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    ∀ (S : Finset Edge), sectorRepresentatives S = S.filter (fun e =>
          0 < e.1.1+e.2.1 ∧ 0 ≤ e.1.2+e.2.2) := by
  intro sector doubleMid sectorRepresentatives
  exact fun (S : Finset Edge) => by
    have zero (p : Point) : sector p = 0 ↔ 0 < p.1 ∧ 0 ≤ p.2 := by
      unfold sector
      split_ifs <;> simp_all
    ext e
    unfold sectorRepresentatives
    rw [Finset.mem_filter, Finset.mem_filter]
    rw [zero]

theorem unit_mid :
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    ∀ {e : Edge} (_h : UnitEdge e), doubleMid e ≠ (0,0) := by
  intro doubleMid UnitEdge
  exact fun {e : Edge} (h : UnitEdge e) => by
    simp only [UnitEdge,ne_eq,Prod.ext_iff] at h
    simp only [doubleMid,ne_eq,Prod.ext_iff]
    omega

theorem generation_invariants :
    let rot (p : Point) : Point := (-p.2, p.1)
    let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
    let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
    let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
    let UnitEdge (e : Edge) : Prop :=
      -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
      -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
    let Invariants (S : Finset Edge) : Prop :=
      Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
    let generation : ℕ → Finset Edge := fun
      | 0 => ∅
      | 1 => initialCross
      | n+2 => addedEdges (structureAt (n+1))
    ∀ (n : ℕ), Invariants (generation n) := by
  intro rot turn Closed Canonical UnitEdge Invariants generation
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @_root_.OMA.R_oeis_a194433_R1.added_invariants
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_root_.OMA.R_oeis_a194433_R1.structure_invariants
  exact fun (n : ℕ) => by
    rcases n with _|_|n
    · exact structure_invariants 0
    · exact structure_invariants 1
    · exact added_invariants (structure_invariants (n+1))

theorem a_eq_four :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    let generation : ℕ → Finset Edge := fun
      | 0 => ∅
      | 1 => initialCross
      | n+2 => addedEdges (structureAt (n+1))
    ∀ (n : ℕ), a n = 4 * (sectorRepresentatives (generation n)).card := by
  intro sector doubleMid sectorRepresentatives generation
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  have card_eq_four_mul_representatives : ∀ (S : Finset Edge) (_closed : Closed S)
      (_canon : ∀ e ∈ S, Canonical e)
      (_nonzero : ∀ e ∈ S, (e.1.1+e.2.1,e.1.2+e.2.2) ≠ (0,0)), S.card = 4 * (sectorRepresentatives S).card := @_root_.OMA.R_oeis_a194433_R1.card_eq_four_mul_representatives
  have unit_mid : ∀ {e : Edge} (_h : UnitEdge e), doubleMid e ≠ (0,0) := @_root_.OMA.R_oeis_a194433_R1.unit_mid
  have generation_invariants : ∀ (n : ℕ), Invariants (generation n) := @_root_.OMA.R_oeis_a194433_R1.generation_invariants
  exact fun (n : ℕ) => by
    have ha : a n = (generation n).card := by rcases n with _|_|n <;> rfl
    rw [ha]
    obtain ⟨hc,hcan,hu⟩ := generation_invariants n
    exact card_eq_four_mul_representatives _ hc hcan (fun e he => unit_mid (hu e he))

theorem transpose_new :
    ∀ {n : ℕ} {p q : Point} (_he : mkEdge p q ∈ addedEdges (structureAt n)), mkEdge p.swap q.swap ∈ addedEdges (structureAt n) := by
  let rot (p : Point) : Point := (-p.2, p.1)
  let turn (e : Edge) : Edge := mkEdge (rot e.1) (rot e.2)
  let Closed (S : Finset Edge) : Prop := ∀ e ∈ S, turn e ∈ S
  let Canonical (e : Edge) : Prop := mkEdge e.1 e.2 = e
  let EdgeMapClosed (f : Point → Point) (S : Finset Edge) : Prop :=
    ∀ e ∈ S, mkEdge (f e.1) (f e.2) ∈ S
  let UnitEdge (e : Edge) : Prop :=
    -1 ≤ e.1.1-e.2.1 ∧ e.1.1-e.2.1 ≤ 1 ∧
    -1 ≤ e.1.2-e.2.2 ∧ e.1.2-e.2.2 ≤ 1 ∧ e.1 ≠ e.2
  let Invariants (S : Finset Edge) : Prop :=
    Closed S ∧ (∀ e ∈ S, Canonical e) ∧ (∀ e ∈ S, UnitEdge e)
  let mirror : Bool → Point → Point := fun
    | true, p => (p.1,-p.2)
    | false, p => (-p.1,p.2)
  let mirrored (b : Bool) (e : Edge) : Edge := mkEdge (mirror b e.1) (mirror b e.2)
  have turn_mk : ∀ (p q : Point), turn (mkEdge p q) = mkEdge (rot p) (rot q) := @_root_.OMA.R_oeis_a194433_R1.turn_mk
  have added_invariants : ∀ {S : Finset Edge} (_hs : Invariants S), Invariants (addedEdges S) := @_root_.OMA.R_oeis_a194433_R1.added_invariants
  have structure_invariants : ∀ (n : ℕ), Invariants (structureAt n) := @_root_.OMA.R_oeis_a194433_R1.structure_invariants
  have mirrored_mk : ∀ (b : Bool) (p q : Point), mirrored b (mkEdge p q) = mkEdge (mirror b p) (mirror b q) := @_root_.OMA.R_oeis_a194433_R1.mirrored_mk
  have added_mirror : ∀ {b : Bool} {S : Finset Edge} (_hc : EdgeMapClosed (mirror b) S)
      (_canon : ∀ e ∈ S, Canonical e), EdgeMapClosed (mirror b) (addedEdges S) := @_root_.OMA.R_oeis_a194433_R1.added_mirror
  have stage_reflection : ∀ (b : Bool) (n : ℕ), EdgeMapClosed (mirror b) (structureAt n) := @_root_.OMA.R_oeis_a194433_R1.stage_reflection
  exact fun {n : ℕ} {p q : Point} (he : mkEdge p q ∈ addedEdges (structureAt n)) => by
    have hm : mirrored true (mkEdge p q) ∈ addedEdges (structureAt n) :=
      added_mirror (b := true) (stage_reflection true n) (structure_invariants n).2.1 _ he
    have hm' := (congrArg (fun e : Edge => e ∈ addedEdges (structureAt n))
      (mirrored_mk true p q)).mp hm
    have ht : turn (mkEdge (mirror true p) (mirror true q)) ∈ addedEdges (structureAt n) :=
      (added_invariants (structure_invariants n)).1 _ hm'
    have ht' := (congrArg (fun e : Edge => e ∈ addedEdges (structureAt n))
      (turn_mk (mirror true p) (mirror true q))).mp ht
    simpa [rot,mirror,Prod.swap] using ht'

theorem middle_mk :
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    ∀ (p q : Point), doubleMid (mkEdge p q) = (p.1+q.1,p.2+q.2) := by
  intro doubleMid
  exact fun (p q : Point) => by
    rcases mk_cases p q with he|he <;> simp [he,doubleMid,add_comm]

theorem in_sector :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    ∀ {S : Finset Edge} {p q : Point} (_he : mkEdge p q ∈ S)
        (_hx : 0 < p.1 + q.1) (_hy : 0 ≤ p.2 + q.2), mkEdge p q ∈ sectorRepresentatives S := by
  intro sector doubleMid sectorRepresentatives
  have representatives_eq_filter : ∀ (S : Finset Edge), sectorRepresentatives S = S.filter (fun e =>
        0 < e.1.1+e.2.1 ∧ 0 ≤ e.1.2+e.2.2) := @_root_.OMA.R_oeis_a194433_R1.representatives_eq_filter
  have middle_mk : ∀ (p q : Point), doubleMid (mkEdge p q) = (p.1+q.1,p.2+q.2) := @_root_.OMA.R_oeis_a194433_R1.middle_mk
  exact fun {S : Finset Edge} {p q : Point} (he : mkEdge p q ∈ S)
      (hx : 0 < p.1 + q.1) (hy : 0 ≤ p.2 + q.2) => by
    rw [representatives_eq_filter, Finset.mem_filter]
    refine ⟨he, ?_⟩
    change 0 < (doubleMid (mkEdge p q)).1 ∧ 0 ≤ (doubleMid (mkEdge p q)).2
    rw [middle_mk]
    exact ⟨hx, hy⟩

theorem quartet_subset :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    let transposedQuartet (p q r : Point) : Finset Edge :=
      {mkEdge p q, mkEdge p r, mkEdge p.swap q.swap, mkEdge p.swap r.swap}
    let frontierQuadrantAdded (n : ℕ) : Finset Edge :=
      sectorRepresentatives (addedEdges (structureAt n))
    ∀ {n : ℕ} {p q r : Point}
        (_hq : mkEdge p q ∈ addedEdges (structureAt n)) (_hr : mkEdge p r ∈ addedEdges (structureAt n))
        (_pos : 0 < p.1 + q.1 ∧ 0 < p.2 + q.2 ∧ 0 < p.1 + r.1 ∧ 0 < p.2 + r.2), transposedQuartet p q r ⊆ frontierQuadrantAdded n := by
  intro sector doubleMid sectorRepresentatives transposedQuartet frontierQuadrantAdded
  have in_sector : ∀ {S : Finset Edge} {p q : Point} (_he : mkEdge p q ∈ S)
      (_hx : 0 < p.1 + q.1) (_hy : 0 ≤ p.2 + q.2), mkEdge p q ∈ sectorRepresentatives S := @_root_.OMA.R_oeis_a194433_R1.in_sector
  exact fun {n : ℕ} {p q r : Point}
      (hq : mkEdge p q ∈ addedEdges (structureAt n)) (hr : mkEdge p r ∈ addedEdges (structureAt n))
      (pos : 0 < p.1 + q.1 ∧ 0 < p.2 + q.2 ∧ 0 < p.1 + r.1 ∧ 0 < p.2 + r.2) => by
    obtain ⟨qx,qy,rx,ry⟩ := pos
    simp only [transposedQuartet, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      frontierQuadrantAdded]
    exact ⟨in_sector hq qx qy.le, in_sector hr rx ry.le, in_sector (transpose_new hq) qy qx.le,
      in_sector (transpose_new hr) ry rx.le⟩

theorem quartet_card :
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let transposedQuartet (p q r : Point) : Finset Edge :=
      {mkEdge p q, mkEdge p r, mkEdge p.swap q.swap, mkEdge p.swap r.swap}
    ∀ {p q r : Point}
        (_h : let a:=doubleMid (mkEdge p q); let b:=doubleMid (mkEdge p r)
             let c:=doubleMid (mkEdge p.swap q.swap); let d:=doubleMid (mkEdge p.swap r.swap)
             a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d), (transposedQuartet p q r).card = 4 := by
  intro doubleMid transposedQuartet
  exact fun {p q r : Point}
      (h : let a:=doubleMid (mkEdge p q); let b:=doubleMid (mkEdge p r)
           let c:=doubleMid (mkEdge p.swap q.swap); let d:=doubleMid (mkEdge p.swap r.swap)
           a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) => by
    obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
    have ne {a b : Edge} (h : doubleMid a ≠ doubleMid b) : a≠b := fun e => h (congrArg _ e)
    simp [transposedQuartet,ne ab,ne ac,ne ad,ne bc,ne bd,ne cd]

theorem frontier_four_spec :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    let frontierPair (n : ℕ) : Prop :=
      let x : ℤ := n; let k := x/2
      if n % 2 = 0 then mkEdge (x,k) (x+1,k) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x,k+1) ∈ addedEdges (structureAt n)
      else mkEdge (x,k) (x+1,k+1) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x+1,k-1) ∈ addedEdges (structureAt n)
    let transposedQuartet (p q r : Point) : Finset Edge :=
      {mkEdge p q, mkEdge p r, mkEdge p.swap q.swap, mkEdge p.swap r.swap}
    let frontierFour (n : ℕ) : Finset Edge :=
      let x : ℤ := n; let k := x/2
      if n % 2 = 0 then transposedQuartet (x,k) (x+1,k) (x,k+1)
      else transposedQuartet (x,k) (x+1,k+1) (x+1,k-1)
    let frontierQuadrantAdded (n : ℕ) : Finset Edge :=
      sectorRepresentatives (addedEdges (structureAt n))
    ∀ (n : ℕ) (_hn : 2 ≤ n) (_edges : frontierPair n), (frontierFour n).card = 4 ∧ frontierFour n ⊆ frontierQuadrantAdded n := by
  intro sector doubleMid sectorRepresentatives frontierPair transposedQuartet frontierFour frontierQuadrantAdded
  have middle_mk : ∀ (p q : Point), doubleMid (mkEdge p q) = (p.1+q.1,p.2+q.2) := @_root_.OMA.R_oeis_a194433_R1.middle_mk
  have quartet_subset : ∀ {n : ℕ} {p q r : Point}
      (_hq : mkEdge p q ∈ addedEdges (structureAt n)) (_hr : mkEdge p r ∈ addedEdges (structureAt n))
      (_pos : 0 < p.1 + q.1 ∧ 0 < p.2 + q.2 ∧ 0 < p.1 + r.1 ∧ 0 < p.2 + r.2), transposedQuartet p q r ⊆ frontierQuadrantAdded n := @_root_.OMA.R_oeis_a194433_R1.quartet_subset
  have quartet_card : ∀ {p q r : Point}
      (_h : let a:=doubleMid (mkEdge p q); let b:=doubleMid (mkEdge p r)
           let c:=doubleMid (mkEdge p.swap q.swap); let d:=doubleMid (mkEdge p.swap r.swap)
           a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d), (transposedQuartet p q r).card = 4 := @_root_.OMA.R_oeis_a194433_R1.quartet_card
  exact fun (n : ℕ) (hn : 2 ≤ n) (edges : frontierPair n) => by
    let x : ℤ := n
    let k := x/2
    have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hn
    have hk : 1 ≤ k := by dsimp [k]; omega
    have small : k < x := by dsimp [k]; omega
    by_cases parity : n%2=0
    · simp only [frontierFour, if_pos parity]
      have e := edges
      simp only [frontierPair, if_pos parity] at e
      change mkEdge (x,k) (x+1,k) ∈ _ ∧ mkEdge (x,k) (x,k+1) ∈ _ at e
      change (transposedQuartet (x,k) (x+1,k) (x,k+1)).card=4 ∧ _
      constructor
      · apply quartet_card
        dsimp only
        simp only [middle_mk,Prod.swap]
        repeat' apply And.intro
        all_goals
          intro hh
          have h1 := congrArg Prod.fst hh
          have h2 := congrArg Prod.snd hh
          dsimp only at h1 h2
          omega
      · exact quartet_subset e.1 e.2 (by dsimp; omega)
    · simp only [frontierFour,if_neg parity]
      have e := edges
      simp only [frontierPair,if_neg parity] at e
      change mkEdge (x,k) (x+1,k+1) ∈ _ ∧ mkEdge (x,k) (x+1,k-1) ∈ _ at e
      change (transposedQuartet (x,k) (x+1,k+1) (x+1,k-1)).card=4 ∧ _
      constructor
      · apply quartet_card
        dsimp only
        simp only [middle_mk,Prod.swap]
        repeat' apply And.intro
        all_goals
          intro hh
          have h1 := congrArg Prod.fst hh
          have h2 := congrArg Prod.snd hh
          dsimp only at h1 h2
          omega
      · exact quartet_subset e.1 e.2 (by dsimp; omega)

theorem next_eq_quadrant :
    let sector (p : Point) : Fin 4 :=
      if 0 < p.1 ∧ 0 ≤ p.2 then 0
      else if p.1 ≤ 0 ∧ 0 < p.2 then 1
      else if p.1 < 0 ∧ p.2 ≤ 0 then 2
      else 3
    let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
    let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
      S.filter fun e => sector (doubleMid e) = 0
    let frontierQuadrantAdded (n : ℕ) : Finset Edge :=
      sectorRepresentatives (addedEdges (structureAt n))
    ∀ (n : ℕ) (_hn : 2 ≤ n), a (n+1)=4*(frontierQuadrantAdded n).card := by
  intro sector doubleMid sectorRepresentatives frontierQuadrantAdded
  let generation : ℕ → Finset Edge := fun
    | 0 => ∅
    | 1 => initialCross
    | n+2 => addedEdges (structureAt (n+1))
  have a_eq_four : ∀ (n : ℕ), a n = 4 * (sectorRepresentatives (generation n)).card := @_root_.OMA.R_oeis_a194433_R1.a_eq_four
  exact fun (n : ℕ) (hn : 2 ≤ n) => by
    have g : generation (n+1)=addedEdges (structureAt n) := by cases n <;> first | omega | rfl
    simp only [a_eq_four,g,frontierQuadrantAdded]

theorem frontier_sixteen :
    let frontierPair (n : ℕ) : Prop :=
      let x : ℤ := n; let k := x/2
      if n % 2 = 0 then mkEdge (x,k) (x+1,k) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x,k+1) ∈ addedEdges (structureAt n)
      else mkEdge (x,k) (x+1,k+1) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x+1,k-1) ∈ addedEdges (structureAt n)
    ∀ (n : ℕ) (_hn : 2 ≤ n) (_edges : frontierPair n), 16 ≤ a (n+1) := by
  intro frontierPair
  let sector (p : Point) : Fin 4 :=
    if 0 < p.1 ∧ 0 ≤ p.2 then 0
    else if p.1 ≤ 0 ∧ 0 < p.2 then 1
    else if p.1 < 0 ∧ p.2 ≤ 0 then 2
    else 3
  let doubleMid (e : Edge) : Point := (e.1.1+e.2.1,e.1.2+e.2.2)
  let sectorRepresentatives (S : Finset Edge) : Finset Edge :=
    S.filter fun e => sector (doubleMid e) = 0
  let transposedQuartet (p q r : Point) : Finset Edge :=
    {mkEdge p q, mkEdge p r, mkEdge p.swap q.swap, mkEdge p.swap r.swap}
  let frontierFour (n : ℕ) : Finset Edge :=
    let x : ℤ := n; let k := x/2
    if n % 2 = 0 then transposedQuartet (x,k) (x+1,k) (x,k+1)
    else transposedQuartet (x,k) (x+1,k+1) (x+1,k-1)
  let frontierQuadrantAdded (n : ℕ) : Finset Edge :=
    sectorRepresentatives (addedEdges (structureAt n))
  have frontier_four_spec : ∀ (n : ℕ) (_hn : 2 ≤ n) (_edges : frontierPair n), (frontierFour n).card = 4 ∧ frontierFour n ⊆ frontierQuadrantAdded n := @_root_.OMA.R_oeis_a194433_R1.frontier_four_spec
  have next_eq_quadrant : ∀ (n : ℕ) (_hn : 2 ≤ n), a (n+1)=4*(frontierQuadrantAdded n).card := @_root_.OMA.R_oeis_a194433_R1.next_eq_quadrant
  exact fun (n : ℕ) (hn : 2 ≤ n) (edges : frontierPair n) => by
    obtain ⟨size,sub⟩ := frontier_four_spec n hn edges
    have le := Finset.card_le_card sub
    rw [next_eq_quadrant n hn]; omega

theorem frontierPair_all :
    let frontierPair (n : ℕ) : Prop :=
      let x : ℤ := n; let k := x/2
      if n % 2 = 0 then mkEdge (x,k) (x+1,k) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x,k+1) ∈ addedEdges (structureAt n)
      else mkEdge (x,k) (x+1,k+1) ∈ addedEdges (structureAt n) ∧
        mkEdge (x,k) (x+1,k-1) ∈ addedEdges (structureAt n)
    ∀ (m : ℕ) (_hm : 1 ≤ m), frontierPair m := by
  intro frontierPair
  let peak (n : ℕ) : ℤ := (n:ℤ)/2
  let frontPoint (n : ℕ) : Point := (n,peak n)
  let frontPrev (n : ℕ) : Point := ((n:ℤ)-1,((n:ℤ)-1)/2)
  have diagonal_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_odd : n%2 ≠ 0) (s : ℤ) (_hs : s=1 ∨ s= -1), mkEdge (frontPoint n) ((n:ℤ)+1,peak n+s) ∈ addedEdges (structureAt n) := @_root_.OMA.R_oeis_a194433_R1.diagonal_tip
  have axial_tip : ∀ {n : ℕ} (_hp : mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n)
      (_even : n%2 = 0) (b : Point) (_hb : b=(1,0) ∨ b=(0,1)), mkEdge (frontPoint n) ((n:ℤ)+b.1,peak n+b.2) ∈ addedEdges (structureAt n) := @_root_.OMA.R_oeis_a194433_R1.axial_tip
  have peak_link : ∀ (n : ℕ) (_hn : 1 ≤ n), mkEdge (frontPoint n) (frontPrev n) ∈ structureAt n := @_root_.OMA.R_oeis_a194433_R1.peak_link
  exact fun (m : ℕ) (hm : 1 ≤ m) => by
    unfold frontierPair
    dsimp only
    have h := peak_link m hm
    split
    next he =>
      exact ⟨by simpa [frontPoint] using axial_tip h he (1,0) (Or.inl rfl),
        by simpa [frontPoint] using axial_tip h he (0,1) (Or.inr rfl)⟩
    next ho =>
      exact ⟨diagonal_tip h ho 1 (Or.inl rfl),
        by simpa only [sub_eq_add_neg] using diagonal_tip h ho (-1) (Or.inr rfl)⟩

theorem sixteen_le_stage :
    ∀ (n : ℕ) (_hn : 3 ≤ n), 16 ≤ a n := by
  let frontierPair (n : ℕ) : Prop :=
    let x : ℤ := n; let k := x/2
    if n % 2 = 0 then mkEdge (x,k) (x+1,k) ∈ addedEdges (structureAt n) ∧
      mkEdge (x,k) (x,k+1) ∈ addedEdges (structureAt n)
    else mkEdge (x,k) (x+1,k+1) ∈ addedEdges (structureAt n) ∧
      mkEdge (x,k) (x+1,k-1) ∈ addedEdges (structureAt n)
  have frontier_sixteen : ∀ (n : ℕ) (_hn : 2 ≤ n) (_edges : frontierPair n), 16 ≤ a (n+1) := @_root_.OMA.R_oeis_a194433_R1.frontier_sixteen
  have frontierPair_all : ∀ (m : ℕ) (_hm : 1 ≤ m), frontierPair m := @_root_.OMA.R_oeis_a194433_R1.frontierPair_all
  exact fun (n : ℕ) (hn : 3 ≤ n) => by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact frontier_sixteen m (by omega) (frontierPair_all m (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194433.main :=
  fun single competing => octagon_registered_iff_tests.mpr ⟨single,competing⟩

end OMA.R_oeis_a194433_R1
