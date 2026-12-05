import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2

/-! **Three longest paths with a small pairwise intersection.**

Cut two paths at their common vertices. Between successive cuts each segment has its own
vertices. A pair of complementary routes through the segments gives two more longest paths.
A third path avoiding the cuts either supplies a shortest interval meeting each chosen route,
or supplies two disjoint connections between the original paths. For each possible order of
at most five cuts, the certificates exhibit a missed longest route or a pair with greater total length.

This proves Theorem 6.5 of Gutiérrez and Valqui (arXiv:2101.07859) by finite enumeration. -/

open SimpleGraph SimpleGraph.Walk
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

namespace OMA.SmallOverlap

section
variable {V : Type} {G : SimpleGraph V} {a b c d : V}

private theorem appendPathAt {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath) (meet : ∀ x ∈ p.support, x ∈ q.support → x = b) :
    (p.append q).IsPath := by
  rw [isPath_def, support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hx hy
  have he := meet x hx (List.mem_of_mem_tail hy)
  subst x
  exact (List.nodup_cons.mp (q.cons_tail_support ▸ hq.support_nodup)).1 hy

private theorem lengthAcrossConnector {a b c d e f : V} {ref : G.Walk e f}
    (longest : IsLongestPath ref) {p : G.Walk a b} {s : G.Walk b c} {q : G.Walk c d}
    (hp : p.IsPath) (hs : s.IsPath) (hq : q.IsPath)
    (ps : ∀ x ∈ s.support, x ∈ p.support → x = b)
    (sq : ∀ x ∈ s.support, x ∈ q.support → x = c)
    (pq : ∀ x ∈ p.support, x ∉ q.support) :
    p.length + s.length + q.length ≤ ref.length := by
  have hps := appendPathAt hp hs (fun x hx hy => ps x hy hx)
  have he := appendPathAt hps hq (by
    intro x hx hq'
    rcases (mem_support_append_iff _ _).mp hx with hp' | hs'
    · exact (pq x hp' hq').elim
    · exact sq x hs' hq')
  simpa only [length_append] using longest.2 _ _ _ he

-- A shortest subwalk between the two sets meets each only at its endpoint.
private theorem trimConnector {A B : Set V} {a b : V} (s : G.Walk a b) (ha : a ∈ A) (hb : b ∈ B) :
    ∃ (u v : V) (w : G.Walk u v), w.IsSubwalk s ∧ u ∈ A ∧ v ∈ B ∧
      (∀ x ∈ w.support, x ∈ A → x = u) ∧ (∀ x ∈ w.support, x ∈ B → x = v) := by
  classical
  by_cases h : ∃ x ∈ s.support, x ∈ A ∧ x ≠ a
  · obtain ⟨x, hx, hxA, hxa⟩ := h
    obtain ⟨u, v, w, hw, hrest⟩ := trimConnector (s.dropUntil x hx) hxA hb
    exact ⟨u, v, w, hw.trans (s.isSubwalk_dropUntil hx), hrest⟩
  by_cases k : ∃ x ∈ s.support, x ∈ B ∧ x ≠ b
  · obtain ⟨x, hx, hxB, hxb⟩ := k
    obtain ⟨u, v, w, hw, hrest⟩ := trimConnector (s.takeUntil x hx) ha hxB
    exact ⟨u, v, w, hw.trans (s.isSubwalk_takeUntil hx), hrest⟩
  exact ⟨a, b, s, s.isSubwalk_rfl, ha, hb,
    fun x hx hxA ↦ by_contra (fun hn ↦ h ⟨x, hx, hxA, hn⟩),
    fun x hx hxB ↦ by_contra (fun hn ↦ k ⟨x, hx, hxB, hn⟩)⟩
termination_by s.length
decreasing_by
  all_goals classical
  all_goals first | apply Walk.length_dropUntil_lt_length _; assumption | apply Walk.length_takeUntil_lt_length _; assumption

private theorem existsConnector {A B : Set V} (r : G.Walk a b) (hr : r.IsPath)
    (hA : ∃ x ∈ r.support, x ∈ A) (hB : ∃ y ∈ r.support, y ∈ B) :
    ∃ (u v : V) (w : G.Walk u v), (w.IsSubwalk r ∨ w.reverse.IsSubwalk r) ∧ w.IsPath ∧
      u ∈ A ∧ v ∈ B ∧ (∀ x ∈ w.support, x ∈ A → x = u) ∧
      (∀ x ∈ w.support, x ∈ B → x = v) := by
  classical
  obtain ⟨x, hx, hxA⟩ := hA
  obtain ⟨y, hy, hyB⟩ := hB
  obtain ⟨p, q, rfl⟩ := Walk.mem_support_iff_exists_append.mp hy
  rcases (Walk.mem_support_append_iff ..).mp hx with hxp | hxq
  · obtain ⟨u, v, w, hw, hrest⟩ := trimConnector (p.dropUntil x hxp) hxA hyB
    have hs := (hw.trans (p.isSubwalk_dropUntil hxp)).trans (Walk.isSubwalk_of_append_left rfl (p₂ := q))
    exact ⟨u, v, w, .inl hs, Walk.isPath_of_isSubwalk hs hr, hrest⟩
  · obtain ⟨v, u, w, hw, hvB, huA, hVB, hUA⟩ := trimConnector (q.takeUntil x hxq) hyB hxA
    have hs := (hw.trans (q.isSubwalk_takeUntil hxq)).trans (Walk.isSubwalk_of_append_right rfl (p₁ := p))
    exact ⟨u, v, w.reverse, .inr (by simpa using hs), (Walk.isPath_of_isSubwalk hs hr).reverse,
      huA, hvB, by simpa using hUA, by simpa using hVB⟩

private theorem splitAvoiding {u : V} {p : G.Walk a b} (hp : p.IsPath) (hu : u ∈ p.support)
    {shared : V → Prop} (hu' : ¬shared u)
    (unique : ∀ ⦃x y⦄, shared x → shared y → x = y) :
    ∃ (a' b' : V) (l : G.Walk a' u) (r : G.Walk u b'),
      l.IsPath ∧ r.IsPath ∧ l.support ⊆ p.support ∧ r.support ⊆ p.support ∧
      (∀ y ∈ r.support, ¬shared y) ∧ l.length + r.length = p.length := by
  obtain ⟨l, r, hl, hr, rfl⟩ := hp.mem_support_iff_exists_append.mp hu
  have hls : l.support ⊆ (l.append r).support := fun _ h => (mem_support_append_iff _ _).mpr (.inl h)
  have hrs : r.support ⊆ (l.append r).support := fun _ h => (mem_support_append_iff _ _).mpr (.inr h)
  by_cases hit : ∃ x ∈ r.support, shared x
  · obtain ⟨x, hx, shared_x⟩ := hit
    refine ⟨b, a, r.reverse, l.reverse, hr.reverse, hl.reverse, ?_, ?_, ?_, ?_⟩
    · simpa only [support_reverse, List.reverse_subset] using hrs
    · simpa only [support_reverse, List.reverse_subset] using hls
    · intro y hy shared_y
      exact hp.ne_of_mem_support_of_append (fun h => hu' (h ▸ shared_x))
        (by simpa using hy) hx (unique shared_y shared_x)
    · simp [Nat.add_comm]
  · exact ⟨a, b, l, r, hl, hr, hls, hrs, fun y hy h => hit ⟨y,hy,h⟩, (length_append ..).symm⟩

/-- Cut each path at its end of the connector and orient both so that
the possible common vertex lies outside their second pieces.
Crossing the pieces now uses both original paths and the connector twice. -/
private theorem impossibleConnector {u v : V}
    {p : G.Walk a b} {q : G.Walk c d} {s : G.Walk u v}
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hs : s.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ q.support) (huq : u ∉ q.support) (hvp : v ∉ p.support)
    (unique : ∀ ⦃x y⦄, x ∈ p.support ∧ x ∈ q.support → y ∈ p.support ∧ y ∈ q.support → x = y)
    (sp : ∀ y ∈ s.support, y ∈ p.support → y = u)
    (sq : ∀ y ∈ s.support, y ∈ q.support → y = v) : False := by
  obtain ⟨_, _, pl, pr, hpl, hpr, plp, prp, missP, lenp⟩ := splitAvoiding hp.1 hu (fun h => huq h.2) unique
  obtain ⟨_, _, ql, qr, hql, hqr, qlq, qrq, missQ, lenq⟩ := splitAvoiding hq.1 hv (fun h => hvp h.1) unique
  have bound₁ := lengthAcrossConnector hp hpl hs hqr
    (fun y hy hz => sp y hy (plp hz)) (fun y hy hz => sq y hy (qrq hz))
    (fun y hy hz => missQ y hz ⟨plp hy, qrq hz⟩)
  have bound₂ := lengthAcrossConnector hq hql hs.reverse hpr
    (fun y hy hz => sq y (by simpa using hy) (qlq hz))
    (fun y hy hz => sp y (by simpa using hy) (prp hz))
    (fun y hy hz => missP y hz ⟨prp hz, qlq hy⟩)
  rw [length_reverse] at bound₂
  have spos : s.length ≠ 0 := fun h => hvp (eq_of_length_eq_zero h ▸ hu)
  omega

private theorem longestPathsMeet {p : G.Walk a b} {q : G.Walk c d}
    (conn : G.Connected) (hp : IsLongestPath p) (hq : IsLongestPath q) :
    ∃ x ∈ p.support, x ∈ q.support := by
  classical
  by_contra disjoint
  obtain ⟨s₀⟩ := conn a c
  obtain ⟨u,v,s,hs,hu,hv,sp,sq⟩ :=
    trimConnector (A := {x | x ∈ p.support}) (B := {x | x ∈ q.support})
      s₀.toPath.val p.start_mem_support q.start_mem_support
  exact impossibleConnector hp hq (isPath_of_isSubwalk hs s₀.toPath.property) hu hv
    (fun h => disjoint ⟨u,hu,h⟩) (fun h => disjoint ⟨v,h,hv⟩)
    (fun {_ _} h _ => (disjoint ⟨_,h.1,h.2⟩).elim) sp sq

theorem common_of_overlap_le_one [DecidableEq V] {e f : V}
    (conn : G.Connected) {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (small : (p.support.toFinset ∩ q.support.toFinset).card ≤ 1) :
    ∃ x ∈ p.support, x ∈ q.support ∧ x ∈ r.support := by
  by_contra hn
  obtain ⟨u,v,s,hs,hpath,hu,hv,sp,sq⟩ :=
    existsConnector (A := {y | y ∈ p.support}) (B := {y | y ∈ q.support}) r hr.1
      (longestPathsMeet conn hr hp) (longestPathsMeet conn hr hq)
  have sr : s.support ⊆ r.support := by
    rcases hs with hs | hs
    · exact hs.support_subset
    · simpa only [support_reverse, List.reverse_subset] using hs.support_subset
  exact impossibleConnector hp hq hpath hu hv
    (fun h => hn ⟨u,hu,h,sr s.start_mem_support⟩)
    (fun h => hn ⟨v,h,hv,sr s.end_mem_support⟩)
    (fun {_ _} hx hy => Finset.card_le_one.mp small _ (by simpa using hx) _ (by simpa using hy)) sp sq

end

/-- Each pair gives the endpoints of one segment. Parallel segments keep distinct indices. -/
abbrev Layout := List (Nat × Nat)

def consecutive (vs : List Nat) : Layout := vs.zip vs.tail

def tracks (p : List Nat) : Layout :=
  let n := p.length
  consecutive (n :: (List.range n ++ [n+1])) ++ consecutive ((n+2) :: (p ++ [n+3]))

-- A bit present in a route mask marks a traversed segment.
def routeSearch (adj : Nat → List (Nat × Nat)) (start : Nat) :
    Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | d+1, v, visited, used =>
    (if start < v then [used] else []) ++ (adj v).flatMap fun (w,e) =>
      if visited.testBit w || used.testBit e then []
      else routeSearch adj start d w (visited ||| (1 <<< w)) (used ||| (1 <<< e))

def neighbors (edges : Layout) (v : Nat) : List (Nat × Nat) :=
  edges.zipIdx.filterMap fun ((s,t),i) =>
    if s == v then some (t,i) else if t == v then some (s,i) else none

def routes (vertices : Nat) (edges : Layout) : List Nat :=
  let adj := (List.range vertices).map (neighbors edges)
  (List.range vertices).flatMap fun start =>
    routeSearch (fun v => adj[v]?.getD []) start vertices start (1 <<< start) 0

def mask : List Nat → Nat
  | [] => 0
  | e :: es => (1 <<< e) ||| mask es

@[simp] theorem testBit_mask (es : List Nat) (i : Nat) :
    (mask es).testBit i = true ↔ i ∈ es := by
  induction es with
  | nil => simp [mask]
  | cons e es ih => simp only [mask, Nat.one_shiftLeft, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]; tauto

def edgeJoins (edges : Layout) (v w e : Nat) : Prop :=
  edges[e]? = some (v,w) ∨ edges[e]? = some (w,v)

def Follows (edges : Layout) : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | v, (e,w) :: rest => edgeJoins edges v w e ∧ Follows edges w rest

def Traces (edges : Layout) (m : Nat) : Prop :=
  ∃ (s : Nat) (steps : List (Nat × Nat)), Follows edges s steps ∧
    (s :: steps.map Prod.snd).Nodup ∧ (steps.map Prod.fst).Nodup ∧ m = mask (steps.map Prod.fst)

private theorem search_traces {edges : Layout} {adj : Nat → List (Nat × Nat)}
    (hAdj : ∀ v w e, (w,e) ∈ adj v → edgeJoins edges w v e)
    (start : Nat) (depth : Nat) (v used visited : Nat) (steps : List (Nat × Nat))
    (hf : Follows edges v steps) (hv : (v :: steps.map Prod.snd).Nodup)
    (he : (steps.map Prod.fst).Nodup) (hu : used = mask (steps.map Prod.fst))
    (hs : visited = mask (v :: steps.map Prod.snd)) :
    ∀ m ∈ routeSearch adj start depth v visited used, Traces edges m := by
  induction depth generalizing v used visited steps with
  | zero => simp [routeSearch]
  | succ d ih =>
    intro m hm
    rw [routeSearch, List.mem_append] at hm
    rcases hm with hm | hm
    · split at hm
      · simp only [List.mem_singleton] at hm
        exact ⟨v, steps, hf, hv, he, hm.trans hu⟩
      · simp at hm
    · obtain ⟨⟨w,e⟩, hwe, h⟩ := List.mem_flatMap.mp hm
      dsimp only at h
      split at h
      · simp at h
      next hbits =>
        have hw : w ∉ v :: steps.map Prod.snd := by
          intro h
          have := (testBit_mask _ _).2 h
          simp [hs, this] at hbits
        have hne : e ∉ steps.map Prod.fst := by
          intro h
          have := (testBit_mask _ _).2 h
          simp [hu, this] at hbits
        apply ih w _ _ ((e,v)::steps) ⟨hAdj _ _ _ hwe, hf⟩
            (List.nodup_cons.mpr ⟨hw,hv⟩) (List.nodup_cons.mpr ⟨hne,he⟩) _ _ m h
        · simp [hu, mask, Nat.or_comm]
        · simp [hs, mask, Nat.or_comm]

private theorem neighbors_edgeJoins {es : Layout} {v w e : Nat} (h : (w,e) ∈ neighbors es v) :
    edgeJoins es w v e := by
  obtain ⟨⟨⟨a,b⟩,i⟩, hi, h⟩ := List.mem_filterMap.mp h
  have he : es[i]? = some (a,b) := by simpa using List.mem_zipIdx_iff_getElem?.mp hi
  dsimp only at h
  split at h
  · simp_all [edgeJoins]
  · split at h <;> simp_all [edgeJoins]

theorem routes_trace {V : Nat} {es : Layout} {m : Nat} (h : m ∈ routes V es) : Traces es m := by
  obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp h
  apply search_traces (edges := es) (start := s) (steps := []) (m := m) (depth := V)
      (v := s) (used := 0) (visited := 1 <<< s) (adj := fun i =>
        ((List.range V).map (neighbors es))[i]?.getD []) _ trivial (by simp) (by simp) rfl
        (by simp [mask]) hm
  intro v w e h
  by_cases hv : v < V
  · apply neighbors_edgeJoins; simpa [List.getElem?_map, List.getElem?_eq_getElem, hv] using h
  · simp [List.getElem?_eq_none (by simpa using hv : ((List.range V).map (neighbors es)).length ≤ v)] at h
def fullMask (n : Nat) := (1 <<< n) - 1

def longRoutes (p : List Nat) : List Nat :=
  let edges := tracks p
  let paths := routes (p.length+4) edges
  paths.filter fun m => paths.contains (m ^^^ fullMask edges.length)

-- Endpoints on a segment appear in order from its start. Bridge endpoints receive fresh indices.
def splitPoints (n : Nat) (chords : Layout) (order : Nat) (s : Nat) : List Nat :=
  let pts := chords.zipIdx.flatMap fun ((a,b),i) =>
    (if s == a then [n+4+2*i] else []) ++ (if s == b then [n+5+2*i] else [])
  if order.testBit s then pts.reverse else pts

def subdivided (p : List Nat) (chords : Layout) (order : Nat) : Layout :=
  (tracks p).zipIdx.flatMap fun ((a,b),i) =>
    consecutive (a :: (splitPoints p.length chords order i ++ [b]))

def withBridges (p : List Nat) (chords : Layout) (order : Nat) : Layout :=
  subdivided p chords order ++ (List.range chords.length).map fun i =>
    (p.length+4+2*i, p.length+5+2*i)

def liftMask (segments : Nat) (chords : Layout) (m : Nat) : Nat :=
  (List.range segments).foldr (fun s acc =>
    let k := 1 + (splitPoints 0 chords 0 s).length
    (acc <<< k) ||| (if m.testBit s then fullMask k else 0)) 0

-- Reference paths have the edge union u and the doubled edges d, after subdivision.
def addsBridge (paths : List Nat) (bridgePaths : List Nat) (base count u d : Nat) : Bool :=
  bridgePaths.any fun x =>
    let x := x &&& fullMask base
    (x &&& u == x) && (x &&& d == d) &&
      (List.range (1 <<< count)).any fun t =>
        paths.contains ((u ^^^ x) ||| d ||| (t <<< base))

def pairs (xs : List Nat) : List (Nat × Nat) :=
  xs.flatMap fun a => (xs.filter (a < ·)).map fun b => (a,b)

def within (m support : Nat) := m &&& support == m

-- Intervals that hit every longest route have essential first and last labels a,b.
def criticalInterval (p : List Nat) (longs : List Nat) (ab : Nat × Nat) : Bool :=
  let s := (tracks p).length
  let ca := 1 <<< ab.1
  let cb := 1 <<< ab.2
  let cs := [ab]
  let base := s+2
  let paths := routes (p.length+6) (withBridges p cs 0)
  let bridgePaths := paths.filter (fun m => 1 <<< base ≤ m)
  let left := longs.filter fun a => a &&& (ca ||| cb) == ca
  let right := longs.filter fun b => b &&& (ca ||| cb) == cb
  left.all fun a => right.all fun b =>
    let abUnion := a ||| b
    -- A path missing the entire interval, or two replacements that use its positive length.
    (longs.any fun m => within m abUnion && (m &&& (ca ||| cb) == 0)) ||
    addsBridge paths bridgePaths base 1 (liftMask s cs abUnion) (liftMask s cs (a &&& b))

def bridgesContradict (p : List Nat) (cs : Layout) (order : Nat) : Bool :=
  let base := (tracks p).length+2*cs.length
  let paths := routes (p.length+4+2*cs.length) (withBridges p cs order)
  let bridgePaths := paths.filter (fun m => 1 <<< base ≤ m)
  addsBridge paths bridgePaths base cs.length (fullMask base) 0

def chordOrderMasks (a b : Nat × Nat) : List Nat :=
  let common := [a.1,a.2].filter fun s => s == b.1 || s == b.2
  common.foldr (fun i xs => xs ++ xs.map (· ||| (1 <<< i))) [0]

def twoBridges (p : List Nat) : Bool :=
  let n := p.length + 1
  let opposite := (List.range n).flatMap fun a => (List.range n).map fun b => (a,b+n)
  let unresolved := opposite.filter fun a => !(bridgesContradict p [a] 0)
  unresolved.all fun a => unresolved.all fun b =>
    (chordOrderMasks a b).all fun order => bridgesContradict p [a,b] order

/-- Real endpoints contribute one and interior vertices two. The weights add when a segment is split. -/
private def segmentWeight {V : Type*} (node : ℕ → Option V) (edge : ℕ × ℕ) (part : List V) :=
  2 * part.length + (node edge.1).toList.length + (node edge.2).toList.length

private def incident (ends : Nat × Nat) (v : Nat) := ends.1 = v ∨ ends.2 = v

/-- A common vertex or a marked point labels a real vertex. A formal leaf contributes no vertex. -/
structure Embedding {V : Type} (G : SimpleGraph V) (edges : List (Nat × Nat)) (active : Set Nat) where
  node : Nat → Option V
  core : Nat → List V
  segmentChain : ∀ {i a b}, i ∈ active → edges[i]? = some (a,b) →
    ((node a).toList ++ core i ++ (node b).toList).IsChain G.Adj
  nodeUnique : ∀ {i j v}, node i = some v → node j = some v → i = j
  leafIncidence : ∀ {i j : Nat} {e f : Nat × Nat} {v : Nat}, edges[i]? = some e → edges[j]? = some f →
    node v = none → incident e v → incident f v → i = j
  coreNodup : ∀ {i}, i ∈ active → (core i).Nodup
  coresDisjoint : ∀ {i j}, i ∈ active → j ∈ active → i ≠ j → (core i).Disjoint (core j)
  nodeCoreDisjoint : ∀ {i v x}, i ∈ active → node v = some x → x ∉ core i

variable {V : Type} {G : SimpleGraph V} {edges : List (Nat × Nat)} {active : Set Nat}

namespace Embedding

variable (E : Embedding G edges active)

def interior (u i : Nat) : List V :=
  if (edges[i]?.map Prod.fst) = some u then E.core i else (E.core i).reverse

def expansion : Nat → List (Nat × Nat) → List V
  | u, [] => (E.node u).toList
  | u, (i,v) :: rest => (E.node u).toList ++ E.interior u i ++ expansion v rest

private lemma mem_interior {x u i} : x ∈ E.interior u i ↔ x ∈ E.core i := by
  simp only [interior]; split <;> simp

private lemma head_expansion (v : Nat) (rest : List (Nat × Nat)) :
    ∃ tail, E.expansion v rest = (E.node v).toList ++ tail := by
  cases rest with
  | nil => exact ⟨[], by simp [expansion]⟩
  | cons s rest => exact ⟨E.interior v s.1 ++ E.expansion s.2 rest, by simp [expansion]⟩

private lemma chain_oriented {u v i} (ha : i ∈ active)
    (h : edges[i]? = some (u,v) ∨ edges[i]? = some (v,u)) :
    ((E.node u).toList ++ E.interior u i ++ (E.node v).toList).IsChain G.Adj := by
  rcases h with h | h
  · simpa [interior,h] using E.segmentChain ha h
  · by_cases eq : v = u
    · subst v; simpa [interior,h] using E.segmentChain ha h
    · have hrev : ((E.node v).toList ++ E.core i ++ (E.node u).toList).reverse.IsChain G.Adj :=
        List.isChain_reverse.mpr ((E.segmentChain ha h).imp (fun _ _ h' => SimpleGraph.Adj.symm h'))
      cases hu : E.node u <;> cases hv : E.node v <;>
        simpa [interior, h, eq, hu, hv, List.reverse_append, List.append_assoc] using hrev

private theorem chain_expansion {u steps} (follow : Follows edges u steps)
    (use : ∀ s ∈ steps, s.1 ∈ active) (unique : (steps.map Prod.fst).Nodup) :
    (E.expansion u steps).IsChain G.Adj := by
  induction steps generalizing u with
  | nil => cases h : E.node u <;> simp [expansion, h]
  | cons step rest ih =>
    obtain ⟨i,v⟩ := step
    obtain ⟨e, follow⟩ := follow
    have front := E.chain_oriented (use _ (.head _)) e
    cases rest with
    | nil => simpa [expansion] using front
    | cons next more =>
      obtain ⟨j,w⟩ := next
      have neq := (List.nodup_cons.mp unique).1
      have hreal : E.node v ≠ none := by
        intro hnone
        have bad : i = j := by
          rcases e with e | e <;> rcases follow.1 with f | f <;>
            exact E.leafIncidence e f hnone (by simp [incident]) (by simp [incident])
        exact neq (by simp [bad])
      have tail := ih follow (fun s hs => use s (.tail _ hs)) (List.nodup_cons.mp unique).2
      obtain ⟨t, ht⟩ := E.head_expansion v ((j,w) :: more)
      rw [ht] at tail
      simpa only [expansion, List.append_assoc] using
        (show ((E.node u).toList ++ E.interior u i ++ E.expansion v ((j,w) :: more)).IsChain G.Adj by
          rw [ht, ← List.append_assoc]
          exact front.append_overlap tail (by simpa using hreal))

private lemma mem_expansion {u steps x} :
    x ∈ E.expansion u steps ↔
      (∃ i ∈ u :: steps.map Prod.snd, E.node i = some x) ∨
      ∃ i ∈ steps.map Prod.fst, x ∈ E.core i := by
  induction steps generalizing u with
  | nil => simp [expansion, Option.mem_toList]
  | cons s rest ih =>
    obtain ⟨i,v⟩ := s
    simp only [expansion, List.mem_append, Option.mem_toList, mem_interior, ih, List.map_cons,
      List.mem_cons]
    grind

theorem nodup_expansion {u steps} (use : ∀ s ∈ steps, s.1 ∈ active)
    (hu : (u :: steps.map Prod.snd).Nodup) (hi : (steps.map Prod.fst).Nodup) :
    (E.expansion u steps).Nodup := by
  induction steps generalizing u with
  | nil => cases h : E.node u <;> simp [expansion, h]
  | cons s rest ih =>
    obtain ⟨i,v⟩ := s
    have hau : i ∈ active := use _ (.head _)
    have use' : ∀ s ∈ rest, s.1 ∈ active := fun s hs => use s (.tail _ hs)
    have hin := List.nodup_cons.mp hi
    have hun := List.nodup_cons.mp hu
    have hn := ih use' hun.2 hin.2
    have hcore : (E.interior u i).Nodup := by
      unfold interior; split <;> simpa using E.coreNodup hau
    have hncore : ((E.node u).toList ++ E.interior u i).Nodup := by
      rw [List.nodup_append']
      refine ⟨?_, hcore, ?_⟩
      · cases h : E.node u <;> simp
      · intro x hx hy
        exact E.nodeCoreDisjoint hau (Option.mem_toList.mp hx) ((E.mem_interior).mp hy)
    rw [expansion, List.nodup_append']
    refine ⟨hncore, hn, ?_⟩
    intro x hfront htail
    rcases (E.mem_expansion.mp htail) with ⟨j,hj,hnode⟩ | ⟨j,hj,hxj⟩
    · rcases List.mem_append.mp hfront with hx | hx
      · have heq := E.nodeUnique (Option.mem_toList.mp hx) hnode
        exact hun.1 (heq ▸ hj)
      · exact E.nodeCoreDisjoint hau hnode (E.mem_interior.mp hx)
    · have haj : j ∈ active := by
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hj
        exact use' s hs
      rcases List.mem_append.mp hfront with hx | hx
      · exact E.nodeCoreDisjoint haj (Option.mem_toList.mp hx) hxj
      · exact E.coresDisjoint hau haj (fun eq => hin.1 (eq ▸ hj)) (E.mem_interior.mp hx) hxj

def weight (i : Nat) : Nat :=
  segmentWeight E.node (edges[i]?.getD (0,0)) (E.core i)

theorem weight_expansion {u steps} (follow : Follows edges u steps) :
    ((steps.map Prod.fst).map E.weight).sum + (E.node u).toList.length +
        (E.node ((steps.map Prod.snd).getLast?.getD u)).toList.length =
      2 * (E.expansion u steps).length := by
  induction steps generalizing u with
  | nil => simp [expansion]; omega
  | cons s rest ih =>
    obtain ⟨i,v⟩ := s
    have tail := ih follow.2
    have hlen : (E.interior u i).length = (E.core i).length := by
      unfold interior; split <;> simp
    have hw : E.weight i = 2 * (E.core i).length + (E.node u).toList.length +
        (E.node v).toList.length := by
      rcases follow.1 with h | h <;> simp [weight, segmentWeight, h, Nat.add_right_comm]
    have last : ((v :: rest.map Prod.snd).getLast?.getD u) =
        (rest.map Prod.snd).getLast?.getD v := by
      cases rest with
      | nil => simp
      | cons s ss => simp [List.getLast?_eq_some_getLast]
    simp only [List.map_cons, List.sum_cons, last, hw,
      expansion, List.length_append, hlen]
    omega

theorem route_bound {a b : V} {p : G.Walk a b} (hp : IsLongestPath p)
    {u steps} (follow : Follows edges u steps) (use : ∀ s ∈ steps, s.1 ∈ active)
    (hu : (u :: steps.map Prod.snd).Nodup) (hi : (steps.map Prod.fst).Nodup) :
    ((steps.map Prod.fst).map E.weight).sum ≤ 2 * (p.length+1) := by
  have hw := E.weight_expansion follow
  by_cases hn : E.expansion u steps = []
  · rw [hn] at hw; simp only [List.length_nil, Nat.mul_zero] at hw; omega
  · let w := Walk.ofSupport _ hn (E.chain_expansion follow use hi)
    have hs : w.IsPath := by
      simpa only [w, isPath_def, support_ofSupport] using E.nodup_expansion use hu hi
    have hle := hp.2 _ _ w hs
    rw [show w.length = _ from length_ofSupport ..] at hle
    omega

theorem longest_of_weight_eq {a b : V} {p : G.Walk a b} (hp : IsLongestPath p)
    {u steps} (follow : Follows edges u steps) (use : ∀ s ∈ steps, s.1 ∈ active)
    (hu : (u :: steps.map Prod.snd).Nodup) (hi : (steps.map Prod.fst).Nodup)
    (eq : ((steps.map Prod.fst).map E.weight).sum = 2 * (p.length+1)) :
    ∃ (c d : V) (w : G.Walk c d), IsLongestPath w ∧ w.support = E.expansion u steps := by
  have hw := E.weight_expansion follow
  rw [eq] at hw
  have hn : E.expansion u steps ≠ [] := by
    intro he; simp [he] at hw
  let w := Walk.ofSupport _ hn (E.chain_expansion follow use hi)
  have path : w.IsPath := by
    simpa only [w, isPath_def, support_ofSupport] using E.nodup_expansion use hu hi
  refine ⟨_, _, w, ⟨path, ?_⟩, support_ofSupport ..⟩
  intro c d q hq
  have bound := hp.2 c d q hq
  rw [show w.length = _ from length_ofSupport ..]
  omega

end Embedding

private theorem pieces_length {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.splitOnP p).length = (xs.filter p).length + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.splitOnP_cons_eq_if_modifyHead]
    cases h : p x <;> simp [h, ih]

private theorem pieces_flatten {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.splitOnP p).flatten = xs.filter (fun x => !p x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.splitOnP_cons_eq_if_modifyHead]
    cases h : p x
    · obtain ⟨l, ls, heq⟩ := List.exists_cons_of_ne_nil (List.splitOnP_ne_nil p xs)
      simp [h, heq, ← ih]
    · simp [h, ih]

private theorem intersection_order_perm {α : Type*} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) : (xs ∩ ys).Perm (ys ∩ xs) := by
  apply (List.perm_ext_iff_of_nodup (hx.inter ys) (hy.inter xs)).2
  simp [List.mem_inter_iff, and_comm]

private theorem intersection_order_length {α : Type*} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) : (xs ∩ ys).length = (xs.toFinset ∩ ys.toFinset).card := by
  rw [← List.toFinset_inter, List.toFinset_card_of_nodup (hx.inter ys)]

private theorem interiors_nodup {α : Type*} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    ((xs.splitOnP ys.contains ++ ys.splitOnP xs.contains).flatten).Nodup := by
  rw [List.flatten_append, pieces_flatten, pieces_flatten, List.nodup_append]
  refine ⟨hx.filter _, hy.filter _, ?_⟩
  intro x hx y hy hxy
  subst y
  simp at hx hy
  exact hx.2 hy.1

private def weave {α : Type*} (parts : List (List α)) (cuts : List α) : List α :=
  (List.zipWith (· ++ ·) parts (cuts.map (fun x => [x]) ++ [[]])).flatten

private theorem indices_in_order {α : Type*} [DecidableEq α] {xs : List α} (h : xs.Nodup) :
    xs.map (fun x => xs.idxOf x) = List.range xs.length := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simpa using h.idxOf_getElem i (by simpa using hi)

private theorem other_order_indices {α : Type*} [DecidableEq α] {xs ys : List α}
    (h : xs.Nodup) (perm : ys.Perm xs) :
    (ys.map fun x => xs.idxOf x).Perm (List.range xs.length) := by
  rw [← indices_in_order h]
  exact perm.map _
private theorem track_realization {V : Type*} {R : V → V → Prop} (node : ℕ → Option V)
    (first last : ℕ) (order : List ℕ) (cuts : List V) (parts : List (List V))
    (horder : order.map node = cuts.map some) (hlen : parts.length = cuts.length + 1)
    (hchain : ((node first).toList ++ weave parts cuts ++ (node last).toList).IsChain R) :
    let track := consecutive (first :: (order ++ [last]))
    List.Forall₂ (fun e part => ((node e.1).toList ++ part ++ (node e.2).toList).IsChain R)
        track parts ∧
      (track.zipWith (segmentWeight node) parts).sum =
        2 * (weave parts cuts).length + (node first).toList.length + (node last).toList.length := by
  induction order generalizing first cuts parts with
  | nil =>
    cases cuts with
    | cons => simp at horder
    | nil =>
      obtain ⟨part, rfl⟩ : ∃ part, parts = [part] := List.length_eq_one_iff.mp (by simpa using hlen)
      simpa [consecutive, weave, segmentWeight] using hchain
  | cons i order ih =>
    cases cuts with
    | nil => simp at horder
    | cons c cuts =>
      simp only [List.map_cons, List.cons.injEq] at horder
      obtain ⟨hnode, hrest⟩ := horder
      cases parts with
      | nil => simp at hlen
      | cons part parts =>
        have htail : ((node i).toList ++ weave parts cuts ++ (node last).toList).IsChain R := by
          apply hchain.suffix
          simpa [weave, hnode, List.append_assoc] using
            (List.suffix_append ((node first).toList ++ part)
              ([c] ++ weave parts cuts ++ (node last).toList))
        have hhead : ((node first).toList ++ part ++ (node i).toList).IsChain R := by
          apply List.IsChain.left_of_append (l₂ := weave parts cuts ++ (node last).toList)
          simpa [weave, hnode, List.append_assoc] using hchain
        obtain ⟨hparts, hmass⟩ := ih i cuts parts hrest (by simpa using hlen) htail
        change List.Forall₂ _ ((first,i) :: consecutive (i :: (order ++ [last]))) (part :: parts) ∧ _
        refine ⟨.cons hhead hparts, ?_⟩
        change segmentWeight node (first,i) part +
          (List.zipWith (segmentWeight node) (consecutive (i :: (order ++ [last]))) parts).sum = _
        rw [hmass]
        simp [segmentWeight, weave, hnode]
        omega

private theorem indexed_nodes {α : Type*} [DecidableEq α] {xs ys : List α}
    (h : ys ⊆ xs) : (ys.map fun x => xs.idxOf x).map (fun i => xs[i]?) = ys.map some := by
  rw [List.map_map]
  apply List.map_congr_left
  intro y hy
  exact List.getElem?_idxOf (h hy)

private theorem range_nodes {α : Type*} [DecidableEq α] {xs : List α} (h : xs.Nodup) :
    (List.range xs.length).map (fun i => xs[i]?) = xs.map some := by
  rw [← indices_in_order h]
  exact indexed_nodes (fun _ hx => hx)

private def intersectionOrder {V : Type*} [DecidableEq V] (xs ys : List V) : List ℕ :=
  (ys ∩ xs).map fun v => (xs ∩ ys).idxOf v

private def trackParts {V : Type*} [DecidableEq V] (xs ys : List V) : List (List V) :=
  xs.splitOnP ys.contains ++ ys.splitOnP xs.contains

private theorem intersectionOrder_perm {V : Type*} [DecidableEq V] {xs ys : List V}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (intersectionOrder xs ys).Perm (List.range (xs ∩ ys).length) :=
  other_order_indices (hx.inter ys) (intersection_order_perm hy hx)

private theorem tracks_realize {V : Type*} [DecidableEq V] {R : V → V → Prop} {xs ys : List V}
    (hx : xs.Nodup) (hy : ys.Nodup) (hxchain : xs.IsChain R) (hychain : ys.IsChain R) :
    let node := fun i : ℕ => (xs ∩ ys)[i]?
    let edges := tracks (intersectionOrder xs ys)
    let parts := trackParts xs ys
    List.Forall₂ (fun e part => ((node e.1).toList ++ part ++ (node e.2).toList).IsChain R)
        edges parts ∧
      (edges.zipWith (segmentWeight node) parts).sum = 2 * xs.length + 2 * ys.length := by
  let cuts := xs ∩ ys
  let d := ys ∩ xs
  let node := fun i : ℕ => cuts[i]?
  let order := intersectionOrder xs ys
  have perm : d.Perm cuts := intersection_order_perm hy hx
  have hn : order.length = cuts.length := by simpa [order, intersectionOrder, cuts, d] using perm.length_eq
  have hc : weave (xs.splitOnP ys.contains) cuts = xs := List.splitOnP_spec xs
  have hd : weave (ys.splitOnP xs.contains) d = ys := List.splitOnP_spec ys
  have outside (i : ℕ) (h : cuts.length ≤ i) : node i = none :=
    List.getElem?_eq_none h
  have px := track_realization (R := R) node cuts.length (cuts.length+1) (List.range cuts.length)
    cuts (xs.splitOnP ys.contains) (range_nodes (hx.inter ys)) (pieces_length _ _)
    (by simpa [outside _ (le_refl _), outside _ (Nat.le_succ _), hc] using hxchain)
  have qx := track_realization (R := R) node (cuts.length+2) (cuts.length+3) order
    d (ys.splitOnP xs.contains) (indexed_nodes perm.subset) (pieces_length _ _)
    (by simpa [outside _ (by omega : cuts.length ≤ cuts.length+2),
      outside _ (by omega : cuts.length ≤ cuts.length+3), hd] using hychain)
  change List.Forall₂ _ (tracks order) (trackParts xs ys) ∧ _
  dsimp only [tracks, trackParts]
  rw [hn]
  refine ⟨List.rel_append px.1 qx.1, ?_⟩
  rw [List.zipWith_append px.1.length_eq, List.sum_append, px.2, qx.2, hc, hd]
  simp [outside]

private def leafEnds (n : ℕ) (e : ℕ × ℕ) : List ℕ :=
  [e.1,e.2].filter (n ≤ ·)

private theorem leafEnds_track (n first last : ℕ) (order : List ℕ) (h : ∀ i ∈ order, i < n) :
    (consecutive (first :: (order ++ [last]))).flatMap (leafEnds n) =
      [first,last].filter (n ≤ ·) := by
  induction order generalizing first with
  | nil => simp [consecutive, leafEnds]
  | cons i order ih =>
    change leafEnds n (first,i) ++ (consecutive (i :: (order ++ [last]))).flatMap (leafEnds n) = _
    rw [ih i (fun j hj => h j (by simp [hj]))]
    have hi := Nat.not_le.mpr (h i (by simp))
    by_cases hf : n ≤ first <;> simp [leafEnds, hi, hf]

private theorem tracks_leaves {order : List ℕ} (p : order.Perm (List.range order.length)) :
    ((tracks order).flatMap (leafEnds order.length)).Nodup := by
  simp only [tracks, List.flatMap_append]
  rw [leafEnds_track _ _ _ _ (by simp), leafEnds_track _ _ _ _ (fun i hi => List.mem_range.mp (p.subset hi))]
  simp

private theorem indexed_node_injective {V : Type*} {cuts : List V} (hn : cuts.Nodup)
    {i j : ℕ} {v : V} (hi : cuts[i]? = some v) (hj : cuts[j]? = some v) : i = j := by
  obtain ⟨hi', hvi⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', hvj⟩ := List.getElem?_eq_some_iff.mp hj
  exact hn.getElem_inj_iff.mp (hvi.trans hvj.symm)

private def atPart {V : Type*} (parts : List (List V)) (i : ℕ) := parts[i]?.getD []

private theorem atPart_mem {V : Type*} {parts : List (List V)} {i : ℕ} {x : V}
    (h : x ∈ atPart parts i) : i < parts.length ∧ atPart parts i ∈ parts := by
  by_cases hi : i < parts.length
  · exact ⟨hi, by simp [atPart, List.getElem?_eq_getElem hi]⟩
  · simp [atPart, List.getElem?_eq_none (by omega : parts.length ≤ i)] at h

private theorem atPart_nodup {V : Type*} {parts : List (List V)}
    (hn : parts.flatten.Nodup) (i : ℕ) : (atPart parts i).Nodup := by
  by_cases hi : i < parts.length
  · simpa [atPart, List.getElem?_eq_getElem hi] using (List.nodup_flatten.mp hn).1 _ (List.getElem_mem hi)
  · simp [atPart, List.getElem?_eq_none (by omega : parts.length ≤ i)]

private theorem atPart_disjoint {V : Type*} {parts : List (List V)}
    (hn : parts.flatten.Nodup) {i j : ℕ} (h : i ≠ j) :
    (atPart parts i).Disjoint (atPart parts j) := by
  suffices ordered : ∀ {i j}, i < j → (atPart parts i).Disjoint (atPart parts j) by
    rcases lt_or_gt_of_ne h with h | h
    · exact ordered h
    · exact (ordered h).symm
  intro i j hij x hxi hxj
  have hi := (atPart_mem hxi).1
  have hj := (atPart_mem hxj).1
  have dis := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hn).2 i j hi hj hij
  exact dis (by simpa [atPart, List.getElem?_eq_getElem hi] using hxi)
    (by simpa [atPart, List.getElem?_eq_getElem hj] using hxj)

private theorem mem_trackParts {V : Type*} [DecidableEq V] {xs ys : List V} {x : V} :
    x ∈ (trackParts xs ys).flatten ↔ (x ∈ xs ∧ x ∉ ys) ∨ (x ∈ ys ∧ x ∉ xs) := by
  simp [trackParts, pieces_flatten]

private def pairEmbedding {V : Type} [DecidableEq V] {G : SimpleGraph V} {xs ys : List V}
    (hx : xs.Nodup) (hy : ys.Nodup) (hxchain : xs.IsChain G.Adj) (hychain : ys.IsChain G.Adj) :
    Embedding G (tracks (intersectionOrder xs ys)) Set.univ where
  node i := (xs ∩ ys)[i]?
  core := atPart (trackParts xs ys)
  segmentChain := by
    intro i a b _ hi
    have H := (tracks_realize hx hy hxchain hychain).1
    obtain ⟨hi, hpair⟩ := List.getElem?_eq_some_iff.mp hi
    have hj : i < (trackParts xs ys).length := H.length_eq ▸ hi
    simpa [atPart, List.getElem?_eq_getElem hj, List.get_eq_getElem, hpair] using
      H.get hi hj
  nodeUnique := indexed_node_injective (hx.inter ys)
  leafIncidence := by
    intro i j e f v hi hj hnone he hf
    let edges := tracks (intersectionOrder xs ys)
    let n := (intersectionOrder xs ys).length
    have hp := intersectionOrder_perm hx hy
    have hn : n = (xs ∩ ys).length := by simpa [n] using hp.length_eq
    have leaves := tracks_leaves (show (intersectionOrder xs ys).Perm (List.range n) by simpa [hn] using hp)
    change (edges.flatMap (leafEnds n)).Nodup at leaves
    have hnv : n ≤ v := by simpa [hn] using List.getElem?_eq_none_iff.mp hnone
    have getLeaf {k : ℕ} {ends : ℕ × ℕ} (hk : edges[k]? = some ends) (h : incident ends v) :
        v ∈ atPart (edges.map (leafEnds n)) k := by
      simp only [atPart, List.getElem?_map, hk, Option.map_some, Option.getD_some, leafEnds, List.mem_filter]
      exact ⟨by simpa [incident, eq_comm] using h, by simpa using hnv⟩
    by_contra hij
    exact atPart_disjoint (parts := edges.map (leafEnds n)) leaves hij
      (getLeaf hi he) (getLeaf hj hf)
  coreNodup := fun {i} _ => atPart_nodup (interiors_nodup hx hy) i
  coresDisjoint := fun _ _ h => atPart_disjoint (interiors_nodup hx hy) h
  nodeCoreDisjoint := by
    intro i v x _ hv hpart
    have hxv := List.mem_of_getElem? hv
    have hboth := List.mem_inter_iff.mp hxv
    have huniq := mem_trackParts.mp (List.mem_flatten.mpr ⟨_, (atPart_mem hpart).2, hpart⟩)
    grind

private noncomputable def interiorLabel {V : Type*} (parts : List (List V)) (v : V) : Option ℕ := by
  classical
  exact if h : ∃ i, v ∈ atPart parts i then some h.choose else none

private theorem interiorLabel_some {V : Type*} {parts : List (List V)} (hn : parts.flatten.Nodup)
    {v : V} {i : ℕ} : interiorLabel parts v = some i ↔ v ∈ atPart parts i := by
  classical
  unfold interiorLabel
  split
  next h =>
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hi
      by_contra hne
      exact atPart_disjoint hn hne h.choose_spec hi
  next h =>
    constructor
    · intro heq; cases heq
    · intro hi; exact (h ⟨i,hi⟩).elim

private theorem pair_node_off_third {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {xs ys zs : List V} (hx : xs.Nodup) (hy : ys.Nodup)
    (cx : xs.IsChain G.Adj) (cy : ys.IsChain G.Adj)
    (avoid : ¬∃ v, v ∈ xs ∧ v ∈ ys ∧ v ∈ zs) {v : V} (hv : v ∈ zs) (i : ℕ) :
    (pairEmbedding hx hy cx cy).node i ≠ some v := by
  intro hi
  have h := List.mem_inter_iff.mp (List.mem_of_getElem? hi)
  exact avoid ⟨v,h.1,h.2,hv⟩

private theorem pairEmbedding_total {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {xs ys : List V} (hx : xs.Nodup) (hy : ys.Nodup)
    (cx : xs.IsChain G.Adj) (cy : ys.IsChain G.Adj) :
    ((List.range (tracks (intersectionOrder xs ys)).length).map
      (pairEmbedding hx hy cx cy).weight).sum = 2*xs.length + 2*ys.length := by
  let edges := tracks (intersectionOrder xs ys)
  let parts := trackParts xs ys
  let node := fun i : ℕ => (xs ∩ ys)[i]?
  obtain ⟨chains,total⟩ := tracks_realize hx hy cx cy
  rw [← total]
  apply congrArg List.sum
  change (List.range edges.length).map _ = List.zipWith (segmentWeight node) edges parts
  have hlen : edges.length = parts.length := chains.length_eq
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  have he : i < edges.length := by simpa using hi
  have hpart : i < parts.length := hlen ▸ he
  simp [List.getElem_zipWith, Embedding.weight, pairEmbedding, edges, parts, segmentWeight, node,
    atPart, List.getElem?_eq_getElem (show i < (tracks (intersectionOrder xs ys)).length from he),
    List.getElem?_eq_getElem (show i < (trackParts xs ys).length from hpart)]

private theorem interiorLabel_bound {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {xs ys : List V} (hx : xs.Nodup) (hy : ys.Nodup) (cx : xs.IsChain G.Adj)
    (cy : ys.IsChain G.Adj) {i : ℕ} {v : V} (h : interiorLabel (trackParts xs ys) v = some i) :
    i < (tracks (intersectionOrder xs ys)).length := by
  rw [(tracks_realize hx hy cx cy).1.length_eq]
  exact (atPart_mem ((interiorLabel_some (interiors_nodup hx hy)).1 h)).1

private def emptyEnds {V : Type} (node : Nat → Option V) (ab : Nat × Nat) :=
  [ab.1, ab.2].filter (fun i => (node i).isNone)

private theorem consecutive_emptyEnds {V : Type} (node : Nat → Option V) (u v : Nat)
    (marks : List Nat) (real : ∀ i ∈ marks, (node i).isSome) :
    (consecutive (u :: marks ++ [v])).flatMap (emptyEnds node) = emptyEnds node (u,v) := by
  induction marks generalizing u with
  | nil => simp [consecutive]
  | cons m ms ih =>
    have h := ih m (fun i hi => real i (.tail _ hi))
    change emptyEnds node (u,m) ++ (consecutive (m :: ms ++ [v])).flatMap _ = _
    rw [h]
    have hm := real m (.head _)
    cases e : node m <;> cases eu : node u <;> simp_all [emptyEnds, List.filter_cons]

private theorem leaves_unique {V : Type} {node : Nat → Option V} {edges : Layout}
    (h : (edges.flatMap (emptyEnds node)).Nodup) {i j : Nat} {e f : Nat × Nat} {v : Nat}
    (ei : edges[i]? = some e) (ej : edges[j]? = some f) (hn : node v = none)
    (he : incident e v) (hf : incident f v) : i = j := by
  have hh : ((edges.map (emptyEnds node)).flatten).Nodup := by simpa [List.flatMap_def] using h
  have a := (List.nodup_flatten.mp hh).2
  obtain ⟨il,ri⟩ := List.getElem?_eq_some_iff.mp ei
  obtain ⟨jl,rj⟩ := List.getElem?_eq_some_iff.mp ej
  have vi : v ∈ emptyEnds node e := by
    simp only [emptyEnds, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, hn, Option.isNone_none, and_true]
    exact he.imp Eq.symm Eq.symm
  have vj : v ∈ emptyEnds node f := by
    simp only [emptyEnds, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, hn, Option.isNone_none, and_true]
    exact hf.imp Eq.symm Eq.symm
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have d := List.pairwise_iff_getElem.mp a i j (by simpa using il) (by simpa using jl) lt
    simp [ri,rj] at d
    exact d vi vj
  · have d := List.pairwise_iff_getElem.mp a j i (by simpa using jl) (by simpa using il) gt
    simp [ri,rj] at d
    exact d vj vi

private def extendedNode {V : Type} (node : Nat → Option V) (offset : Nat)
    (points : List V) (i : Nat) : Option V :=
  if i < offset then node i else points[i-offset]?

private theorem extendedNode_unique {V : Type} {node : Nat → Option V} {offset : Nat}
    {points : List V} (unique : ∀ {i j x}, node i = some x → node j = some x → i = j)
    (fresh : ∀ x ∈ points, ∀ i, node i ≠ some x) (distinct : points.Nodup)
    {i j x} (hi : extendedNode node offset points i = some x)
    (hj : extendedNode node offset points j = some x) : i = j := by
  unfold extendedNode at hi hj
  split at hi <;> split at hj
  · exact unique hi hj
  · exact (fresh x (List.mem_of_getElem? hj) i hi).elim
  · exact (fresh x (List.mem_of_getElem? hi) j hj).elim
  · obtain ⟨bi,ei⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨bj,ej⟩ := List.getElem?_eq_some_iff.mp hj
    have e := (distinct.getElem_inj_iff (i := i-offset) (j := j-offset) (hi := bi) (hj := bj)).mp (ei.trans ej.symm)
    omega

def maskWeight (w : ℕ → ℕ) (N m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, if m.testBit i then w i else 0

private lemma maskWeight_eq_sum (w : ℕ → ℕ) {N m : ℕ} {es : List ℕ}
    (distinct : es.Nodup) (bounded : ∀ i ∈ es, i < N)
    (bits : ∀ i, m.testBit i ↔ i ∈ es) :
    maskWeight w N m = (es.map w).sum := by
  unfold maskWeight
  rw [← Finset.sum_filter, ← List.sum_toFinset w distinct]
  congr 1
  ext i
  simp [bits, and_iff_right_of_imp (bounded i)]

@[simp] private lemma fullMask_bit (n i : ℕ) : (fullMask n).testBit i = decide (i < n) := by
  simp [fullMask, Nat.shiftLeft_eq]

private lemma union_and_weight (w : ℕ → ℕ) (N a b : ℕ) :
    maskWeight w N (a ||| b) + maskWeight w N (a &&& b) =
      maskWeight w N a + maskWeight w N b := by
  simp only [maskWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb]

private lemma complement_weight (w : ℕ → ℕ) (N a : ℕ) :
    maskWeight w N a + maskWeight w N (a ^^^ fullMask N) = maskWeight w N (fullMask N) := by
  simp only [maskWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : a.testBit i <;> simp [h, Finset.mem_range.mp hi]

private lemma longRoute_weight (w : ℕ → ℕ) {p : List ℕ} {m L : ℕ}
    (hm : m ∈ longRoutes p)
    (valid : ∀ r ∈ routes (p.length+4) (tracks p), maskWeight w (tracks p).length r ≤ L)
    (total : maskWeight w (tracks p).length (fullMask (tracks p).length) = 2*L) :
    maskWeight w (tracks p).length m = L := by
  have ⟨left, right⟩ := List.mem_filter.mp hm
  simp only [List.contains_iff_mem] at right
  have := valid _ left
  have := valid _ right
  have := complement_weight w (tracks p).length m
  omega

private lemma addsBridge_heavier (w : ℕ → ℕ) {paths bridgePaths : List ℕ} {N base count u d : ℕ}
    (ok : addsBridge paths bridgePaths base count u d)
    (positive : ∀ x ∈ bridgePaths, ∃ i < N, base ≤ i ∧ x.testBit i ∧ 0 < w i) :
    ∃ x ∈ bridgePaths, ∃ y ∈ paths,
      (∀ i < base, x.testBit i → u.testBit i) ∧
      (∀ i < base, y.testBit i → u.testBit i) ∧
      maskWeight w N u + maskWeight w N d < maskWeight w N x + maskWeight w N y := by
  obtain ⟨x, hx, valid⟩ := List.any_eq_true.mp ok
  let subset := x &&& fullMask base
  change (subset &&& u == subset && (subset &&& d == d) && _) = true at valid
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.contains_iff_mem] at valid
  obtain ⟨⟨hsu, hds⟩, t, _, ht⟩ := valid
  let y := (u ^^^ subset) ||| d ||| (t <<< base)
  refine ⟨x, hx, y, ht, ?_, ?_, ?_⟩
  · intro i hi hxbit
    have hu := congrArg (·.testBit i) hsu
    simpa [subset, Nat.testBit_and, hxbit, hi] using hu
  · intro i hi hy
    have hu := congrArg (·.testBit i) hsu
    have hd := congrArg (·.testBit i) hds
    simp only [subset, Nat.testBit_and, fullMask_bit, decide_eq_true hi, Bool.and_true] at hu hd
    by_contra! h
    simp [y, subset, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, h, hi, Nat.not_le.mpr hi] at hy
    simp [h] at hu
    simp_all
  have cover (i : ℕ) :
      (if u.testBit i then w i else 0) + (if d.testBit i then w i else 0) ≤
      (if x.testBit i then w i else 0) + (if y.testBit i then w i else 0) := by
    have hu := congrArg (·.testBit i) hsu
    have hd := congrArg (·.testBit i) hds
    simp only [subset, Nat.testBit_and, fullMask_bit] at hu
    simp only [subset, Nat.testBit_and, fullMask_bit] at hd
    dsimp [y, subset]
    cases hx' : x.testBit i <;> cases hu' : u.testBit i <;> cases hd' : d.testBit i <;>
      by_cases hib : i < base <;> simp_all [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  obtain ⟨i, hi, hib, hxbit, hipos⟩ := positive x hx
  have strict :
      (if u.testBit i then w i else 0) + (if d.testBit i then w i else 0) <
      (if x.testBit i then w i else 0) + (if y.testBit i then w i else 0) := by
    have hd := congrArg (·.testBit i) hds
    have lt : ¬ i < base := by omega
    simp only [subset, Nat.testBit_and, fullMask_bit] at hd
    dsimp [y, subset]
    cases hu' : u.testBit i <;> cases hd' : d.testBit i <;>
      simp_all [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    all_goals omega
  simp only [maskWeight, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun j _ ↦ cover j) ⟨i, Finset.mem_range.mpr hi, strict⟩

private lemma bridge_positive_bit (w : ℕ → ℕ) {N base x : ℕ}
    (usesBridge : 1 <<< base ≤ x) (bounds : ∀ i, x.testBit i → i < N)
    (positive : ∀ i, base ≤ i → i < N → 0 < w i) :
    ∃ i < N, base ≤ i ∧ x.testBit i ∧ 0 < w i := by
  simp only [Nat.shiftLeft_eq, one_mul] at usesBridge
  have hn : x ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) usesBridge).ne'
  have bit := Nat.testBit_log2 hn
  have upper := bounds _ bit
  have lower := (Nat.le_log2 hn).mpr usesBridge
  exact ⟨x.log2, upper, lower, bit, positive _ lower upper⟩

/-- If all available routes in the reference edges satisfy the longest-path bound,
two candidate replacements cannot cover the reference edges with a positive extra traversal. -/
private lemma addsBridge_impossible (w : ℕ → ℕ) {paths : List ℕ} {N base count u d L : ℕ}
    (bounds : ∀ x ∈ paths, ∀ i, x.testBit i → i < N)
    (positive : ∀ i, base ≤ i → i < N → 0 < w i)
    (valid : ∀ m ∈ paths, (∀ i < base, m.testBit i → u.testBit i) → maskWeight w N m ≤ L)
    (reference : 2*L ≤ maskWeight w N u + maskWeight w N d) :
    ¬addsBridge paths (paths.filter (fun m ↦ 1 <<< base ≤ m)) base count u d := by
  intro ok
  obtain ⟨x, hx, y, hy, hxU, hyU, heavier⟩ := addsBridge_heavier w ok (fun m hm ↦
    bridge_positive_bit w (by simpa using (List.mem_filter.mp hm).2)
      (bounds m (List.mem_filter.mp hm).1) positive)
  have := valid x (List.mem_filter.mp hx).1 hxU
  have := valid y hy hyU
  omega

private lemma fullMask_weight (w : ℕ → ℕ) {N base : ℕ} (h : base ≤ N) :
    maskWeight w N (fullMask base) = ∑ i ∈ Finset.range base, w i := by
  unfold maskWeight
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, fullMask_bit, decide_eq_true_eq]
  omega

@[simp] private lemma zeroMask_weight (w : ℕ → ℕ) (N : ℕ) : maskWeight w N 0 = 0 := by
  simp [maskWeight]

private abbrev Piece (V : Type) := (Nat × Nat) × List V

private def pieceWeight {V : Type} (node : Nat → Option V) (w : Piece V) : Nat :=
  segmentWeight node w.1 w.2

private def pieceChain {V : Type} (G : SimpleGraph V) (node : Nat → Option V) (w : Piece V) : Prop :=
  ((node w.1.1).toList ++ w.2 ++ (node w.1.2).toList).IsChain G.Adj

-- Each marked vertex becomes a shared endpoint of its two neighboring pieces.
private theorem splitSegment {V : Type} {G : SimpleGraph V} (node : Nat → Option V) (get : Nat → V)
    (a b : Nat) (marks : List Nat) (xs : List V) (marked : ∀ i ∈ marks, node i = some (get i))
    (ordered : (marks.map get).Sublist xs)
    (chain : pieceChain G node ((a,b),xs)) :
    ∃ row : List (Piece V),
      row.map Prod.fst = (a :: (marks ++ [b])).zip (marks ++ [b]) ∧
      (row.flatMap Prod.snd ++ marks.map get).Perm xs ∧
      (∀ w ∈ row, pieceChain G node w) ∧
      (row.map (pieceWeight node)).sum = pieceWeight node ((a,b),xs) := by
  induction marks generalizing a xs with
  | nil => exact ⟨[((a,b),xs)], by simp, by simp, by simpa, by simp⟩
  | cons m ms ih =>
    obtain ⟨pre, rest, eq, tailSub⟩ :
        ∃ pre rest, xs = pre ++ get m :: rest ∧ (ms.map get).Sublist rest := by
      obtain ⟨l, r, rfl, hm, ht⟩ := List.cons_sublist_iff.mp ordered
      obtain ⟨pre, mid, rfl⟩ := List.append_of_mem hm
      exact ⟨pre, mid ++ r, by simp, ht.trans (List.sublist_append_right ..)⟩
    subst xs
    have hm := marked m (.head _)
    change ((node a).toList ++ (pre ++ get m :: rest) ++ (node b).toList).IsChain G.Adj at chain
    have hc₁ : pieceChain G node ((a,m),pre) := by
      change ((node a).toList ++ pre ++ (node m).toList).IsChain G.Adj
      rw [hm, Option.toList_some]
      apply List.IsChain.left_of_append (l₂ := rest ++ (node b).toList)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using chain
    have hc₂ : pieceChain G node ((m,b),rest) := by
      change ((node m).toList ++ rest ++ (node b).toList).IsChain G.Adj
      rw [hm, Option.toList_some]
      apply List.IsChain.right_of_append (l₁ := (node a).toList ++ pre)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using chain
    obtain ⟨row, he, hp, hc, hw⟩ := ih m rest (fun i hi ↦ marked i (.tail _ hi)) tailSub hc₂
    refine ⟨((a,m),pre) :: row, by simp [he], ?_, by simpa [hc₁] using hc, ?_⟩
    · simp only [List.flatMap_cons, List.map_cons, List.append_assoc]
      apply List.Perm.append_left
      exact (List.perm_middle (a := get m)).trans (hp.cons (get m))
    · simp only [List.map_cons, List.sum_cons, hw]
      simp only [pieceWeight, segmentWeight, List.length_append, List.length_cons, hm, Option.toList_some, List.length_nil]
      omega

private def pieceCore {V : Type} (ws : List (Piece V)) (i : Nat) : List V :=
  (ws[i]?.map Prod.snd).getD []

private def ghostLeaves {V : Type} (node : Nat → Option V) (edges : List (Nat × Nat)) :=
  ∀ {i j : Nat} {e f : Nat × Nat} {v : Nat}, edges[i]? = some e → edges[j]? = some f →
    node v = none → incident e v → incident f v → i = j

private def embeddingOfPieces {V : Type} {G : SimpleGraph V} (node : Nat → Option V)
    (ws : List (Piece V)) (hchain : ∀ w ∈ ws, pieceChain G node w)
    (unique : ∀ {i j v}, node i = some v → node j = some v → i = j)
    (leaves : ghostLeaves node (ws.map Prod.fst))
    (distinct : (ws.flatMap Prod.snd).Nodup)
    (nofixed : ∀ w ∈ ws, ∀ {i x}, node i = some x → x ∉ w.2) :
    Embedding G (ws.map Prod.fst) Set.univ where
  node := node
  core := pieceCore ws
  segmentChain := by
    intro i a b _ he
    rw [List.getElem?_map] at he
    obtain ⟨⟨⟨u,v⟩,xs⟩, h, hends⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hends
    simpa [pieceCore, h, pieceChain] using hchain _ (List.mem_of_getElem? h)
  nodeUnique := unique
  leafIncidence := leaves
  coreNodup := by
    intro i _
    cases h : ws[i]? with
    | none => simp [pieceCore, h]
    | some w => simpa [pieceCore, h] using (List.nodup_flatMap.mp distinct).1 w (List.mem_of_getElem? h)
  coresDisjoint := by
    intro i j _ _ h
    have forward {i j : Nat} (h : i < j) : (pieceCore ws i).Disjoint (pieceCore ws j) := by
      by_cases hj : j < ws.length
      · have hi : i < ws.length := h.trans hj
        have := (List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp distinct).2) i j hi hj h
        simpa [pieceCore, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this
      · simp [pieceCore, List.getElem?_eq_none (Nat.le_of_not_gt hj)]
    rcases lt_or_gt_of_ne h with h | h
    · exact forward h
    · exact (forward h).symm
  nodeCoreDisjoint := by
    intro i v x _ hv
    cases h : ws[i]? with
    | none => simp [pieceCore,h]
    | some w => simpa [pieceCore,h] using nofixed w (List.mem_of_getElem? h) hv

private def splitLayout (edges : List (Nat × Nat)) (marks : Nat → List Nat) : List (Nat × Nat) :=
  edges.zipIdx.flatMap fun (e,i) => (e.1 :: (marks i ++ [e.2])).zip (marks i ++ [e.2])

/-- Split the original segments at the connector endpoints, preserving their total weights. -/
private theorem splitAllSegments {V : Type} {G : SimpleGraph V} {edges : List (Nat × Nat)}
    (E : Embedding G edges Set.univ) (node : Nat → Option V) (get : Nat → V) (marks : Nat → List Nat)
    (ends : ∀ i : Fin edges.length, node edges[i].1 = E.node edges[i].1 ∧ node edges[i].2 = E.node edges[i].2)
    (marked : ∀ i : Fin edges.length, ∀ n ∈ marks i, node n = some (get n))
    (ordered : ∀ i : Fin edges.length, ((marks i).map get).Sublist (E.core i))
    (origin : ∀ {n x}, node n = some x → E.node n = some x ∨ ∃ i : Fin edges.length, n ∈ marks i)
    (unique : ∀ {i j v}, node i = some v → node j = some v → i = j)
    (leaves : ghostLeaves node (splitLayout edges marks)) :
    ∃ (R : Embedding G (splitLayout edges marks) Set.univ) (row : Fin edges.length → List (Piece V)),
      R.node = node ∧ R.core = pieceCore (List.ofFn row).flatten ∧
      (List.ofFn row).flatten.map Prod.fst = splitLayout edges marks ∧
      ∀ i : Fin edges.length,
        (row i).map Prod.fst = (edges[i].1 :: (marks i ++ [edges[i].2])).zip (marks i ++ [edges[i].2]) ∧
        ((row i).flatMap Prod.snd ++ (marks i).map get).Perm (E.core i) ∧
        ((row i).map (pieceWeight node)).sum = pieceWeight E.node (edges[i], E.core i) := by
  classical
  have split (i : Fin edges.length) := splitSegment (G := G) node get edges[i].1 edges[i].2
    (marks i) (E.core i) (marked i) (ordered i) (by
      have h := E.segmentChain (i := i.val) (a := edges[i].1) (b := edges[i].2) (by trivial)
        (by simp)
      simpa only [pieceChain, (ends i).1, (ends i).2] using h)
  choose row he hp hc hw using split
  let ws := (List.ofFn row).flatten
  have edgeMap : ws.map Prod.fst = splitLayout edges marks := by
    unfold ws splitLayout
    rw [List.map_flatten, List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simpa using he ⟨i, by simpa using hi⟩
  have sub (i : Fin edges.length) : (row i).flatMap Prod.snd ⊆ E.core i :=
    fun _ h ↦ (hp i).mem_iff.mp (List.mem_append_left _ h)
  have noMark (i : Fin edges.length) :
      ((row i).flatMap Prod.snd).Disjoint ((marks i).map get) :=
    ((hp i).nodup_iff.mpr (E.coreNodup (by trivial))).disjoint
  have hdistinct : (ws.flatMap Prod.snd).Nodup := by
    change ((List.ofFn row).flatten.flatMap Prod.snd).Nodup
    rw [List.flatten_eq_flatMap, List.flatMap_assoc]
    apply List.nodup_flatMap.mpr
    constructor
    · intro r hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      exact ((hp i).nodup_iff.mpr (E.coreNodup (by trivial))).of_append_left
    · apply List.pairwise_ofFn.mpr
      intro i j hij x hxi hxj
      exact E.coresDisjoint (i := i.val) (j := j.val) (by trivial) (by trivial) (Nat.ne_of_lt hij)
        (sub i hxi) (sub j hxj)
  have locate {w : Piece V} (h : w ∈ ws) : ∃ i, w ∈ row i := by
    obtain ⟨r, hr, hw⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨i, hw⟩
  have nonodes : ∀ w ∈ ws, ∀ {n x}, node n = some x → x ∉ w.2 := by
    intro w h n x hx hxw
    obtain ⟨i, hi⟩ := locate h
    have hxi : x ∈ (row i).flatMap Prod.snd := List.mem_flatMap.mpr ⟨w,hi,hxw⟩
    rcases origin hx with old | ⟨j,hj⟩
    · exact E.nodeCoreDisjoint (i := i.val) (by trivial) old (sub i hxi)
    · have hnx := Option.some.inj (hx.symm.trans (marked j n hj))
      have hmem : x ∈ (marks j).map get := hnx ▸ List.mem_map_of_mem hj
      by_cases h : i = j
      · exact noMark i hxi (h ▸ hmem)
      · exact E.coresDisjoint (i := i.val) (j := j.val) (by trivial) (by trivial) (fun he ↦ h (Fin.ext he))
          (sub i hxi) ((ordered j).subset hmem)
  let R := embeddingOfPieces node ws (fun w h ↦ by
    obtain ⟨i,hi⟩ := locate h
    exact hc i w hi) unique (edgeMap ▸ leaves) hdistinct nonodes
  have keep {es₁ es₂ : List (Nat × Nat)} (h : es₁ = es₂) (S : Embedding G es₁ Set.univ) :
      (h ▸ S : Embedding G es₂ Set.univ).node = S.node ∧ (h ▸ S : Embedding G es₂ Set.univ).core = S.core := by
    cases h
    exact ⟨rfl,rfl⟩
  exact ⟨edgeMap ▸ R, row, (keep edgeMap R).1, (keep edgeMap R).2, edgeMap, fun i ↦ ⟨he i, hp i, by
    simpa only [pieceWeight, segmentWeight, (ends i).1, (ends i).2] using hw i⟩⟩

private theorem pieceWeights_eq {V : Type} {G : SimpleGraph V} {edges : List (Nat × Nat)}
    {active : Set Nat} (R : Embedding G edges active) (ws : List (Piece V))
    (hedges : ws.map Prod.fst = edges) (hcore : R.core = pieceCore ws) :
    ws.map (pieceWeight R.node) = (List.range edges.length).map R.weight := by
  subst edges
  apply List.ext_getElem
  · simp
  · intro j hleft hright
    have hj : j < ws.length := by simpa using hleft
    simp [Embedding.weight, pieceWeight, hcore, pieceCore, List.getElem?_map, List.getElem?_eq_getElem hj]

private theorem pieceWeight_original {V : Type} {G : SimpleGraph V} {edges : List (Nat × Nat)}
    {active : Set Nat} (E : Embedding G edges active) (i : Fin edges.length) :
    pieceWeight E.node (edges[i], E.core i) = E.weight i := by
  simp [pieceWeight, Embedding.weight]

private theorem track_ends_bound {order : List ℕ} (p : order.Perm (List.range order.length))
    {e : ℕ × ℕ} (he : e ∈ tracks order) : e.1 < order.length+4 ∧ e.2 < order.length+4 := by
  have within {xs : List ℕ} (h : ∀ i ∈ xs, i < order.length+4) (he : e ∈ consecutive xs) :
      e.1 < order.length+4 ∧ e.2 < order.length+4 := by
    obtain ⟨hl,hr⟩ := List.of_mem_zip he
    exact ⟨h _ hl,h _ (List.mem_of_mem_tail hr)⟩
  rcases List.mem_append.mp he with left | right
  · apply within (he := left)
    simp; omega
  · apply within (he := right)
    intro i hi
    simp at hi
    rcases hi with rfl | hi | rfl
    · omega
    · have h := List.mem_range.mp (p.subset hi); omega
    · omega

private theorem mem_splitPoints {n mask s mark : ℕ} {chords : Layout} :
    mark ∈ splitPoints n chords mask s ↔
      ∃ (e : ℕ × ℕ) (j : ℕ), chords[j]? = some e ∧
        ((s = e.1 ∧ mark = n+4+2*j) ∨ (s = e.2 ∧ mark = n+5+2*j)) := by
  unfold splitPoints
  split <;> simp only [List.mem_reverse, List.mem_flatMap]
  all_goals
    constructor
    · rintro ⟨⟨⟨a,b⟩,j⟩,hmem,ht⟩
      refine ⟨(a,b),j,List.mk_mem_zipIdx_iff_getElem?.mp hmem, ?_⟩
      split_ifs at ht <;> simp_all
    · rintro ⟨⟨a,b⟩,j,hmem,ht⟩
      refine ⟨((a,b),j), List.mk_mem_zipIdx_iff_getElem?.mpr hmem, ?_⟩
      split_ifs <;> simp_all

private theorem splitPoints_range {n mask s mark : ℕ} {cs : Layout}
    (h : mark ∈ splitPoints n cs mask s) : n+4 ≤ mark ∧ mark < n+4+2*cs.length := by
  obtain ⟨e,j,he,hm⟩ := mem_splitPoints.mp h
  obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp he
  rcases hm with h | h <;> omega

private theorem splitPoints_cover {n mask bound mark : ℕ} {cs : Layout}
    (hcs : ∀ e ∈ cs, e.1 < bound ∧ e.2 < bound) (low : n+4 ≤ mark) (high : mark < n+4+2*cs.length) :
    ∃ i : Fin bound, mark ∈ splitPoints n cs mask i := by
  let j := (mark-(n+4))/2
  have hj : j < cs.length := by dsimp [j]; omega
  let e := cs[j]
  have he : cs[j]? = some e := List.getElem?_eq_getElem hj
  have hb := hcs e (List.getElem_mem hj)
  rcases Nat.mod_two_eq_zero_or_one (mark-(n+4)) with even | odd
  · exact ⟨⟨e.1,hb.1⟩,mem_splitPoints.mpr ⟨e,j,he,.inl ⟨rfl, by dsimp [j]; omega⟩⟩⟩
  · exact ⟨⟨e.2,hb.2⟩,mem_splitPoints.mpr ⟨e,j,he,.inr ⟨rfl, by dsimp [j]; omega⟩⟩⟩

private def pointValue {V : Type} (base : ℕ) (points : List V) (fallback : V) (mark : ℕ) :=
  points[mark-base]?.getD fallback

private theorem markedPoint_value {V : Type} (old : ℕ → Option V) (offset : ℕ)
    (points : List V) (fallback : V) (mark : ℕ) (low : offset ≤ mark) (high : mark < offset+points.length) :
    extendedNode old offset points mark = some (pointValue offset points fallback mark) := by
  have h : mark-offset < points.length := by omega
  simp [extendedNode, pointValue, Nat.not_lt.mpr low, List.getElem?_eq_getElem h]

private theorem markedPoint_origin {V : Type} (old : ℕ → Option V) (n mask bound : ℕ)
    (cs : Layout) (points : List V) (hlen : points.length = 2*cs.length)
    (hcs : ∀ e ∈ cs, e.1 < bound ∧ e.2 < bound) {mark : ℕ} {x : V}
    (h : extendedNode old (n+4) points mark = some x) :
    old mark = some x ∨ ∃ i : Fin bound, mark ∈ splitPoints n cs mask i := by
  unfold extendedNode at h
  split at h
  · exact Or.inl h
  next outside =>
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp h
    exact Or.inr (splitPoints_cover hcs (by omega) (by omega))

private theorem markedPoint_fresh {V : Type} {G : SimpleGraph V} {edges : Layout}
    (E : Embedding G edges Set.univ) (n mask : ℕ) (cs : Layout) (points : List V)
    (fallback : V) (hlen : points.length = 2*cs.length)
    (hcs : ∀ e ∈ cs, e.1 < edges.length ∧ e.2 < edges.length)
    (ordered : ∀ i : Fin edges.length,
      ((splitPoints n cs mask i).map (pointValue (n+4) points fallback)).Sublist (E.core i))
    {x : V} (hx : x ∈ points) (j : ℕ) : E.node j ≠ some x := by
  obtain ⟨k,hk,hval⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨i,hi⟩ := splitPoints_cover (n := n) (mask := mask) hcs (mark := n+4+k) (by omega) (by omega)
  have heq : pointValue (n+4) points fallback (n+4+k) = x := by
    simpa [pointValue,List.getElem?_eq_getElem hk] using hval
  have hm := (ordered i).subset (List.mem_map.mpr ⟨_,hi,heq⟩)
  exact fun h => E.nodeCoreDisjoint (i := i.val) (by trivial) h hm

private theorem splitMarkedTracks {V : Type} {G : SimpleGraph V} {order : List ℕ}
    (E : Embedding G (tracks order) Set.univ) (p : order.Perm (List.range order.length))
    (cs : Layout) (mask : ℕ) (points : List V) (fallback : V)
    (hlen : points.length = 2*cs.length) (distinct : points.Nodup)
    (bounded : ∀ e ∈ cs, e.1 < (tracks order).length ∧ e.2 < (tracks order).length)
    (ordered : ∀ i : Fin (tracks order).length,
      ((splitPoints order.length cs mask i).map (pointValue (order.length+4) points fallback)).Sublist (E.core i))
    (leaves : ghostLeaves (extendedNode E.node (order.length+4) points)
      (splitLayout (tracks order) (splitPoints order.length cs mask))) :
    let node := extendedNode E.node (order.length+4) points
    let vals := pointValue (order.length+4) points fallback
    let marks := splitPoints order.length cs mask
    ∃ (R : Embedding G (splitLayout (tracks order) marks) Set.univ)
      (row : Fin (tracks order).length → List (Piece V)),
      R.node = node ∧ R.core = pieceCore (List.ofFn row).flatten ∧
      (List.ofFn row).flatten.map Prod.fst = splitLayout (tracks order) marks ∧
      ∀ i : Fin (tracks order).length,
        (row i).map Prod.fst = ((tracks order)[i].1 :: (marks i ++ [(tracks order)[i].2])).zip
          (marks i ++ [(tracks order)[i].2]) ∧
        ((row i).flatMap Prod.snd ++ (marks i).map vals).Perm (E.core i) ∧
        ((row i).map (pieceWeight node)).sum = pieceWeight E.node ((tracks order)[i], E.core i) := by
  apply splitAllSegments E _ _ _ ?_ ?_ ordered ?_ ?_ leaves
  · intro i
    obtain ⟨hl,hr⟩ := track_ends_bound p (List.getElem_mem (l := tracks order) i.isLt)
    simp [extendedNode,hl,hr]
  · intro i k hk
    have ⟨low, high⟩ := splitPoints_range hk
    exact markedPoint_value _ _ _ _ _ low (by omega)
  · intro k v h
    exact markedPoint_origin E.node _ _ _ _ _ hlen bounded h
  · intro i j v hi hj
    exact extendedNode_unique E.nodeUnique (fun x hx k => markedPoint_fresh E _ _ _ _ _ hlen bounded ordered hx k) distinct hi hj

private theorem follows_edge_bound {es : Layout} {s : Nat} {xs : List (Nat × Nat)}
    (follow : Follows es s xs) : ∀ i ∈ xs.map Prod.fst, i < es.length := by
  induction xs generalizing s with
  | nil => simp
  | cons step xs ih =>
    obtain ⟨i,v⟩ := step
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    ·
      rcases follow.1 with h | h <;> exact (List.getElem?_eq_some_iff.mp h).1
    · exact ih follow.2 _ hj

private theorem traced_bound {V : Type} {G : SimpleGraph V} {es : Layout} {active : Set Nat}
    (E : Embedding G es active) {a b : V} {p : G.Walk a b} (hp : IsLongestPath p)
    {k m : Nat} (hm : m ∈ routes k es) (used : ∀ i, m.testBit i → i ∈ active) :
    maskWeight E.weight es.length m ≤ 2*(p.length+1) := by
  obtain ⟨u,steps,ok,nodes,edges,rfl⟩ := routes_trace hm
  rw [maskWeight_eq_sum _ edges (follows_edge_bound ok) (testBit_mask _)]
  exact E.route_bound hp ok (fun s hs => used _ ((testBit_mask ..).2 (List.mem_map_of_mem hs))) nodes edges

private theorem pair_long_weight {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b c d : V} {p : G.Walk a b} {q : G.Walk c d}
    (hp : IsLongestPath p) (hq : IsLongestPath q) {m : Nat}
    (hm : m ∈ longRoutes (intersectionOrder p.support q.support)) :
    let E := pairEmbedding hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support q.isChain_adj_support
    maskWeight E.weight (tracks (intersectionOrder p.support q.support)).length m = 2*(p.length+1) := by
  let E := pairEmbedding hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support q.isChain_adj_support
  let order := intersectionOrder p.support q.support
  have total : maskWeight E.weight (tracks order).length (fullMask (tracks order).length) =
      2 * (2*(p.length+1)) := by
    rw [fullMask_weight _ (Nat.le_refl _)]
    have h := pairEmbedding_total hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support q.isChain_adj_support
    have eq := Nat.le_antisymm (hp.2 _ _ _ hq.1) (hq.2 _ _ _ hp.1)
    change (Finset.range (tracks order).length).sum E.weight = _
    rw [← List.sum_toFinset E.weight (List.nodup_range : (List.range (tracks order).length).Nodup)] at h
    simp only [length_support, List.toFinset_range] at h
    change (Finset.range (tracks order).length).sum E.weight = 2*(p.length+1)+2*(q.length+1) at h
    omega
  exact longRoute_weight E.weight hm (fun m h => traced_bound E hp h (by simp)) total

private theorem long_mask_realized {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b c d : V} {p : G.Walk a b} {q : G.Walk c d}
    (hp : IsLongestPath p) (hq : IsLongestPath q) (r : List V)
    (none : ¬∃ v, v ∈ p.support ∧ v ∈ q.support ∧ v ∈ r)
    {m : Nat} (hm : m ∈ longRoutes (intersectionOrder p.support q.support)) :
    ∃ (x y : V) (w : G.Walk x y), IsLongestPath w ∧ ∀ z ∈ r, z ∈ w.support →
      ∃ i, interiorLabel (trackParts p.support q.support) z = some i ∧ m.testBit i := by
  let E := pairEmbedding hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support q.isChain_adj_support
  let order := intersectionOrder p.support q.support
  have full : maskWeight E.weight (tracks order).length m = 2*(p.length+1) := pair_long_weight hp hq hm
  obtain ⟨u,steps,ok,nodes,edges,rfl⟩ := routes_trace (List.mem_filter.mp hm).1
  rw [maskWeight_eq_sum _ edges (follows_edge_bound ok) (testBit_mask _)] at full
  obtain ⟨x,y,w,hw,supp⟩ := E.longest_of_weight_eq hp ok (by simp) nodes edges full
  refine ⟨x,y,w,hw,?_⟩
  intro z hz hzw
  rw [supp, E.mem_expansion] at hzw
  rcases hzw with ⟨i,_,h⟩ | ⟨i,hi,h⟩
  · exact (pair_node_off_third hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support
      q.isChain_adj_support none hz i h).elim
  · exact ⟨i, (interiorLabel_some (interiors_nodup hp.1.support_nodup hq.1.support_nodup)).2 h,
      (testBit_mask _ _).2 hi⟩

private theorem packing_no {V : Type} {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    {es : Layout} {base U D count k : Nat}
    (T : Embedding G es {i | base ≤ i ∨ U.testBit i = true}) (hp : IsLongestPath p)
    (positive : ∀ i, base ≤ i → i < es.length → 0 < T.weight i)
    (ref : 2*(2*(p.length+1)) ≤ maskWeight T.weight es.length U + maskWeight T.weight es.length D) :
    ¬ addsBridge (routes k es) ((routes k es).filter (fun m => 1 <<< base ≤ m)) base count U D := by
  apply addsBridge_impossible T.weight ?_ positive ?_ ref
  · intro x hx i hi
    obtain ⟨s,steps,ok,_,_,rfl⟩ := routes_trace hx
    exact follows_edge_bound ok i ((testBit_mask _ _).mp hi)
  · intro m hm uses
    apply traced_bound T hp hm
    intro i hi
    exact (le_or_gt base i).imp_right (fun h => uses i h hi)

private theorem markedTrackLeaves {V : Type} {order : List Nat} (perm : order.Perm (List.range order.length))
    (old : Nat → Option V) (isGhost : ∀ i, old i = none ↔ order.length ≤ i)
    (cs : Layout) (o : Nat) (points : List V) (hlen : points.length = 2*cs.length) :
    ghostLeaves (extendedNode old (order.length+4) points)
      (splitLayout (tracks order) (splitPoints order.length cs o)) := by
  let node := extendedNode old (order.length+4) points
  let marks := splitPoints order.length cs o
  have real (s m : Nat) (hm : m ∈ marks s) : (node m).isSome := by
    obtain ⟨lo,hi⟩ := splitPoints_range hm
    simp [node,extendedNode,Nat.not_lt.mpr lo,List.getElem?_eq_getElem
      (show m-(order.length+4)<points.length by omega)]
  have ends (i : Nat) (hi : i < order.length+4) : (node i).isNone = decide (order.length ≤ i) := by
    apply Bool.eq_iff_iff.mpr
    simp [node, extendedNode, hi, isGhost]
  have proj (e : Nat × Nat) (he : e ∈ tracks order) :
      emptyEnds node e = leafEnds order.length e := by
    obtain ⟨ha,hb⟩ := track_ends_bound perm he
    simp [emptyEnds, leafEnds, List.filter_cons, ends _ ha, ends _ hb]
  apply leaves_unique
  have hs : ((splitLayout (tracks order) marks).flatMap (emptyEnds node)) =
      (tracks order).flatMap (leafEnds order.length) := by
    unfold splitLayout
    rw [List.flatMap_assoc]
    calc
      _ = (tracks order).zipIdx.flatMap (fun x => leafEnds order.length x.1) := by
        apply List.flatMap_congr
        intro x hx
        have hmem : x.1 ∈ tracks order := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx)
        exact (consecutive_emptyEnds node x.1.1 x.1.2 (marks x.2) (real x.2)).trans (proj _ hmem)
      _ = _ := by rw [← List.flatMap_map]; simp
  rw [hs]
  exact tracks_leaves perm

section
variable {V : Type} {G : SimpleGraph V} {a b c d : V}
private lemma longSide {p : G.Walk a b} (hp : p.IsPath) {x : V} (hx : x ∈ p.support) :
    ∃ (y : V) (w : G.Walk x y), w.IsPath ∧ w.support ⊆ p.support ∧ p.length ≤ 2*w.length := by
  classical
  have hsum : (p.takeUntil x hx).length + (p.dropUntil x hx).length = p.length := by
    rw [← length_append, take_spec]
  by_cases h : (p.takeUntil x hx).length ≤ (p.dropUntil x hx).length
  · exact ⟨b, _, hp.dropUntil hx, p.support_dropUntil_subset_support hx, by omega⟩
  · refine ⟨a, _, (hp.takeUntil hx).reverse, ?_, ?_⟩
    · simpa only [support_reverse, List.reverse_subset] using p.support_takeUntil_subset_support hx
    · rw [length_reverse]; omega

/-- Follow the first path up to its first meeting with the second, then follow the longer side. -/
private lemma longestPathsMeetFirstHalf [DecidableEq V] {p : G.Walk a b} {q : G.Walk c d}
    (connected : G.Connected) (hp : IsLongestPath p) (hq : IsLongestPath q) :
    ∃ x ∈ p.support, x ∈ q.support ∧ 2 * p.support.idxOf x ≤ p.length := by
  obtain ⟨x₀, hx₀, hq₀⟩ := longestPathsMeet connected hp hq
  have choices : ∃ n : ℕ, ∃ x ∈ p.support, x ∈ q.support ∧ p.support.idxOf x = n :=
    ⟨_, _, hx₀, hq₀, rfl⟩
  classical
  obtain ⟨x, hx, hxq, hidx⟩ := Nat.find_spec choices
  obtain ⟨y, w, hw, hs, hlen⟩ := longSide hq.1 hxq
  have simple := appendPathAt (hp.1.takeUntil hx) hw (by
    intro t ht htw
    by_contra htx
    have lt := length_takeUntil_lt_length ht htx
    rw [takeUntil_takeUntil, length_takeUntil, length_takeUntil, hidx] at lt
    exact Nat.find_min choices lt ⟨_, p.support_takeUntil_subset_support hx ht, hs htw, rfl⟩)
  have le := hp.2 _ _ _ simple
  have eqLen := le_antisymm (hp.2 _ _ _ hq.1) (hq.2 _ _ _ hp.1)
  rw [length_append, length_takeUntil] at le
  exact ⟨x, hx, hxq, by omega⟩

/-- Distinct intersection vertices can be chosen on either side of the midpoint. -/
private lemma straddlingHits [DecidableEq V] {r : G.Walk a b} {p : G.Walk c d}
    (connected : G.Connected) (hr : IsLongestPath r) (hp : IsLongestPath p)
    (many : 2 ≤ (r.support.toFinset ∩ p.support.toFinset).card) :
    ∃ i j : ℕ, i < j ∧ j ≤ r.length ∧ 2*i ≤ r.length ∧ r.length ≤ 2*j ∧
        r.getVert i ∈ p.support ∧ r.getVert j ∈ p.support := by
  obtain ⟨x, hxr, hxp, hi⟩ := longestPathsMeetFirstHalf connected hr hp
  have hr' : IsLongestPath r.reverse :=
    ⟨hr.1.reverse, fun s t w hw ↦ (length_reverse r).symm ▸ hr.2 s t w hw⟩
  obtain ⟨y, hyr, hyp, hj⟩ := longestPathsMeetFirstHalf connected hr' hp
  let i := r.support.idxOf x
  let j := r.length - r.reverse.support.idxOf y
  have hix : r.getVert i = x := r.getVert_support_idxOf hxr
  have hjy : r.getVert j = y := by simpa [j, ← getVert_reverse] using r.reverse.getVert_support_idxOf hyr
  change 2*i ≤ r.length at hi
  rw [length_reverse] at hj
  have hj' : r.length ≤ 2*j := by dsimp [j]; omega
  have hjle : j ≤ r.length := Nat.sub_le _ _
  rcases lt_or_ge i j with hij | hij
  · exact ⟨i, j, hij, hjle, hi, hj', hix ▸ hxp, hjy ▸ hyp⟩
  have hij : i = j := by omega
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp many
  have ⟨z, hzr, hzp, hzx⟩ : ∃ z ∈ r.support, z ∈ p.support ∧ z ≠ x := by
    simp only [Finset.mem_inter, List.mem_toFinset] at hv hw
    by_cases h : v = x
    · exact ⟨w, hw.1, hw.2, h ▸ hvw.symm⟩
    · exact ⟨v, hv.1, hv.2, h⟩
  let k := r.support.idxOf z
  have hkz : r.getVert k = z := r.getVert_support_idxOf hzr
  have hki : k ≠ i := fun h ↦ hzx (hkz.symm.trans (h ▸ hix))
  have hle : k ≤ r.length := by simpa [k, length_takeUntil] using r.length_takeUntil_le_length hzr
  rcases lt_or_gt_of_ne hki with hk | hk
  · exact ⟨k, j, by omega, hjle, by omega, hj', hkz ▸ hzp, hjy ▸ hyp⟩
  · exact ⟨i, k, hk, hle, hi, by omega, hix ▸ hxp, hkz ▸ hzp⟩

private lemma splitForConnectors [DecidableEq V] {p : G.Walk a b} {q : G.Walk c d}
    {e f : V} {r : G.Walk e f}
    (connected : G.Connected) (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (noCommon : ¬∃ x ∈ r.support, x ∈ p.support ∧ x ∈ q.support)
    (manyP : 2 ≤ (r.support.toFinset ∩ p.support.toFinset).card)
    (manyQ : 2 ≤ (r.support.toFinset ∩ q.support.toFinset).card) :
    ∃ k : ℕ, (r.take k).support.Disjoint (r.drop (k+1)).support ∧
      (∃ x ∈ (r.take k).support, x ∈ p.support) ∧ (∃ y ∈ (r.take k).support, y ∈ q.support) ∧
      (∃ x ∈ (r.drop (k+1)).support, x ∈ p.support) ∧ (∃ y ∈ (r.drop (k+1)).support, y ∈ q.support) := by
  obtain ⟨i, j, hij, hj, hi₂, hj₂, hip, hjp⟩ := straddlingHits connected hr hp manyP
  obtain ⟨u, v, huv, hv, hu₂, hv₂, huq, hvq⟩ := straddlingHits connected hr hq manyQ
  have cross₁ : i ≠ v := fun h ↦ noCommon ⟨_, r.getVert_mem_support i, hip, h ▸ hvq⟩
  have cross₂ : j ≠ u := fun h ↦ noCommon ⟨_, r.getVert_mem_support j, hjp, h ▸ huq⟩
  let k := max i u
  have hkj : k < j := by dsimp [k]; omega
  have hkv : k < v := by dsimp [k]; omega
  have before {n : ℕ} (h : n ≤ k) : r.getVert n ∈ (r.take k).support := by
    simpa [take_getVert, min_eq_right h] using (r.take k).getVert_mem_support n
  have after {n : ℕ} (h : k < n) : r.getVert n ∈ (r.drop (k+1)).support := by
    simpa [drop_getVert, Nat.add_sub_of_le h] using (r.drop (k+1)).getVert_mem_support (n-(k+1))
  refine ⟨k, ?_, ⟨_, before (le_max_left ..), hip⟩, ⟨_, before (le_max_right ..), huq⟩,
    ⟨_, after hkj, hjp⟩, ⟨_, after hkv, hvq⟩⟩
  rw [support_take, drop_support_eq_support_drop_min, min_eq_left (by omega)]
  apply List.disjoint_of_nodup_append
  simpa using hr.1.support_nodup

private structure ColorBridge {V : Type} {G : SimpleGraph V} (A B : V → Prop) where
  left : V
  right : V
  walk : G.Walk left right
  path : walk.IsPath
  positive : 0 < walk.length
  left_mem : A left
  right_mem : B right
  only_left : ∀ x ∈ walk.support, A x → x = left
  only_right : ∀ y ∈ walk.support, B y → y = right

private theorem colorBridge_of_contacts {a b : V} (r : G.Walk a b) (hr : r.IsPath) {A B : V → Prop}
    (disjoint : ∀ x ∈ r.support, A x → ¬ B x)
    (left : ∃ x ∈ r.support, A x) (right : ∃ y ∈ r.support, B y) :
    ∃ t : ColorBridge (G := G) A B, t.walk.IsSubwalk r ∨ t.walk.reverse.IsSubwalk r := by
  obtain ⟨u,v,w,orient,hw,hu,hv,onlyU,onlyV⟩ :=
    existsConnector (A := {x | A x}) (B := {x | B x}) r hr left right
  have sub : w.support ⊆ r.support := by
    rcases orient with h | h
    · exact h.support_subset
    · simpa only [support_reverse, List.reverse_subset] using h.support_subset
  have hpos : 0 < w.length := Nat.pos_of_ne_zero (fun hz ↦
    disjoint u (sub w.start_mem_support) hu (eq_of_length_eq_zero hz ▸ hv))
  exact ⟨⟨u,v,w,hw,hpos,hu,hv,onlyU,onlyV⟩,orient⟩
private theorem twoColorBridges {V : Type} {G : SimpleGraph V} {a b i j i' j' : V}
    {r : G.Walk a b} (hr : r.IsPath) {A B : V → Prop}
    (disjoint : ∀ x ∈ r.support, A x → ¬ B x)
    {w : G.Walk i j} {w' : G.Walk i' j'} (hw : w.IsSubwalk r) (hw' : w'.IsSubwalk r)
    (apart : w.support.Disjoint w'.support)
    (hA : ∃ x ∈ w.support, A x) (hB : ∃ x ∈ w.support, B x)
    (hA' : ∃ x ∈ w'.support, A x) (hB' : ∃ x ∈ w'.support, B x) :
    ∃ s t : ColorBridge (G := G) A B,
      (s.walk.IsSubwalk r ∨ s.walk.reverse.IsSubwalk r) ∧
      (t.walk.IsSubwalk r ∨ t.walk.reverse.IsSubwalk r) ∧
      s.walk.support.Disjoint t.walk.support := by
  have one {m n} {u : G.Walk m n} (hu : u.IsSubwalk r)
      (ha : ∃ x ∈ u.support, A x) (hb : ∃ x ∈ u.support, B x) :
      ∃ s : ColorBridge (G := G) A B,
        (s.walk.IsSubwalk r ∨ s.walk.reverse.IsSubwalk r) ∧ s.walk.support ⊆ u.support := by
    obtain ⟨s, hs | hs⟩ := colorBridge_of_contacts u (Walk.isPath_of_isSubwalk hu hr)
      (fun x hx => disjoint x (hu.support_subset hx)) ha hb
    · exact ⟨s, Or.inl (hs.trans hu), hs.support_subset⟩
    · exact ⟨s, Or.inr (hs.trans hu), by simpa using hs.support_subset⟩
  obtain ⟨s, hs, hsu⟩ := one hw hA hB
  obtain ⟨t, ht, htu⟩ := one hw' hA' hB'
  exact ⟨s, t, hs, ht, fun _ hx hy => apart (hsu hx) (htu hy)⟩

private lemma disjointLongestPathBridges [DecidableEq V] {p : G.Walk a b} {q : G.Walk c d}
    {e f : V} {r : G.Walk e f}
    (connected : G.Connected) (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (noCommon : ¬∃ x ∈ r.support, x ∈ p.support ∧ x ∈ q.support)
    (manyP : 2 ≤ (r.support.toFinset ∩ p.support.toFinset).card)
    (manyQ : 2 ≤ (r.support.toFinset ∩ q.support.toFinset).card) :
    ∃ s t : ColorBridge (G := G) (· ∈ p.support) (· ∈ q.support),
      (s.walk.IsSubwalk r ∨ s.walk.reverse.IsSubwalk r) ∧
      (t.walk.IsSubwalk r ∨ t.walk.reverse.IsSubwalk r) ∧ s.walk.support.Disjoint t.walk.support := by
  obtain ⟨k, apart, leftP, leftQ, rightP, rightQ⟩ :=
    splitForConnectors connected hp hq hr noCommon manyP manyQ
  exact twoColorBridges hr.1 (fun x hx hp' hq' ↦ noCommon ⟨x, hx, hp', hq'⟩)
    (r.isSubwalk_take k) (r.isSubwalk_drop (k+1)) apart leftP leftQ rightP rightQ
end

section
variable {V : Type} {G : SimpleGraph V} {a b c d : V}
/-- Vertices strictly between the endpoints of a nonempty connecting path. -/
private def bridgeInterior {a b : V} (s : G.Walk a b) : List V := s.tail.support.dropLast

private lemma bridge_support {a b : V} {s : G.Walk a b} (hs : 0 < s.length) :
    a :: (bridgeInterior s ++ [b]) = s.support := by
  rw [bridgeInterior, s.tail.dropLast_support_concat, s.cons_support_tail (not_nil_iff_lt_length.mpr hs)]

private lemma bridge_interior_mem {a b x : V} {s : G.Walk a b} (hs : 0 < s.length) (hp : s.IsPath)
    (hx : x ∈ bridgeInterior s) : x ∈ s.support ∧ x ≠ a ∧ x ≠ b := by
  have hn := hp.support_nodup
  rw [← bridge_support hs, List.nodup_cons] at hn
  refine ⟨by rw [← bridge_support hs]; simp [hx], ?_, ?_⟩
  · intro eq
    exact hn.1 (List.mem_append_left _ (eq ▸ hx))
  · intro eq
    exact (List.nodup_append'.mp hn.2).2.2 hx (by simp [eq])

private lemma get_append_edge {α : Type*} {es : List α} {i : ℕ} {e newEdge : α}
    (h : (es ++ [newEdge])[i]? = some e) : es[i]? = some e ∨ (i = es.length ∧ newEdge = e) := by
  by_cases hi : i < es.length
  · exact .inl (by simpa [List.getElem?_append, hi] using h)
  · obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp h
    simp only [List.length_append, List.length_singleton] at hlen
    have eq : i = es.length := by omega
    exact .inr ⟨eq, by simpa [List.getElem?_append, eq] using h⟩

namespace Embedding

/-- Adjoin a real connector after the base segments. Only the selected base segments
need to avoid its interior. -/
private def attachBridge {A B : Set ℕ} (E : Embedding G edges A)
    {u v : ℕ} {a b : V} (s : G.Walk a b) (hs : 0 < s.length) (hp : s.IsPath)
    (left : E.node u = some a) (right : E.node v = some b)
    (used : ∀ i < edges.length, i ∈ B → i ∈ A)
    (apart : ∀ i < edges.length, i ∈ B → (E.core i).Disjoint (bridgeInterior s))
    (fresh : ∀ i x, E.node i = some x → x ∉ bridgeInterior s) :
    Embedding G (edges ++ [(u,v)]) B where
  node := E.node
  core i := if i < edges.length then E.core i else if i = edges.length then bridgeInterior s else []
  segmentChain := by
    intro i p q hi he
    rcases get_append_edge he with old | ⟨rfl, ep⟩
    · obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp old
      simpa [hlt] using E.segmentChain (used i hlt hi) old
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ep
      simpa [left, right, bridge_support hs] using s.isChain_adj_support
  nodeUnique := E.nodeUnique
  leafIncidence := by
    intro i j e f k he hf ghost hke hkf
    have real (hk : incident (u,v) k) : False := by
      obtain rfl | rfl := hk <;> simp_all
    rcases get_append_edge he with ei | ⟨_, rfl⟩
    · rcases get_append_edge hf with fj | ⟨_, rfl⟩
      · exact E.leafIncidence ei fj ghost hke hkf
      · exact (real hkf).elim
    · exact (real hke).elim
  coreNodup := by
    intro i hi
    by_cases hlt : i < edges.length
    · simpa [hlt] using E.coreNodup (used i hlt hi)
    · by_cases eq : i = edges.length
      · have hn := hp.support_nodup
        rw [← bridge_support hs, List.nodup_cons] at hn
        simpa [eq] using (List.nodup_append'.mp hn.2).1
      · simp [hlt, eq]
  coresDisjoint := by
    intro i j hi hj hne
    by_cases pi : i < edges.length <;> by_cases pj : j < edges.length
    · simpa [pi, pj] using E.coresDisjoint (used i pi hi) (used j pj hj) hne
    · by_cases eq : j = edges.length
      · simpa [eq, pi] using apart i pi hi
      · simp [pi, pj, eq]
    · by_cases eq : i = edges.length
      · simpa [eq, pj] using (apart j pj hj).symm
      · simp [pi, pj, eq]
    · simp only [if_neg pi, if_neg pj]
      by_cases e : i = edges.length <;> by_cases f : j = edges.length <;> simp_all
  nodeCoreDisjoint := by
    intro i k x hi hx
    by_cases pi : i < edges.length
    · simpa [pi] using E.nodeCoreDisjoint (used i pi hi) hx
    · by_cases eq : i = edges.length
      · simpa [eq] using fresh k x hx
      · simp [pi, eq]

/-- The weight of an attached path counts each of its edges twice. -/
private lemma withBridge {A B : Set ℕ} (E : Embedding G edges A)
    {u v : ℕ} {a b : V} (s : G.Walk a b) (hs : 0 < s.length) (hp : s.IsPath)
    (left : E.node u = some a) (right : E.node v = some b)
    (used : ∀ i < edges.length, i ∈ B → i ∈ A)
    (apart : ∀ i < edges.length, i ∈ B → (E.core i).Disjoint (bridgeInterior s))
    (fresh : ∀ i x, E.node i = some x → x ∉ bridgeInterior s) :
    ∃ F : Embedding G (edges ++ [(u,v)]) B,
      F.node = E.node ∧ (∀ i < edges.length, F.core i = E.core i ∧ F.weight i = E.weight i) ∧
      F.core edges.length = bridgeInterior s ∧ F.weight edges.length = 2 * s.length := by
  let F := E.attachBridge s hs hp left right used apart fresh
  refine ⟨F, rfl, ?_, by simp [F, attachBridge], ?_⟩
  · intro i hi
    simp [F, attachBridge, weight, List.getElem?_append, hi]
  · have hsize := congrArg List.length (bridge_support hs)
    simp only [List.length_cons, List.length_append, List.length_nil, length_support] at hsize
    simp [F, attachBridge, weight, segmentWeight, left, right]
    omega
private lemma withTwoBridges {A B : Set ℕ} (E : Embedding G edges A)
    {u v u' v' : ℕ} {a b c d : V} (s : G.Walk a b) (t : G.Walk c d)
    (hs : 0 < s.length) (hp : s.IsPath) (ht : 0 < t.length) (hq : t.IsPath)
    (ls : E.node u = some a) (rs : E.node v = some b)
    (lt : E.node u' = some c) (rt : E.node v' = some d)
    (used : ∀ i < edges.length, i ∈ B → i ∈ A)
    (apartS : ∀ i < edges.length, i ∈ B → (E.core i).Disjoint (bridgeInterior s))
    (apartT : ∀ i < edges.length, i ∈ B → (E.core i).Disjoint (bridgeInterior t))
    (freshS : ∀ i x, E.node i = some x → x ∉ bridgeInterior s)
    (freshT : ∀ i x, E.node i = some x → x ∉ bridgeInterior t)
    (apart : s.support.Disjoint t.support) :
    ∃ F : Embedding G ((edges ++ [(u,v)]) ++ [(u',v')]) B,
      F.node = E.node ∧ (∀ i < edges.length, F.core i = E.core i ∧ F.weight i = E.weight i) ∧
      F.weight edges.length = 2*s.length ∧ F.weight (edges.length+1) = 2*t.length := by
  obtain ⟨E', hn, keep, cs, ws⟩ := E.withBridge s hs hp ls rs used apartS freshS
  have clear (i : ℕ) (hi : i < (edges ++ [(u,v)]).length) (hB : i ∈ B) :
      (E'.core i).Disjoint (bridgeInterior t) := by
    by_cases small : i < edges.length
    · simpa only [(keep i small).1] using apartT i small hB
    · have eq : i = edges.length := by simp at hi; omega
      rw [eq, cs]
      intro x hx hy
      exact apart (bridge_interior_mem hs hp hx).1 (bridge_interior_mem ht hq hy).1
  obtain ⟨F, fn, keep', _, wt⟩ := E'.withBridge (B := B) t ht hq
    (hn ▸ lt) (hn ▸ rt) (fun _ _ h ↦ h) clear (hn ▸ freshT)
  refine ⟨F, fn.trans hn, ?_, ?_, by simpa using wt⟩
  · intro i hi
    have old := keep' i (by simp; omega)
    exact ⟨old.1.trans (keep i hi).1, old.2.trans (keep i hi).2⟩
  · exact (keep' _ (by simp)).2.trans ws
end Embedding
end

private def chordOccurrences (cs : Layout) (s : ℕ) :=
  (cs.map fun e => (if s = e.1 then 1 else 0) + (if s = e.2 then 1 else 0)).sum

private theorem splitPoints_length (n mask s : ℕ) (cs : Layout) :
    (splitPoints n cs mask s).length = chordOccurrences cs s := by
  let f := fun (e : (ℕ × ℕ) × ℕ) =>
    (if s == e.1.1 then [n+4+2*e.2] else []) ++ (if s == e.1.2 then [n+5+2*e.2] else [])
  have h (k : ℕ) : ((cs.zipIdx k).flatMap f).length = chordOccurrences cs s := by
    induction cs generalizing k with
    | nil => simp [chordOccurrences]
    | cons e cs ih =>
      rw [List.zipIdx_cons,List.flatMap_cons,List.length_append,ih]
      by_cases ha : s = e.1 <;> by_cases hb : s = e.2 <;> simp [chordOccurrences, f, ha, hb] <;> split_ifs <;> simp
  unfold splitPoints
  split <;> simpa [f] using h 0

private theorem chordOccurrences_total (bound : ℕ) (cs : Layout)
    (hcs : ∀ e ∈ cs, e.1 < bound ∧ e.2 < bound) :
    ∑ i ∈ Finset.range bound, chordOccurrences cs i = 2*cs.length := by
  induction cs with
  | nil => simp [chordOccurrences]
  | cons e cs ih =>
    have ⟨hl,hr⟩ := hcs e (by simp)
    have htail := ih (fun f hf => hcs f (by simp [hf]))
    have eq (i : ℕ) : chordOccurrences (e::cs) i =
        ((if i = e.1 then 1 else 0) + (if i = e.2 then 1 else 0)) + chordOccurrences cs i := rfl
    simp [eq, Finset.sum_add_distrib, htail, hl, hr]
    omega

private theorem splitLayout_length (edges : Layout) (marks : ℕ → List ℕ) :
    (splitLayout edges marks).length =
      (∑ i ∈ Finset.range edges.length, (marks i).length) + edges.length := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  have hmap : (List.range edges.length).map (fun i => (marks i).length) =
      edges.zipIdx.map (fun x => (marks x.2).length) := by
    have eq : edges.zipIdx.map Prod.snd = List.range edges.length := by simp [List.zipIdx_map_snd, List.range'_eq_map_range]
    rw [← eq, List.map_map]; rfl
  simp [splitLayout, List.length_flatMap, List.sum_map_add, hmap]

private theorem subdivided_length {p : List ℕ} (cs : Layout) (mask : ℕ)
    (hcs : ∀ e ∈ cs, e.1 < (tracks p).length ∧ e.2 < (tracks p).length) :
    (splitLayout (tracks p) (splitPoints p.length cs mask)).length = (tracks p).length+2*cs.length := by
  rw [splitLayout_length]
  simpa [splitPoints_length, Nat.add_comm] using congrArg (· + (tracks p).length)
    (chordOccurrences_total _ cs hcs)

private theorem sum_range_getD (xs : List ℕ) :
    ∑ i ∈ Finset.range xs.length, xs[i]?.getD 0 = xs.sum := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp

-- Low-order bits index the first group of edges, high-order bits index the remaining groups.
private theorem maskWeight_cons_group (row tail : List ℕ) (cut : Bool) (m : ℕ) :
    maskWeight (fun i => (row ++ tail)[i]?.getD 0) (row ++ tail).length
        ((m <<< row.length) ||| (if cut then fullMask row.length else 0)) =
      (if cut then row.sum else 0) + maskWeight (fun i => tail[i]?.getD 0) tail.length m := by
  simp only [maskWeight, List.length_append, Finset.sum_range_add]
  congr 1
  · cases cut with
    | false => apply Finset.sum_eq_zero; intro i hi; have h := Finset.mem_range.mp hi; simp [Nat.testBit_shiftLeft, Nat.not_le.mpr h]
    | true => rw [← sum_range_getD row]; apply Finset.sum_congr rfl; intro i hi; have h := Finset.mem_range.mp hi
              simp [fullMask, Nat.shiftLeft_eq, h, List.getElem?_append_left h]
  · apply Finset.sum_congr rfl
    intro i hi
    have ge : row.length ≤ row.length + i := by omega
    cases cut <;> simp [fullMask, Nat.one_shiftLeft, List.getElem?_append_right ge]

private theorem liftMask_weight {segments : ℕ} (chords : Layout) (m : ℕ)
    (row : ℕ → List ℕ) (width : ∀ i < segments, (row i).length = 1 + (splitPoints 0 chords 0 i).length) :
    let ws := (List.range segments).flatMap row
    maskWeight (fun i => ws[i]?.getD 0) ws.length (liftMask segments chords m) =
      maskWeight (fun i => (row i).sum) segments m := by
  let extend := fun i acc => (acc <<< (1 + (splitPoints 0 chords 0 i).length)) |||
        (if m.testBit i then fullMask (1 + (splitPoints 0 chords 0 i).length) else 0)
  have eval (ids : List ℕ) (bound : ∀ i ∈ ids, i < segments) :
      let ws := ids.flatMap row
      maskWeight (fun i => ws[i]?.getD 0) ws.length (ids.foldr extend 0) =
        (ids.map fun i => if m.testBit i then (row i).sum else 0).sum := by
    induction ids with
    | nil => simp [maskWeight]
    | cons i is ih =>
      have len := width i (bound _ (.head _))
      simp only [List.flatMap_cons, List.foldr_cons, List.map_cons, List.sum_cons]
      change maskWeight _ _ ((_ <<< _) ||| _) = _
      simp only [← len, maskWeight_cons_group]
      rw [ih (fun j hj => bound j (.tail _ hj))]
  dsimp only
  rw [show liftMask segments chords m = (List.range segments).foldr extend 0 from rfl, eval _ (fun _ => List.mem_range.mp)]
  let f (i : ℕ) := if m.testBit i then (row i).sum else 0
  change ((List.range segments).map f).sum = ∑ i ∈ Finset.range segments, f i
  clear eval width
  induction segments with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

-- All copies of one original segment receive its bit, including both pieces of a cut segment.
private theorem liftMask_bit {s i j : ℕ} (cs : Layout) (m : ℕ) (hi : i < s)
    (hj : j < 1 + (splitPoints 0 cs 0 i).length) :
    let width := fun i => 1 + (splitPoints 0 cs 0 i).length
    (liftMask s cs m).testBit (((List.range i).map width).sum + j) = m.testBit i := by
  let width := fun i => 1 + (splitPoints 0 cs 0 i).length
  let step := fun i acc => (acc <<< width i) ||| (if m.testBit i then fullMask (width i) else 0)
  have high (ids : List ℕ) (acc k : ℕ) :
      (ids.foldr step acc).testBit ((ids.map width).sum + k) = acc.testBit k := by
    induction ids with
    | nil => simp
    | cons l ls ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, Nat.add_assoc]
      have lo : width l ≤ width l + ((ls.map width).sum + k) := by omega
      cases h : m.testBit l <;> simpa [step, h, fullMask, Nat.one_shiftLeft, lo] using ih
  have decomp : List.range s = List.range i ++ i :: (List.range (s-(i+1))).map ((i+1) + ·) := by
    conv_lhs => rw [show s = (i+1) + (s-(i+1)) by omega, List.range_add, List.range_succ]
    simp
  change ((List.range s).foldr step 0).testBit (((List.range i).map width).sum + j) = _
  rw [decomp, List.foldr_append, high, List.foldr_cons]
  have low : ¬ j ≥ width i := Nat.not_le.mpr hj
  cases h : m.testBit i <;> simp [step, h, fullMask, Nat.one_shiftLeft, low, show j < width i from hj]

private theorem splitRow_size {α : Type*} {f : α → ℕ × ℕ} {a b n o i : ℕ} {cs : Layout} {row : List α}
    (edges : row.map f = (a :: (splitPoints n cs o i ++ [b])).zip (splitPoints n cs o i ++ [b])) :
    row.length = 1 + (splitPoints 0 cs 0 i).length := by
  have h := congrArg List.length edges
  simpa [splitPoints_length, Nat.add_comm] using h

private theorem get_flatten_index {α : Type*} (ls : List (List α)) (j : ℕ) (hj : j < ls.flatten.length) :
    ∃ (i : Fin ls.length) (k : Fin ls[i].length),
      ls.flatten[j] = ls[i][k] ∧ j = ((ls.take i).map List.length).sum + k := by
  induction ls generalizing j with
  | nil => simp at hj
  | cons row rest ih =>
    by_cases hr : j < row.length
    · exact ⟨0, ⟨j,hr⟩, by simp [List.getElem_append_left hr], by simp⟩
    · have hrest : j - row.length < rest.flatten.length := by simp only [List.flatten_cons, List.length_append] at hj; omega
      obtain ⟨i,k,he,hoff⟩ := ih (j-row.length) hrest
      refine ⟨i.succ, k, ?_, ?_⟩
      · change (row ++ rest.flatten)[j] = rest[i][k]
        simpa only [List.getElem_append_right (Nat.le_of_not_gt hr),
          Fin.val_succ, List.getElem_cons_succ] using he
      · simp only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

private theorem liftMask_piece {α : Type*} {s : ℕ} (cs : Layout) (m : ℕ)
    (rows : Fin s → List α)
    (width : ∀ i, (rows i).length = 1 + (splitPoints 0 cs 0 i).length)
    {j : ℕ} (hj : j < (List.ofFn rows).flatten.length) :
    ∃ i : Fin s, (List.ofFn rows).flatten[j] ∈ rows i ∧ (liftMask s cs m).testBit j = m.testBit i := by
  obtain ⟨i,k,he,hoff⟩ := get_flatten_index (List.ofFn rows) j hj
  let ii : Fin s := ⟨i, by simpa using i.isLt⟩
  have ei : (List.ofFn rows)[i] = rows ii := by simp [ii]
  have hi : (i : ℕ) ≤ s := ii.isLt.le
  have pre : (((List.ofFn rows).take i).map List.length) =
      (List.range i).map (fun h => 1 + (splitPoints 0 cs 0 h).length) := by
    apply List.ext_getElem
    · simp [List.length_take, hi]
    · intro t h₁ h₂
      simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn, List.getElem_range]
      apply width
  refine ⟨ii, ei ▸ he ▸ List.getElem_mem k.isLt, ?_⟩
  rw [hoff, pre]
  apply liftMask_bit cs m ii.isLt
  simpa only [← width ii, ← ei] using k.isLt

private theorem refineTracks {V : Type} {G : SimpleGraph V} {order : List ℕ}
    (E : Embedding G (tracks order) Set.univ) (p : order.Perm (List.range order.length))
    (cs : Layout) (mask : ℕ) (points : List V) (fallback : V)
    (hlen : points.length = 2*cs.length) (distinct : points.Nodup)
    (bounded : ∀ e ∈ cs, e.1 < (tracks order).length ∧ e.2 < (tracks order).length)
    (ordered : ∀ i : Fin (tracks order).length,
      ((splitPoints order.length cs mask i).map (pointValue (order.length+4) points fallback)).Sublist (E.core i))
    (leaves : ghostLeaves (extendedNode E.node (order.length+4) points)
      (splitLayout (tracks order) (splitPoints order.length cs mask))) :
    ∃ R : Embedding G (subdivided order cs mask) Set.univ,
      R.node = extendedNode E.node (order.length+4) points ∧
      (∀ m i, i < (subdivided order cs mask).length → (liftMask (tracks order).length cs m).testBit i →
        ∃ j < (tracks order).length, m.testBit j ∧ R.core i ⊆ E.core j) ∧
      (∀ (w : ℕ → ℕ) N, (subdivided order cs mask).length ≤ N →
        (∀ i < (subdivided order cs mask).length, w i = R.weight i) → ∀ m,
          maskWeight E.weight (tracks order).length m ≤ maskWeight w N (liftMask (tracks order).length cs m)) ∧
      (∑ i ∈ Finset.range (subdivided order cs mask).length, R.weight i) =
        (∑ i ∈ Finset.range (tracks order).length, E.weight i) ∧
      (∀ i < (subdivided order cs mask).length, ∃ j < (tracks order).length, R.core i ⊆ E.core j) := by
  obtain ⟨R, row, rnode, rcore, redges, valid⟩ :=
    splitMarkedTracks E p cs mask points fallback hlen distinct bounded ordered leaves
  change Embedding G (subdivided order cs mask) Set.univ at R
  let ws := (List.ofFn row).flatten
  let n := (tracks order).length
  let width (i : ℕ) := 1 + (splitPoints 0 cs 0 i).length
  have widths (i : Fin n) : (row i).length = width i := splitRow_size (valid i).1
  have size : ws.length = (subdivided order cs mask).length := by
    change (List.ofFn row).flatten.length = (splitLayout (tracks order) (splitPoints order.length cs mask)).length
    simpa only [List.length_map] using congrArg List.length redges
  have weighted := pieceWeights_eq R ws redges rcore
  let rows (i : ℕ) := if hi : i < n then (row ⟨i,hi⟩).map (pieceWeight R.node) else []
  have sums (i : ℕ) (hi : i < n) : (rows i).sum = E.weight i := by
    simpa [rows, hi, rnode, ← pieceWeight_original E ⟨i,hi⟩] using (valid ⟨i,hi⟩).2.2
  have rowSizes (i : ℕ) (hi : i < n) : (rows i).length = width i := by
    simpa [rows, hi] using widths ⟨i,hi⟩
  have flat : (List.range n).flatMap rows = ws.map (pieceWeight R.node) := by
    rw [List.flatMap_def]
    unfold ws
    rw [List.map_flatten]
    congr 1
    apply List.ext_getElem
    · simp [n]
    · intro i hi hj
      have hin : i < n := by simpa using hi
      simp [rows, hin]
  have weights : (List.range n).flatMap rows = (List.range (subdivided order cs mask).length).map R.weight :=
    flat.trans weighted
  have parentPiece (m i : ℕ) (hi : i < (subdivided order cs mask).length) :
      ∃ j < (tracks order).length, (liftMask (tracks order).length cs m).testBit i = m.testBit j ∧ R.core i ⊆ E.core j := by
    have hl : i < ws.length := size.symm ▸ hi
    obtain ⟨j,hj,hbit⟩ := liftMask_piece cs m row widths hl
    refine ⟨j, j.isLt, hbit, ?_⟩
    intro x hx
    have hmem : x ∈ ws[i].2 := by simpa [rcore, pieceCore, ws, List.getElem?_eq_getElem hl] using hx
    exact (valid j).2.1.mem_iff.mp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,hj,hmem⟩))
  refine ⟨R, rnode, ?_, ?_, ?_, fun i hi ↦ by
    obtain ⟨j,hj,_,hc⟩ := parentPiece 0 i hi
    exact ⟨j,hj,hc⟩⟩
  · intro m i hi bit
    obtain ⟨j,hj,eq,hc⟩ := parentPiece m i hi
    exact ⟨j,hj,eq ▸ bit,hc⟩
  · intro w N fits agree m
    have lift := (liftMask_weight cs m rows rowSizes).symm
    rw [weights] at lift
    calc maskWeight E.weight n m = maskWeight (fun i => (rows i).sum) n m := by
           unfold maskWeight
           exact Finset.sum_congr rfl fun i hi => by dsimp only; rw [sums _ (Finset.mem_range.mp hi)]
         _ = maskWeight w (subdivided order cs mask).length (liftMask n cs m) := by
           rw [lift]
           simp only [List.length_map, List.length_range]
           unfold maskWeight
           exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi, agree _ (Finset.mem_range.mp hi)]
         _ ≤ maskWeight w N (liftMask n cs m) :=
           Finset.sum_le_sum_of_subset (Finset.range_mono fits)
  · have total := congrArg List.sum weights
    rw [List.flatMap_def, List.sum_flatten, List.map_map] at total
    have h := total.symm.trans (congrArg List.sum (List.map_congr_left fun i hi => sums i (List.mem_range.mp hi)))
    simpa only [← List.sum_toFinset R.weight (List.nodup_range : (List.range (subdivided order cs mask).length).Nodup),
      ← List.sum_toFinset E.weight (List.nodup_range : (List.range n).Nodup), List.toFinset_range] using h

variable {V : Type} {G : SimpleGraph V} {P Q : List V}
private theorem bridgeVertices (s : ColorBridge (G := G) (· ∈ P) (· ∈ Q)) :
    s.left ≠ s.right ∧ s.left ∉ Q ∧ s.right ∉ P := by
  have hn := s.positive.ne' ∘ length_eq_zero_iff.mpr
  have hne := mt s.path.nil_iff_eq.mpr hn
  exact ⟨hne, fun h => hne (s.only_right _ s.walk.start_mem_support h),
    fun h => hne (s.only_left _ s.walk.end_mem_support h).symm⟩

private theorem bridgeMarksNodup (s t : ColorBridge (G := G) (· ∈ P) (· ∈ Q))
    (apart : s.walk.support.Disjoint t.walk.support) :
    [s.left, s.right, t.left, t.right].Nodup := by
  have ds := (bridgeVertices s).1
  have dt := (bridgeVertices t).1
  have ne {x y : V} (hx : x ∈ s.walk.support) (hy : y ∈ t.walk.support) : x ≠ y := fun h =>
    apart hx (h ▸ hy)
  simp [ds, dt, ne s.walk.start_mem_support t.walk.start_mem_support,
    ne s.walk.start_mem_support t.walk.end_mem_support, ne s.walk.end_mem_support t.walk.start_mem_support,
    ne s.walk.end_mem_support t.walk.end_mem_support]

private theorem twoHitsInOrder
 {V : Type} {x y : V} (hne : x ≠ y) {l : List V}
    (hx : x ∈ l) (hy : y ∈ l) : [x,y].Sublist l ∨ [y,x].Sublist l := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl (.cons_cons _ (List.singleton_sublist.mpr ((List.mem_cons.mp hy).resolve_left hne.symm)))
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inr (.cons_cons _ (List.singleton_sublist.mpr ((List.mem_cons.mp hx).resolve_left hne)))
    exact (ih hx hy).imp (.cons z) (.cons z)

private theorem chooseOrderMask (xs : List ℕ) (reversed : ℕ → Bool) :
    ∃ m ∈ xs.foldr (fun i (ms : List ℕ) => ms ++ ms.map (· ||| (1 <<< i))) [0],
      ∀ i, m.testBit i = (decide (i ∈ xs) && reversed i) := by
  induction xs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨m, hm, bits⟩ := ih
    by_cases h : reversed x = true
    · refine ⟨m ||| (1 <<< x), List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩), ?_⟩
      intro i
      by_cases hi : i = x
      · subst i
        simp [Nat.testBit_or, Nat.one_shiftLeft, h]
      · simp [Nat.testBit_or, Nat.one_shiftLeft, hi, Ne.symm hi, bits]
    · refine ⟨m, List.mem_append_left _ hm, ?_⟩
      intro i
      by_cases hi : i = x <;> simp [bits, hi, h]

private theorem splitPoints_pair (n al ar bl br mask i : ℕ) {V : Type} (point : ℕ → V) :
    ((splitPoints n [(al,ar),(bl,br)] mask i).map point) =
      let ps := (if i = al then [point (n+4)] else []) ++
        (if i = ar then [point (n+5)] else []) ++
        (if i = bl then [point (n+6)] else []) ++
        (if i = br then [point (n+7)] else [])
      if mask.testBit i then ps.reverse else ps := by
  simp [splitPoints, List.zipIdx, List.append_assoc]
  split_ifs <;> simp [Nat.add_assoc]

private theorem chooseCellOrders {V : Type} (shared : List ℕ) (marks core : ℕ → List V)
    (bound : ∀ i, (marks i).length ≤ 2)
    (single : ∀ i ∉ shared, (marks i).length ≤ 1)
    (nd : ∀ i, (marks i).Nodup) (sub : ∀ i, marks i ⊆ core i) :
    ∃ m ∈ shared.foldr (fun i (ms : List ℕ) => ms ++ ms.map (· ||| (1 <<< i))) [0],
      ∀ i, (if m.testBit i then (marks i).reverse else marks i).Sublist (core i) := by
  classical
  obtain ⟨m, hm, bits⟩ := chooseOrderMask shared (fun i => decide (¬(marks i).Sublist (core i)))
  refine ⟨m, hm, fun i => ?_⟩
  have B := bound i
  have S := sub i
  have N := nd i
  by_cases ok : (marks i).Sublist (core i)
  · simp [bits, ok]
  have two : ∃ x y, marks i = [x,y] := by
    cases hi : marks i with
    | nil => simp [hi] at ok
    | cons x t =>
      cases t with
      | nil =>
        exact (ok (hi ▸ List.singleton_sublist.mpr (S (hi ▸ List.mem_cons_self)))).elim
      | cons y ys =>
        cases ys with
        | nil => exact ⟨x,y,rfl⟩
        | cons z zs => simp [hi] at B
  obtain ⟨x,y,eq⟩ := two
  have mem : i ∈ shared := by
    by_contra hn
    simpa [eq] using single i hn
  have rev := (twoHitsInOrder (x := x) (y := y) (l := core i) (by simpa [eq] using N)
    (S (by simp [eq])) (S (by simp [eq]))).resolve_left (eq ▸ ok)
  have notxy : ¬[x,y].Sublist (core i) := eq ▸ ok
  simpa [bits, mem, eq, notxy] using rev

/-- Order the four endpoints of two disjoint bridges on the path segments.
Only segments containing two endpoints require a choice of direction. -/
theorem orderFourMarks {V : Type} (n al ar bl br : ℕ) (point : ℕ → V) (core : ℕ → List V)
    (left₁ : al < n+1) (right₁ : n+1 ≤ ar) (left₂ : bl < n+1) (right₂ : n+1 ≤ br)
    (distinct : [point (n+4),point (n+5),point (n+6),point (n+7)].Nodup)
    (ha : point (n+4) ∈ core al) (hb : point (n+5) ∈ core ar)
    (hc : point (n+6) ∈ core bl) (hd : point (n+7) ∈ core br) :
    ∃ mask ∈ chordOrderMasks (al,ar) (bl,br),
      ∀ i, ((splitPoints n [(al,ar),(bl,br)] mask i).map point).Sublist (core i) := by
  let marks (i : ℕ) :=
    (if i = al then [point (n+4)] else []) ++ (if i = ar then [point (n+5)] else []) ++
    (if i = bl then [point (n+6)] else []) ++ (if i = br then [point (n+7)] else [])
  let shared := [al,ar].filter (fun s => s == bl || s == br)
  have bound i : (marks i).length ≤ 2 := by
    simp only [marks]
    split_ifs <;> simp_all <;> omega
  have single i (hi : i ∉ shared) : (marks i).length ≤ 1 := by
    simp only [marks]
    split_ifs <;> simp_all [shared] <;> omega
  have nd i : (marks i).Nodup := by
    dsimp only [marks]
    split_ifs <;> simp_all
  have sub i : marks i ⊆ core i := by
    intro x hx
    dsimp only [marks] at hx
    simp only [List.mem_append] at hx
    split_ifs at hx <;> grind
  obtain ⟨m, hm, result⟩ := chooseCellOrders shared marks core bound single nd sub
  exact ⟨m,hm,fun i => splitPoints_pair n al ar bl br m i point ▸ result i⟩

private theorem trackCoreLengths [DecidableEq V] (hp : P.Nodup) (hq : Q.Nodup) :
    let n := (intersectionOrder P Q).length
    (P.splitOnP Q.contains).length = n+1 ∧ (Q.splitOnP P.contains).length = n+1 := by
  have perm := intersection_order_perm hq hp
  simp only [intersectionOrder, List.length_map, pieces_length]
  exact ⟨congrArg (· + 1) perm.length_eq.symm, rfl⟩

private theorem locateBridge [DecidableEq V] (s : ColorBridge (G := G) (· ∈ P) (· ∈ Q)) :
    let l := P.splitOnP Q.contains
    let r := Q.splitOnP P.contains
    ∃ i j, i < l.length ∧ l.length ≤ j ∧ j < l.length + r.length ∧
      s.left ∈ atPart (trackParts P Q) i ∧ s.right ∈ atPart (trackParts P Q) j := by
  obtain ⟨_, hl, hr⟩ := bridgeVertices s
  obtain ⟨a, ha, hx⟩ := List.mem_flatten.mp
    (show s.left ∈ (P.splitOnP Q.contains).flatten by simp [pieces_flatten, s.left_mem, hl])
  obtain ⟨b, hb, hy⟩ := List.mem_flatten.mp
    (show s.right ∈ (Q.splitOnP P.contains).flatten by simp [pieces_flatten, s.right_mem, hr])
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  dsimp only
  refine ⟨i, (P.splitOnP Q.contains).length + j, hi, by omega, by omega, ?_, ?_⟩
  · simpa only [trackParts, atPart, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some] using hx
  · simpa only [trackParts, atPart, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hj, Option.getD_some] using hy

private theorem locateTwoBridges [DecidableEq V] (hp : P.Nodup) (hq : Q.Nodup)
    (s t : ColorBridge (G := G) (· ∈ P) (· ∈ Q)) (apart : s.walk.support.Disjoint t.walk.support)
    (point : ℕ → V) :
    let n := (intersectionOrder P Q).length
    let core := atPart (trackParts P Q)
    point (n+4) = s.left → point (n+5) = s.right → point (n+6) = t.left → point (n+7) = t.right →
    ∃ (a b : ℕ × ℕ) (mask : ℕ),
      a.1 < n+1 ∧ n+1 ≤ a.2 ∧ a.2 < 2*(n+1) ∧ b.1 < n+1 ∧ n+1 ≤ b.2 ∧ b.2 < 2*(n+1) ∧
      s.left ∈ core a.1 ∧ s.right ∈ core a.2 ∧ t.left ∈ core b.1 ∧ t.right ∈ core b.2 ∧
      mask ∈ chordOrderMasks a b ∧ ∀ i, ((splitPoints n [a,b] mask i).map point).Sublist (core i) := by
  intro n core sl sr tl tr
  obtain ⟨lenP,lenQ⟩ := trackCoreLengths hp hq
  obtain ⟨al,ar,hal,har,har',s₁,s₂⟩ := locateBridge s
  obtain ⟨bl,br,hbl,hbr,hbr',t₁,t₂⟩ := locateBridge t
  rw [lenP] at hal har hbl hbr
  have ds := bridgeMarksNodup s t apart
  obtain ⟨mask,order,h⟩ := orderFourMarks n al ar bl br point core hal har hbl hbr
    (by simpa only [sl,sr,tl,tr] using ds)
    (sl ▸ s₁) (sr ▸ s₂) (tl ▸ t₁) (tr ▸ t₂)
  exact ⟨(al,ar),(bl,br),mask,hal,har,by omega,hbl,hbr,by omega,s₁,s₂,t₁,t₂,order,h⟩

private theorem orderOneChord {a b n : ℕ} (diff : a ≠ b) (point : ℕ → V) (core : ℕ → List V)
    (ha : point (n+4) ∈ core a) (hb : point (n+5) ∈ core b) (i : ℕ) :
    ((splitPoints n [(a,b)] 0 i).map point).Sublist (core i) := by
  simp [splitPoints, List.zipIdx]
  split_ifs <;> simp_all

private def coveredBy {V : Type} {G : SimpleGraph V} {es : Layout} {active : Set ℕ}
    (E : Embedding G es active) (P Q : List V) : Prop :=
  (∀ i x, E.node i = some x → x ∈ P ∨ x ∈ Q) ∧
  ∀ i < es.length, ∀ x ∈ E.core i, x ∈ P ∨ x ∈ Q

private lemma covered_pair {V : Type} [DecidableEq V] {G : SimpleGraph V} {P Q : List V}
    (hp : P.Nodup) (hq : Q.Nodup) (pc : P.IsChain G.Adj) (qc : Q.IsChain G.Adj) :
    coveredBy (pairEmbedding hp hq pc qc) P Q := by
  constructor
  · intro i x hx
    have h : x ∈ P ∩ Q := List.mem_of_getElem? hx
    exact .inl (by simpa using (List.mem_of_mem_inter_left h))
  · intro i _ x hx
    rcases mem_trackParts.mp (List.mem_flatten.mpr ⟨_, (atPart_mem hx).2, hx⟩) with h | h
    · exact .inl h.1
    · exact .inr h.1

private lemma covered_refined {V : Type} {G : SimpleGraph V} {es refined : Layout}
    {E : Embedding G es Set.univ} {R : Embedding G refined Set.univ} {P Q : List V}
    {offset : ℕ} {points : List V} (old : coveredBy E P Q)
    (nodes : R.node = extendedNode E.node offset points)
    (parents : ∀ i < refined.length, ∃ j < es.length, R.core i ⊆ E.core j)
    (marks : ∀ x ∈ points, x ∈ P ∨ x ∈ Q) : coveredBy R P Q := by
  constructor
  · intro i x hx
    rw [nodes, extendedNode] at hx
    split at hx
    · exact old.1 i x hx
    · exact marks x (List.mem_of_getElem? hx)
  · intro i hi x hx
    obtain ⟨j,hj,hsub⟩ := parents i hi
    exact old.2 j hj x (hsub hx)

private theorem ColorBridge.interior_avoids {V : Type} {G : SimpleGraph V} {P Q : List V}
    (s : ColorBridge (G := G) (· ∈ P) (· ∈ Q)) {x : V} (hx : x ∈ P ∨ x ∈ Q) :
    x ∉ bridgeInterior s.walk := by
  intro hi
  obtain ⟨h,hl,hr⟩ := bridge_interior_mem s.positive s.path hi
  exact hx.elim (fun hP ↦ hl (s.only_left x h hP)) (fun hQ ↦ hr (s.only_right x h hQ))

private theorem no_full_packing {V : Type} {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    {es : Layout} {base count k : ℕ}
    (T : Embedding G es {i | base ≤ i ∨ (fullMask base).testBit i = true}) (hp : IsLongestPath p)
    (fits : base ≤ es.length) (positive : ∀ i, base ≤ i → i < es.length → 0 < T.weight i)
    (total : ∑ i ∈ Finset.range base, T.weight i = 2*(2*(p.length+1))) :
    ¬ addsBridge (routes k es) ((routes k es).filter (fun m ↦ 1 <<< base ≤ m))
      base count (fullMask base) 0 :=
  packing_no T hp positive (by rw [fullMask_weight _ fits, zeroMask_weight, total]; omega)

private theorem oneBridge_forbids {V : Type} {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    {P Q : List V} {order : List ℕ} {ab : ℕ × ℕ} {o : ℕ}
    (hp : IsLongestPath p) (s : ColorBridge (G := G) (· ∈ P) (· ∈ Q))
    (R : Embedding G (subdivided order [ab] o) Set.univ)
    (covered : coveredBy R P Q)
    (left : R.node (order.length+4) = some s.left) (right : R.node (order.length+5) = some s.right)
    (size : (subdivided order [ab] o).length = (tracks order).length + 2)
    (total : ∑ i ∈ Finset.range (subdivided order [ab] o).length, R.weight i = 2*(2*(p.length+1))) :
    ¬ bridgesContradict order [ab] o := by
  let es := subdivided order [ab] o
  let base := es.length
  let n := order.length
  let B : Set ℕ := {i | base ≤ i ∨ (fullMask base).testBit i = true}
  obtain ⟨T, _, keep, _, ws⟩ := R.withBridge (B := B) s.walk s.positive s.path left right
    (by simp) (fun i hi _ x hx ↦ s.interior_avoids (covered.2 i hi x hx))
    (fun i x h ↦ s.interior_avoids (covered.1 i x h))
  have no := no_full_packing (k := n+6) (count := 1) T hp (by simp [base,es]) (by
    intro i hi hi'
    have eq : i = base := by simp [base,es] at *; omega
    rw [eq]
    change 0 < T.weight es.length
    rw [ws]
    exact Nat.mul_pos (by decide) s.positive) (by
      rw [← total]
      exact Finset.sum_congr rfl fun i hi ↦ (keep i (Finset.mem_range.mp hi)).2)
  simpa [bridgesContradict, withBridges, List.range_succ, es, base, n, size, Nat.add_assoc] using no

private theorem twoBridge_forbids {V : Type} {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    {P Q : List V} {order : List ℕ} {ch₁ ch₂ : ℕ × ℕ} {o : ℕ}
    (hp : IsLongestPath p) (s t : ColorBridge (G := G) (· ∈ P) (· ∈ Q))
    (apart : s.walk.support.Disjoint t.walk.support)
    (R : Embedding G (subdivided order [ch₁,ch₂] o) Set.univ)
    (covered : coveredBy R P Q)
    (ls : R.node (order.length+4) = some s.left) (rs : R.node (order.length+5) = some s.right)
    (lt : R.node (order.length+6) = some t.left) (rt : R.node (order.length+7) = some t.right)
    (size : (subdivided order [ch₁,ch₂] o).length = (tracks order).length + 4)
    (total : ∑ i ∈ Finset.range (subdivided order [ch₁,ch₂] o).length, R.weight i = 2*(2*(p.length+1))) :
    ¬ bridgesContradict order [ch₁,ch₂] o := by
  let es := subdivided order [ch₁,ch₂] o
  let base := es.length
  let n := order.length
  let B : Set ℕ := {i | base ≤ i ∨ (fullMask base).testBit i = true}
  obtain ⟨T, _, keep, ws, wt⟩ := R.withTwoBridges (B := B) s.walk t.walk
    s.positive s.path t.positive t.path ls rs lt rt (by simp)
    (fun i hi _ x hx ↦ s.interior_avoids (covered.2 i hi x hx))
    (fun i hi _ x hx ↦ t.interior_avoids (covered.2 i hi x hx))
    (fun i x hx ↦ s.interior_avoids (covered.1 i x hx))
    (fun i x hx ↦ t.interior_avoids (covered.1 i x hx)) apart
  have no := no_full_packing (k := n+8) (count := 2) T hp (by simp [base,es]) (by
    intro i hi hi'
    have cases : i = base ∨ i = base+1 := by simp [base,es] at *; omega
    rcases cases with eq | eq
    · rw [eq, ws]; exact Nat.mul_pos (by decide) s.positive
    · rw [eq, wt]; exact Nat.mul_pos (by decide) t.positive) (by
      rw [← total]
      exact Finset.sum_congr rfl fun i hi ↦ (keep i (Finset.mem_range.mp hi)).2)
  simpa [bridgesContradict, withBridges, List.range_succ, es, base, n, size, Nat.add_assoc] using no

section
variable {V : Type} {G : SimpleGraph V} {a b c d : V}
private theorem twoBridgeCertificate {p : List ℕ} (possible : twoBridges p)
    {a b : ℕ × ℕ} {m : ℕ}
    (la : a.1 < p.length + 1) (ra : p.length+1 ≤ a.2) (ua : a.2 < 2*(p.length+1))
    (lb : b.1 < p.length + 1) (rb : p.length+1 ≤ b.2) (ub : b.2 < 2*(p.length+1))
    (order : m ∈ chordOrderMasks a b) :
    bridgesContradict p [a] 0 ∨ bridgesContradict p [b] 0 ∨ bridgesContradict p [a,b] m := by
  by_cases ha : bridgesContradict p [a] 0
  · exact .inl ha
  by_cases hb : bridgesContradict p [b] 0
  · exact .inr (.inl hb)
  let n := p.length + 1
  let opposite := (List.range n).flatMap fun i => (List.range n).map fun j => (i,j+n)
  have covers (c : ℕ × ℕ) (l : c.1 < n) (r : n ≤ c.2) (u : c.2 < 2*n) : c ∈ opposite := by
    refine List.mem_flatMap.mpr ⟨_, List.mem_range.mpr l, List.mem_map.mpr ?_⟩
    exact ⟨c.2-n, List.mem_range.mpr (by omega), Prod.ext rfl (by dsimp; omega)⟩
  let unresolved := opposite.filter (fun c => !bridgesContradict p [c] 0)
  have hA : a ∈ unresolved := List.mem_filter.mpr ⟨covers a la ra ua, by simpa using ha⟩
  have hB : b ∈ unresolved := List.mem_filter.mpr ⟨covers b lb rb ub, by simpa using hb⟩
  exact .inr (.inr (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp possible a hA) b hB) m order))

private theorem baseTracksSize (order : List ℕ) : (tracks order).length = 2*(order.length+1) := by
  simp [tracks, consecutive]
  omega

private theorem refinedPairTracks [DecidableEq V] {a b c d : V} {p : G.Walk a b} {q : G.Walk c d}
    (hp : IsLongestPath p) (hq : IsLongestPath q) (cs : Layout) (mask : ℕ)
    (points : List V) (fallback : V) :
    let order := intersectionOrder p.support q.support
    let E := pairEmbedding hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support q.isChain_adj_support
    points.length = 2*cs.length → points.Nodup →
    (∀ e ∈ cs, e.1 < (tracks order).length ∧ e.2 < (tracks order).length) →
    (∀ i, ((splitPoints order.length cs mask i).map (pointValue (order.length+4) points fallback)).Sublist (E.core i)) →
    ∃ R : Embedding G (subdivided order cs mask) Set.univ,
      R.node = extendedNode E.node (order.length+4) points ∧
      (∀ i < (subdivided order cs mask).length, ∃ j < (tracks order).length, R.core i ⊆ E.core j) ∧
      (subdivided order cs mask).length = (tracks order).length + 2*cs.length ∧
      (∑ i ∈ Finset.range (subdivided order cs mask).length, R.weight i) = 2*(2*(p.length+1)) := by
  intro order E len distinct bounded ordered
  have pe := intersectionOrder_perm hp.1.support_nodup hq.1.support_nodup
  have hn : order.length = (p.support ∩ q.support).length := by simpa [order] using pe.length_eq
  have perm : order.Perm (List.range order.length) := by simpa [hn] using pe
  have ghost (i : ℕ) : E.node i = none ↔ order.length ≤ i := by
    change (p.support ∩ q.support)[i]? = none ↔ order.length ≤ i
    rw [List.getElem?_eq_none_iff, hn]
  obtain ⟨R,node,_,_,total,cores⟩ := refineTracks E perm cs mask points fallback len distinct bounded
    (fun i => ordered i) (markedTrackLeaves perm E.node ghost cs mask points len)
  refine ⟨R,node,cores,subdivided_length cs mask bounded,?_⟩
  rw [total]
  have mass := pairEmbedding_total hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support q.isChain_adj_support
  have eq := Nat.le_antisymm (hp.2 _ _ _ hq.1) (hq.2 _ _ _ hp.1)
  rw [← List.sum_toFinset E.weight (List.nodup_range : (List.range (tracks order).length).Nodup)] at mass
  rw [List.toFinset_range, length_support, length_support] at mass
  exact mass.trans (by omega)

/-- Two disjoint connectors give a longer pair of routes for each order certified by this test. -/
private theorem twoBridgeCase [DecidableEq V] {a b c d e f : V}
    {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}
    (conn : G.Connected) (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (noCommon : ¬∃ x ∈ r.support, x ∈ p.support ∧ x ∈ q.support)
    (manyP : 2 ≤ (r.support.toFinset ∩ p.support.toFinset).card)
    (manyQ : 2 ≤ (r.support.toFinset ∩ q.support.toFinset).card)
    (checked : twoBridges (intersectionOrder p.support q.support)) : False := by
  let ord := intersectionOrder p.support q.support
  let n := ord.length
  let E := pairEmbedding hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support q.isChain_adj_support
  have B := covered_pair hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support q.isChain_adj_support
  obtain ⟨s,t,_,_,apart⟩ := disjointLongestPathBridges conn hp hq hr noCommon manyP manyQ
  let four := [s.left,s.right,t.left,t.right]
  let pt := pointValue (n+4) four s.left
  have p0 : pt (n+4) = s.left := by simp [pt, four, pointValue]
  have p1 : pt (n+5) = s.right := by simp [pt, four, pointValue]
  have p2 : pt (n+6) = t.left := by simp [pt, four, pointValue]
  have p3 : pt (n+7) = t.right := by simp [pt, four, pointValue]
  obtain ⟨A,C,m,al,ar,atop,cl,cr,ctop,sl,sr,tl,tr,ms,ordered⟩ :=
    locateTwoBridges hp.1.support_nodup hq.1.support_nodup s t apart pt p0 p1 p2 p3
  have edgeCount : (tracks ord).length = 2*(n+1) := baseTracksSize ord
  have nA : A.1 ≠ A.2 := by omega
  have nC : C.1 ≠ C.2 := by omega
  have Avalid : A.1 < (tracks ord).length ∧ A.2 < (tracks ord).length := by dsimp [n,ord] at *; omega
  have Cvalid : C.1 < (tracks ord).length ∧ C.2 < (tracks ord).length := by dsimp [n,ord] at *; omega
  have one (u : ColorBridge (G := G) (· ∈ p.support) (· ∈ q.support)) (F : ℕ × ℕ)
      (valid : F.1 < (tracks ord).length ∧ F.2 < (tracks ord).length) (diff : F.1 ≠ F.2)
      (left : u.left ∈ E.core F.1) (right : u.right ∈ E.core F.2) : ¬bridgesContradict ord [F] 0 := by
    let vals := [u.left,u.right]
    let get := pointValue (n+4) vals u.left
    have marks : ∀ i, ((splitPoints n [F] 0 i).map get).Sublist (E.core i) :=
      orderOneChord diff get E.core (by simpa [get, vals, pointValue] using left)
        (by simpa [get, vals, pointValue] using right)
    obtain ⟨R,nodes,parent,size,total⟩ := refinedPairTracks hp hq [F] 0 vals u.left rfl
      (by simp [vals,(bridgeVertices u).1]) (by simpa using valid) marks
    have cover := covered_refined B nodes parent (by
      intro x hx
      simp [vals] at hx
      rcases hx with rfl | rfl
      · exact .inl u.left_mem
      · exact .inr u.right_mem)
    apply oneBridge_forbids hp u R cover _ _ size total
    · simp [nodes, extendedNode, vals]
    · simp [nodes, extendedNode, vals]
  rcases twoBridgeCertificate checked al ar atop cl cr ctop ms with bad | bad | bad
  · exact one s A Avalid nA sl sr bad
  · exact one t C Cvalid nC tl tr bad
  have bounded : ∀ F ∈ [A,C], F.1 < (tracks ord).length ∧ F.2 < (tracks ord).length := by
    intro F h
    rcases List.mem_cons.mp h with rfl | h
    · exact Avalid
    · exact List.mem_singleton.mp h ▸ Cvalid
  obtain ⟨R,nodes,parent,size,total⟩ := refinedPairTracks hp hq [A,C] m four s.left rfl
    (bridgeMarksNodup s t apart) bounded ordered
  have cover := covered_refined B nodes parent (by
    intro x hx
    simp [four] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact .inl s.left_mem
    · exact .inr s.right_mem
    · exact .inl t.left_mem
    · exact .inr t.right_mem)
  exact twoBridge_forbids hp s t apart R cover
    (by simp [nodes, extendedNode, four])
    (by simp [nodes, extendedNode, four])
    (by simp [nodes, extendedNode, four])
    (by simp [nodes, extendedNode, four]) size total bad

end

-- A vertex off the common set belongs to a rerouting exactly when that rerouting uses its segment.
private def hitsLabel {V : Type*} (label : V → Option ℕ) (m : ℕ) (v : V) : Prop :=
  ∃ e, label v = some e ∧ m.testBit e = true

private theorem endpointMask {a b m : ℕ} (yes : m.testBit a = true) (no : m.testBit b = false) :
    m &&& ((1 <<< a) ||| (1 <<< b)) = 1 <<< a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases ha : a = i
  · subst i; simp [yes]
  by_cases hb : b = i
  · subst i; simp [no, ha]
  simp [ha, hb]

private theorem intervalBridgeCertificate {V : Type*} (p : List ℕ) (ab : ℕ × ℕ)
    (longs : List ℕ) (critical : criticalInterval p longs ab = true)
    (region : Set V) (u v : V) (hu : u ∈ region) (hv : v ∈ region) (hne : u ≠ v)
    (label : V → Option ℕ) (lu : label u = some ab.1) (lv : label v = some ab.2)
    (hits : ∀ m ∈ longs, ∃ z ∈ region, hitsLabel label m z)
    {A B : ℕ} (hlA : A ∈ longs) (hlB : B ∈ longs)
    (left : ∀ z ∈ region, hitsLabel label A z ↔ z = u)
    (right : ∀ z ∈ region, hitsLabel label B z ↔ z = v) :
    let s := (tracks p).length
    let cs := [ab]
    let base := s + 2
    let paths := routes (p.length+6) (withBridges p cs 0)
    let bridgePaths := paths.filter (fun m => 1 <<< base ≤ m)
    addsBridge paths bridgePaths base 1 (liftMask s cs (A ||| B)) (liftMask s cs (A &&& B)) = true := by
  have atU (m : ℕ) : hitsLabel label m u ↔ m.testBit ab.1 := by simp [hitsLabel, lu]
  have atV (m : ℕ) : hitsLabel label m v ↔ m.testBit ab.2 := by simp [hitsLabel, lv]
  have hAu := (atU A).mp ((left u hu).mpr rfl)
  have hAv : A.testBit ab.2 = false := Bool.eq_false_iff.mpr fun h => hne.symm ((left v hv).mp ((atV A).mpr h))
  have hBu : B.testBit ab.1 = false := Bool.eq_false_iff.mpr fun h => hne ((right u hu).mp ((atU B).mpr h))
  have hBv := (atV B).mp ((right v hv).mpr rfl)
  have ha := endpointMask hAu hAv
  have hb := endpointMask hBv hBu
  rw [Nat.or_comm] at hb
  dsimp only [criticalInterval] at critical
  simp only [List.all_eq_true, List.mem_filter, beq_iff_eq, Bool.or_eq_true] at critical
  rcases critical _ ⟨hlA, ha⟩ _ ⟨hlB, hb⟩ with (missing | packed)
  · simp only [List.any_eq_true, Bool.and_eq_true, within, beq_iff_eq] at missing
    obtain ⟨m, hm, sub, ends⟩ := missing
    obtain ⟨z, hz, e, he, used⟩ := hits m hm
    have rel := congrArg (fun n : ℕ => n.testBit e) sub
    simp only [Nat.testBit_and, Nat.testBit_or, used, Bool.true_and, Bool.or_eq_true] at rel
    have empty := congrArg (fun n : ℕ => n.testBit e) ends
    simp only [Nat.testBit_and, Nat.testBit_or, used, Bool.true_and, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, Nat.zero_testBit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at empty
    rcases rel with ha | hb
    · have hzu := (left z hz).mp ⟨e, he, ha⟩
      exact (empty.1 (Option.some.inj (lu.symm.trans (hzu ▸ he)))).elim
    · have hzv := (right z hz).mp ⟨e, he, hb⟩
      exact (empty.2 (Option.some.inj (lv.symm.trans (hzv ▸ he)))).elim
  · exact packed

section

variable {V : Type*} {G : SimpleGraph V} {a b : V}

-- Removing either endpoint of a shortest subwalk meeting every set misses one set.
private theorem shortestMeetingSubwalk {ι : Type*} (sets : ι → Set V) (r : G.Walk a b)
    (hr : r.IsPath) (hits : ∀ i, ∃ x ∈ r.support, x ∈ sets i)
    (noCommon : ¬ ∃ x ∈ r.support, ∀ i, x ∈ sets i) :
    ∃ (u v : V) (s : G.Walk u v), s.IsSubwalk r ∧ s.IsPath ∧ u ≠ v ∧
      (∀ i, ∃ x ∈ s.support, x ∈ sets i) ∧
      (∃ i, ∀ x ∈ s.support, x ∈ sets i ↔ x = u) ∧
      (∃ j, ∀ x ∈ s.support, x ∈ sets j ↔ x = v) := by
  classical
  let meets (l : List V) := ∀ i, ∃ x ∈ l, x ∈ sets i
  let candidate (n : ℕ) := ∃ (u v : V) (s : G.Walk u v),
    s.IsSubwalk r ∧ meets s.support ∧ s.length = n
  have existsCandidate : ∃ n, candidate n := ⟨_, a, b, r, r.isSubwalk_rfl, hits, rfl⟩
  obtain ⟨u, v, s, hsub, hs, hlen⟩ := Nat.find_spec existsCandidate
  have simple := Walk.isPath_of_isSubwalk hsub hr
  have nonempty : ¬ s.Nil := by
    intro empty
    apply noCommon
    refine ⟨u, hsub.support_subset s.start_mem_support, ?_⟩
    intro i
    simpa [Walk.nil_iff_support_eq.mp empty] using hs i
  have minimal {c d : V} (t : G.Walk c d) (ht : t.IsSubwalk r) (hlt : t.length < s.length) :
      ¬ meets t.support := fun hits' ↦ Nat.find_min existsCandidate (hlen ▸ hlt) ⟨c, d, t, ht, hits', rfl⟩
  have left := minimal s.tail hsub.tail (by have := Walk.length_tail_add_one nonempty; omega)
  have right := minimal s.dropLast hsub.dropLast (by have := Walk.length_dropLast_add_one nonempty; omega)
  simp only [meets, not_forall, not_exists, not_and] at left right
  obtain ⟨i, hi⟩ := left
  obtain ⟨j, hj⟩ := right
  have onlyU (x) (hx : x ∈ s.support) (hm : x ∈ sets i) : x = u := by
    rw [← Walk.cons_support_tail nonempty, List.mem_cons] at hx
    exact hx.resolve_right (fun h ↦ hi x h hm)
  have onlyV (x) (hx : x ∈ s.support) (hm : x ∈ sets j) : x = v := by
    rw [← Walk.support_dropLast_concat nonempty, List.mem_append, List.mem_singleton] at hx
    exact hx.resolve_left (fun h ↦ hj x h hm)
  obtain ⟨x, hx, hxi⟩ := hs i
  obtain ⟨y, hy, hyj⟩ := hs j
  refine ⟨u, v, s, hsub, simple, fun he ↦ nonempty (simple.nil_iff_eq.mpr he), hs, ?_, ?_⟩
  · exact ⟨i, fun z hz ↦ ⟨onlyU z hz, fun he ↦ he ▸ onlyU x hx hxi ▸ hxi⟩⟩
  · exact ⟨j, fun z hz ↦ ⟨onlyV z hz, fun he ↦ he ▸ onlyV y hy hyj ▸ hyj⟩⟩
end

private structure IntervalChord {V : Type} {G : SimpleGraph V} {s t : V} (r : G.Walk s t)
    (label : V → Option ℕ) (p : List ℕ) where
  u : V
  v : V
  path : G.Walk u v
  simple : path.IsPath
  support_sub : path.support ⊆ r.support
  distinct : u ≠ v
  l : ℕ
  h : ℕ
  ordered : l < h
  hi_lt : h < (tracks p).length
  start_label : label u = some l
  end_label : label v = some h
  A : ℕ
  B : ℕ
  mem_A : A ∈ longRoutes p
  mem_B : B ∈ longRoutes p
  only_A : ∀ z ∈ path.support, hitsLabel label A z ↔ z = u
  only_B : ∀ z ∈ path.support, hitsLabel label B z ↔ z = v
  certificate :
    let n := (tracks p).length
    let cs := [(l,h)]
    let paths := routes (p.length+6) (withBridges p cs 0)
    addsBridge paths (paths.filter fun m => 1 <<< (n+2) ≤ m) (n+2) 1
      (liftMask n cs (A ||| B)) (liftMask n cs (A &&& B)) = true

/-- In a minimal interval the two reference routes meet the connector only at its endpoints. -/
private theorem impossibleIntervalChord {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b c d e f : V}
    {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}
    (hp : IsLongestPath p) (hq : IsLongestPath q)
    (avoid3 : ¬∃ v, v ∈ p.support ∧ v ∈ q.support ∧ v ∈ r.support)
    (I : IntervalChord r (interiorLabel (trackParts p.support q.support)) (intersectionOrder p.support q.support)) : False := by
  let E := pairEmbedding hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support q.isChain_adj_support
  let order := intersectionOrder p.support q.support
  let n := order.length
  let s := (tracks order).length
  let cs : Layout := [(I.l,I.h)]
  let U := liftMask s cs (I.A ||| I.B)
  let D := liftMask s cs (I.A &&& I.B)
  let raw := subdivided order cs 0
  let points := [I.u,I.v]
  let left := n + 4
  let right := n + 5
  have perm₀ := intersectionOrder_perm hp.1.support_nodup hq.1.support_nodup
  have hn : n = (p.support ∩ q.support).length := by simpa [n,order] using perm₀.length_eq
  have perm : order.Perm (List.range order.length) := by change order.Perm (List.range n); simpa [hn] using perm₀
  have inCore {x : V} {i : ℕ} : x ∈ E.core i ↔ interiorLabel (trackParts p.support q.support) x = some i :=
    (interiorLabel_some (interiors_nodup hp.1.support_nodup hq.1.support_nodup)).symm
  have len : points.length = 2*cs.length := rfl
  have bound : ∀ ch ∈ cs, ch.1 < s ∧ ch.2 < s := by
    intro ch hc
    simp only [cs, List.mem_singleton] at hc
    subst ch
    exact ⟨I.ordered.trans I.hi_lt,I.hi_lt⟩
  have ghost i : E.node i = none ↔ order.length ≤ i := by
    change (p.support ∩ q.support)[i]? = none ↔ n ≤ i
    rw [List.getElem?_eq_none_iff,hn]
  have distinct : points.Nodup := by simp [points,I.distinct]
  have markOrder (i : Fin s) : ((splitPoints n cs 0 i).map (pointValue left points I.u)).Sublist (E.core i) := by
    exact orderOneChord I.ordered.ne (pointValue left points I.u) E.core
      (by simpa [left, points, pointValue] using inCore.mpr I.start_label)
      (by simpa [left, points, pointValue] using inCore.mpr I.end_label) i
  obtain ⟨R,hnodes,parent,transport,_⟩ := refineTracks E perm cs 0 points I.u len distinct bound markOrder
    (markedTrackLeaves perm E.node ghost cs 0 points len)
  have size : raw.length = s+2 := by
    change (splitLayout (tracks order) (splitPoints order.length cs 0)).length = s+2
    have H := subdivided_length (p := order) cs 0 bound
    exact H
  have newEdges : withBridges order cs 0 = raw ++ [(left,right)] := by simp [withBridges, raw, cs, left, right, n, List.range_succ]
  have lenS : 0 < I.path.length := by
    by_contra! h
    exact I.distinct (SimpleGraph.Walk.eq_of_length_eq_zero (by omega : I.path.length = 0))
  change R.node = extendedNode E.node (n+4) points at hnodes
  have lnode : R.node left = some I.u := by simp [hnodes,left, extendedNode,points]
  have rnode : R.node right = some I.v := by simp [hnodes,right, extendedNode,points,show n+5-(n+4)=1 by omega]
  have avoid (i : ℕ) (hi : i < raw.length) (hactive : i ∈ {j : ℕ | s+2 ≤ j ∨ U.testBit j = true}) :
      (R.core i).Disjoint (bridgeInterior I.path) := by
    have bit : U.testBit i := hactive.resolve_left (by omega)
    obtain ⟨j,hj,hbit,hcore⟩ := parent (I.A ||| I.B) i hi bit
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    intro x hxr hxs
    obtain ⟨hs,hu,hv⟩ := bridge_interior_mem lenS I.simple hxs
    have hl := inCore.mp (hcore hxr)
    rcases hbit with ha | hb
    · exact hu ((I.only_A x hs).mp ⟨j,hl,ha⟩)
    · exact hv ((I.only_B x hs).mp ⟨j,hl,hb⟩)
  have noNode (i : ℕ) (x : V) (hnode : R.node i = some x) : x ∉ bridgeInterior I.path := by
    intro hxs
    obtain ⟨hs,hu,hv⟩ := bridge_interior_mem lenS I.simple hxs
    rw [hnodes,extendedNode] at hnode
    split at hnode
    · exact pair_node_off_third hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support q.isChain_adj_support avoid3 (I.support_sub hs) i hnode
    · have hmem := List.mem_of_getElem? hnode
      simp only [points,List.mem_cons,List.not_mem_nil,or_false] at hmem
      exact hmem.elim hu hv
  obtain ⟨T,_,keep,_,weight⟩ := R.withBridge (B := {j : ℕ | s+2 ≤ j ∨ U.testBit j = true})
    I.path lenS I.simple lnode rnode (by simp) avoid noNode
  let es := raw ++ [(left,right)]
  have hN : raw.length ≤ es.length := by simp [es]
  have ref : 2*(2*(p.length+1)) ≤ maskWeight T.weight es.length U + maskWeight T.weight es.length D := by
    have wa := pair_long_weight hp hq I.mem_A
    have wb := pair_long_weight hp hq I.mem_B
    have tr := transport T.weight es.length hN (fun i hi => (keep i hi).2)
    have wh := Nat.add_le_add (tr (I.A ||| I.B)) (tr (I.A &&& I.B))
    rw [union_and_weight] at wh
    change maskWeight E.weight s I.A = _ at wa
    change maskWeight E.weight s I.B = _ at wb
    change maskWeight E.weight s I.A + maskWeight E.weight s I.B ≤ _ at wh
    rw [wa,wb] at wh
    exact (by omega : 2*(2*(p.length+1)) ≤ 2*(p.length+1) + 2*(p.length+1)).trans wh
  have hcert := I.certificate
  change addsBridge (routes (n+6) (withBridges order cs 0)) _ (s+2) 1 U D = true at hcert
  rw [newEdges] at hcert
  apply packing_no T hp (base := s+2) (D := D) (count := 1) (k := n+6) _ ref hcert
  intro i hbase hi
  have eq : i = raw.length := by change i < es.length at hi; simp [es] at hi; omega
  subst i
  change T.weight raw.length = 2 * I.path.length at weight
  rw [weight]
  omega

private theorem reverse_intersection {V : Type*} [DecidableEq V] (xs ys : List V) :
    xs.reverse ∩ ys = (xs ∩ ys).reverse := by simp [List.inter_def]

private theorem reverse_index {V : Type*} [DecidableEq V] {xs : List V} (nd : xs.Nodup)
    {v : V} (hv : v ∈ xs) : xs.reverse.idxOf v = xs.length-1-xs.idxOf v := by
  let i := xs.idxOf v
  let j := xs.length-1-i
  have hi : i < xs.length := List.idxOf_lt_length_iff.mpr hv
  have hj : j < xs.reverse.length := by simp; dsimp [j]; omega
  have eq : xs.reverse[j] = v := by
    simpa only [List.getElem_reverse, show xs.length-1-j = i by dsimp [j]; omega] using
      (show xs[i] = v from List.getElem_idxOf hi)
  have hr : xs.reverse.Nodup := by simpa using nd
  exact (congrArg (fun x => xs.reverse.idxOf x) eq.symm).trans (hr.idxOf_getElem j hj)

private theorem order_reverse_first {V : Type*} [DecidableEq V] {xs ys : List V}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    intersectionOrder xs.reverse ys =
      (intersectionOrder xs ys).map (fun i => (intersectionOrder xs ys).length-1-i) := by
  have len := (intersection_order_perm hy hx).length_eq
  simp only [intersectionOrder, List.inter_reverse, reverse_intersection, List.length_map, List.map_map]
  apply List.map_congr_left
  intro x hx'
  simpa [Function.comp_def, len] using reverse_index (hx.inter ys)
    ((intersection_order_perm hy hx).subset hx')

private theorem order_reverse_second {V : Type*} [DecidableEq V] (xs ys : List V) :
    intersectionOrder xs ys.reverse = (intersectionOrder xs ys).reverse := by
  simp [intersectionOrder, reverse_intersection]

private theorem order_transpose {V : Type*} [DecidableEq V] {xs ys : List V}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    intersectionOrder ys xs =
      (List.range (intersectionOrder xs ys).length).map (fun i => (intersectionOrder xs ys).idxOf i) := by
  let cuts := xs ∩ ys
  let other := ys ∩ xs
  let order := intersectionOrder xs ys
  have perm : cuts.Perm other := intersection_order_perm hx hy
  have perms := intersectionOrder_perm hx hy
  have nd : order.Nodup := perms.nodup_iff.mpr List.nodup_range
  have size : order.length = cuts.length := by simpa [order,cuts] using perms.length_eq
  change (cuts.map fun x => other.idxOf x) = (List.range order.length).map (fun i => order.idxOf i)
  apply List.ext_getElem (by simp [size])
  intro i hi _
  have bound : i < cuts.length := by simpa using hi
  let k := other.idxOf cuts[i]
  have hk : k < other.length := List.idxOf_lt_length_iff.mpr (perm.subset (List.getElem_mem bound))
  have hk' : k < order.length := by simpa only [size, perm.length_eq] using hk
  have eq : order[k] = i := by
    change (other.map (fun x => cuts.idxOf x))[k]'(by simpa using hk) = i
    simp only [List.getElem_map, show other[k] = cuts[i] from List.getElem_idxOf hk]
    exact (hx.inter ys).idxOf_getElem i bound
  simp only [List.getElem_map, List.getElem_range]
  change k = order.idxOf i
  exact (nd.idxOf_getElem k hk').symm.trans (congrArg (fun x => order.idxOf x) eq)

private theorem hasSelectedIntervalChord {V : Type} {G : SimpleGraph V} {s t : V} (r : G.Walk s t)
    (conn : G.Connected) (hr : IsLongestPath r) (label : V → Option ℕ) (p : List ℕ)
    (family : List ℕ) (select : ∀ m ∈ family, m ∈ longRoutes p)
    (apart : ∃ x ∈ family, ∃ y ∈ family, x &&& y = 0)
    (cases_ok : (pairs (List.range (tracks p).length)).all (criticalInterval p family))
    (bound : ∀ x ∈ r.support, ∀ e, label x = some e → e < (tracks p).length)
    (realize : ∀ m ∈ longRoutes p, ∃ (x y : V) (w : G.Walk x y),
      IsLongestPath w ∧ ∀ z ∈ r.support, z ∈ w.support → hitsLabel label m z) :
    Nonempty (IntervalChord r label p) := by
  classical
  let I := {m // m ∈ family}
  let sets (m : I) := {z | hitsLabel label m.val z}
  have meets (m : I) : ∃ z ∈ r.support, z ∈ sets m := by
    obtain ⟨x, y, w, hw, hmap⟩ := realize m.val (select _ m.property)
    obtain ⟨z, hz, hzw⟩ := longestPathsMeet conn hr hw
    exact ⟨z, hz, hmap z hz hzw⟩
  have no_common : ¬∃ z ∈ r.support, ∀ i, z ∈ sets i := by
    rintro ⟨z,hz,all⟩
    obtain ⟨m,hm,l,hl,disjoint⟩ := apart
    obtain ⟨e,he,h₁⟩ := all ⟨m,hm⟩
    obtain ⟨k,hk,h₂⟩ := all ⟨l,hl⟩
    obtain rfl : e = k := Option.some.inj (he.symm.trans hk)
    have clear := congrArg (fun x : ℕ => x.testBit e) disjoint
    simp [h₁,h₂] at clear
  obtain ⟨u,v,w,sub,hw,hn,hits,⟨A,hA⟩,⟨B,hB⟩⟩ := shortestMeetingSubwalk sets r hr.1 meets no_common
  obtain ⟨a,ha,ba⟩ := (hA u w.start_mem_support).mpr rfl
  obtain ⟨b,hb,bb⟩ := (hB v w.end_mem_support).mpr rfl
  have ne : a ≠ b := by rintro rfl; exact hn ((hB u w.start_mem_support).mp ⟨a,ha,bb⟩)
  have mk {x y : V} (z : G.Walk x y) (simple : z.IsPath) (sub : z.support ⊆ r.support) (hne : x ≠ y)
      {l h : ℕ} (ord : l < h) (lx : label x = some l) (ly : label y = some h)
      (hits : ∀ i, ∃ x ∈ z.support, x ∈ sets i) (M N : I)
      (left : ∀ k ∈ z.support, k ∈ sets M ↔ k = x) (right : ∀ k ∈ z.support, k ∈ sets N ↔ k = y) :
      Nonempty (IntervalChord r label p) := by
    have hbnd := bound y (sub z.end_mem_support) h ly
    have pair : (l,h) ∈ pairs (List.range (tracks p).length) := by
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨l, by omega, h, ⟨hbnd, ord⟩, rfl⟩
    have checked := List.all_eq_true.mp cases_ok _ pair
    have pack := intervalBridgeCertificate p (l,h) family checked {k | k ∈ z.support}
      x y z.start_mem_support z.end_mem_support hne label lx ly (fun m h => hits ⟨m,h⟩)
      M.property N.property left right
    exact ⟨⟨x,y,z,simple,sub,hne,l,h,ord,hbnd,lx,ly,M,N,select _ M.property,select _ N.property,left,right,pack⟩⟩
  rcases Nat.lt_or_gt_of_ne ne with hab | hba
  · exact mk w hw sub.support_subset hn hab ha hb hits A B hA hB
  · exact mk w.reverse hw.reverse (by simpa using sub.support_subset) hn.symm hba hb ha
      (by simpa using hits) B A (by simpa using hB) (by simpa using hA)

private theorem impossibleSelectedInterval {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b c d e f : V}
    {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}
    (conn : G.Connected) (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (avoid : ¬∃ v, v ∈ p.support ∧ v ∈ q.support ∧ v ∈ r.support)
    (family : List ℕ) (select : ∀ m ∈ family, m ∈ longRoutes (intersectionOrder p.support q.support))
    (apart : ∃ x ∈ family, ∃ y ∈ family, x &&& y = 0)
    (checked : (pairs (List.range (tracks (intersectionOrder p.support q.support)).length)).all
      (criticalInterval (intersectionOrder p.support q.support) family)) : False := by
  obtain ⟨I⟩ := hasSelectedIntervalChord r conn hr (interiorLabel (trackParts p.support q.support)) _ family select apart checked
    (fun _ _ _ hl => interiorLabel_bound hp.1.support_nodup hq.1.support_nodup p.isChain_adj_support q.isChain_adj_support hl)
    (fun _ hm => long_mask_realized hp hq r.support avoid hm)
  exact impossibleIntervalChord hp hq avoid I

/-- The search supplies witnesses. The kernel checks the edges and vertex visits in each witness. -/
abbrev RoutePlan := Nat × List (Nat × Nat)

def routePlan (es : Layout) (V m : Nat) : RoutePlan :=
  let adj := (List.range V).map (neighbors es)
  let rec extend (s : Nat) : Nat → Nat → Nat → Nat → Option (List (Nat × Nat))
    | 0, _, _, _ => none
    | d+1, v, vis, used =>
      if s < v && used == m then some [] else
      (adj[v]?.getD []).findSome? fun (w,e) =>
        if vis.testBit w || used.testBit e || !(m.testBit e) then none else
        (extend s d w (vis ||| (1 <<< w)) (used ||| (1 <<< e))).map ((w,e) :: ·)
  ((List.range V).findSome? fun s => (extend s V s (1 <<< s) 0).map (s,·)).getD (0,[])

def verifyPlanAux (adj : Nat → List (Nat × Nat)) (s m : Nat) :
    Nat → Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _, _, _ => false
  | _+1, v, _, used, [] => s < v && used == m
  | d+1, v, vis, used, (w,e)::more =>
    (adj v).contains (w,e) && !(vis.testBit w || used.testBit e) &&
    verifyPlanAux adj s m d w (vis ||| (1 <<< w)) (used ||| (1 <<< e)) more

def verifyPlan (V : Nat) (es : Layout) (m : Nat) (plan : RoutePlan) :=
  let adj := (List.range V).map (neighbors es)
  plan.1 < V && verifyPlanAux (fun v => adj[v]?.getD []) plan.1 m V plan.1 (1 <<< plan.1) 0 plan.2

private theorem verifyPlanAux_mem {adj : Nat → List (Nat × Nat)} {s m d v vis used : Nat}
    {steps : List (Nat × Nat)} (h : verifyPlanAux adj s m d v vis used steps = true) :
    m ∈ routeSearch adj s d v vis used := by
  induction d generalizing v vis used steps with
  | zero => simp [verifyPlanAux] at h
  | succ d ih =>
    rw [routeSearch, List.mem_append]
    cases steps with
    | nil =>
      simp only [verifyPlanAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact Or.inl (by simp [h.1, h.2])
    | cons we rest =>
      obtain ⟨w,e⟩ := we
      simp only [verifyPlanAux, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at h
      right
      exact List.mem_flatMap.mpr ⟨(w,e), h.1.1, by simpa [h.1.2] using ih h.2⟩

private theorem verifyPlan_mem {V : Nat} {es : Layout} {m : Nat} {plan : RoutePlan}
    (h : verifyPlan V es m plan = true) : m ∈ routes V es := by
  have ⟨hs, hw⟩ := Bool.and_eq_true_iff.mp h
  exact List.mem_flatMap.mpr ⟨plan.1, List.mem_range.mpr (of_decide_eq_true hs), verifyPlanAux_mem hw⟩

abbrev BridgeWitness := Nat × Nat × RoutePlan × RoutePlan

def bridgeWitness (p : List Nat) (cs : Layout) (o : Nat) : BridgeWitness :=
  let base := (tracks p).length+2*cs.length
  let V := p.length+4+2*cs.length
  let es := withBridges p cs o
  let ps := routes V es
  let M := fullMask base
  ((ps.findSome? fun x =>
    if x < 1 <<< base then none else
    ((List.range (1 <<< cs.length)).find? fun t => ps.contains ((M ^^^ (x &&& M)) ||| (t <<< base))).map
      (fun t => (x,t,routePlan es V x, routePlan es V ((M ^^^ (x &&& M)) ||| (t <<< base))))).getD
      (0, 0, (0,[]), (0,[])))

def verifyBridge (p : List Nat) (cs : Layout) (o : Nat) (w : BridgeWitness) : Bool :=
  let base := (tracks p).length + 2*cs.length
  let M := fullMask base
  let V := p.length+4+2*cs.length
  let es := withBridges p cs o
  let (x,t,a,b) := w
  (t < 1 <<< cs.length) && (1 <<< base ≤ x) &&
    verifyPlan V es x a && verifyPlan V es ((M ^^^ (x &&& M)) ||| (t <<< base)) b

theorem verifyBridge_sound {p : List Nat} {cs : Layout} {o : Nat} {w : BridgeWitness}
    (h : verifyBridge p cs o w = true) : bridgesContradict p cs o = true := by
  obtain ⟨x,t,a,b⟩ := w
  simp only [verifyBridge, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ht,hpos⟩,ha⟩,hb⟩
  apply List.any_eq_true.mpr
  refine ⟨x,List.mem_filter.mpr ⟨verifyPlan_mem ha, decide_eq_true hpos⟩,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by simp,List.any_eq_true.mpr ⟨t,List.mem_range.mpr ht,?_⟩⟩
  simpa using verifyPlan_mem hb

def opposite (p : List Nat) : Layout :=
  let n := p.length+1
  (List.range n).flatMap fun a => (List.range n).map fun b => (a,b+n)

def hardChords (p : List Nat) := (opposite p).filter fun a => !(bridgesContradict p [a] 0)

def secondCases (cs : Layout) : List ((Nat × Nat) × (Nat × Nat) × Nat) :=
  cs.flatMap fun a => cs.flatMap fun b => (chordOrderMasks a b).map (a,b,·)

def pairedChecks {α β} (check : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => check a b && pairedChecks check as bs

private theorem pairedChecks_sound {α β : Type*} {check : α → β → Bool} {as : List α}
    {bs : List β} (h : pairedChecks check as bs = true) {a} (ha : a ∈ as) :
    ∃ b, check a b = true := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons c cs ih =>
    cases bs with
    | nil => simp [pairedChecks] at h
    | cons b bs =>
      have ⟨here,rest⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp ha with rfl | hcs
      · exact ⟨b,here⟩
      · exact ih rest hcs

theorem two_of_checks {p : List Nat} {hard : Layout} {single double : List BridgeWitness}
    (h1 : pairedChecks (fun a w => hard.contains a || verifyBridge p [a] 0 w) (opposite p) single)
    (h2 : pairedChecks (fun (a,b,o) w => verifyBridge p [a,b] o w) (secondCases hard) double) :
    twoBridges p = true := by
  have sub : ∀ a ∈ hardChords p, a ∈ hard := by
    intro a ha
    obtain ⟨hmem,hn⟩ := List.mem_filter.mp ha
    obtain ⟨w, hw⟩ := pairedChecks_sound h1 hmem
    rcases Bool.or_eq_true_iff.mp hw with hh | hb
    · exact List.contains_iff_mem.mp hh
    · simp [verifyBridge_sound hb] at hn
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  apply List.all_eq_true.mpr
  intro o ho
  have hcase : (a,b,o) ∈ secondCases hard :=
    List.mem_flatMap.mpr ⟨a,sub _ ha,List.mem_flatMap.mpr ⟨b,sub _ hb,List.mem_map.mpr ⟨o,ho,rfl⟩⟩⟩
  obtain ⟨w,hw⟩ := pairedChecks_sound h2 hcase
  exact verifyBridge_sound hw

abbrev TwoCertificates (_p : List Nat) := Layout × List BridgeWitness × List BridgeWitness

private def twoCertificates (p : List Nat) : TwoCertificates p :=
  let hard := hardChords p
  (hard, (opposite p).map (fun a => bridgeWitness p [a] 0),
    (secondCases hard).map fun (a,b,o) => bridgeWitness p [a,b] o)

private def checkTwoCertificates (p : List Nat) (w : TwoCertificates p) : Bool :=
  pairedChecks (fun a b => w.1.contains a || verifyBridge p [a] 0 b) (opposite p) w.2.1 &&
    pairedChecks (fun (a,b,o) c => verifyBridge p [a,b] o c) (secondCases w.1) w.2.2

private theorem two_certificate_sound {p : List Nat} (w : TwoCertificates p) (hw : checkTwoCertificates p w) : twoBridges p := by
  obtain ⟨hard,single,double⟩ := w
  exact two_of_checks (Bool.and_eq_true_iff.mp hw).1 (Bool.and_eq_true_iff.mp hw).2

def canonicalTwoLists : List (List Nat) := [
  [0,1],
  [0,1,2],
  [0,2,1],
  [0,1,3,2],
  [0,2,1,3],
  [0,2,3,1],
  [0,3,2,1],
  [1,0,3,2],
  [1,3,0,2],
  [0,1,3,4,2],
  [0,2,1,4,3],
  [0,2,3,1,4],
  [0,2,3,4,1],
  [0,2,4,1,3],
  [0,2,4,3,1],
  [0,3,2,4,1],
  [0,3,4,1,2],
  [0,3,4,2,1],
  [0,4,2,3,1],
  [1,0,2,4,3],
  [1,0,3,4,2],
  [1,0,4,3,2],
  [1,2,4,0,3],
  [1,3,0,4,2],
  [1,3,4,0,2],
  [1,4,2,0,3]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem classifyTwoList (p : List Nat) (h : p ∈ canonicalTwoLists) : twoBridges p = true := by
  simp only [canonicalTwoLists, List.mem_cons, List.not_mem_nil, or_false] at h
  repeat' first | subst p | rcases h with rfl | h
  all_goals exact two_certificate_sound (eval% twoCertificates _) (by decide +kernel)

-- Each pair of endpoint masks is certified by a missed route or by two replacement paths.
private def intervalPairs (family : List Nat) (ab : Nat × Nat) : List (Nat × Nat) :=
  let ca := 1 <<< ab.1
  let cb := 1 <<< ab.2
  (family.filter (fun m => m &&& (ca ||| cb) == ca)).product
    (family.filter (fun m => m &&& (ca ||| cb) == cb))

private def intervalPlans (p family : List Nat) (ab : Nat × Nat) : List BridgeWitness :=
  let s := (tracks p).length
  let base := s+2
  let V := p.length+6
  let es := withBridges p [ab] 0
  let ps := routes V es
  let ends := (1 <<< ab.1) ||| (1 <<< ab.2)
  (intervalPairs family ab).map fun (a,b) =>
    match family.find? (fun m => within m (a ||| b) && m &&& ends == 0) with
    | some m => (m,2,(0,[]),(0,[]))
    | none =>
      let u := liftMask s [ab] (a ||| b)
      let d := liftMask s [ab] (a &&& b)
      (ps.findSome? fun m => Id.run do
        if m < 1 <<< base then return none
        let x := m &&& fullMask base
        if x &&& u != x || x &&& d != d then return none
        let y := (u ^^^ x) ||| d
        return ([0,1].find? fun t => ps.contains (y ||| (t <<< base))).map
          (fun t => (m,t,routePlan es V m,routePlan es V (y ||| (t <<< base))))).getD
          (0,0,(0,[]),(0,[]))

private def checkIntervalPair (p family : List Nat) (ab : Nat × Nat) (ref : Nat × Nat)
    (w : BridgeWitness) : Bool :=
  let (m,t,first,second) := w
  if t == 2 then
    family.contains m && within m (ref.1 ||| ref.2) && (m &&& ((1 <<< ab.1) ||| (1 <<< ab.2)) == 0)
  else
    let s := (tracks p).length
    let base := s+2
    let x := m &&& fullMask base
    let u := liftMask s [ab] (ref.1 ||| ref.2)
    let d := liftMask s [ab] (ref.1 &&& ref.2)
    let es := withBridges p [ab] 0
    (t < 2) && (1 <<< base ≤ m) && (x &&& u == x) && (x &&& d == d) &&
      verifyPlan (p.length+6) es m first && verifyPlan (p.length+6) es ((u ^^^ x) ||| d ||| (t <<< base)) second

private theorem checkInterval_sound {p family : List Nat} {ab : Nat × Nat} {ws : List BridgeWitness}
    (h : pairedChecks (checkIntervalPair p family ab) (intervalPairs family ab) ws) :
    criticalInterval p family ab := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨⟨m,t,pl,ql⟩, hw⟩ := pairedChecks_sound h (List.mem_product.mpr ⟨ha,hb⟩)
  dsimp only [checkIntervalPair] at hw
  split at hw
  · simp only [Bool.and_eq_true, List.contains_iff_mem] at hw
    exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨m,hw.1.1,Bool.and_eq_true_iff.mpr ⟨hw.1.2,hw.2⟩⟩))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨⟨ht,hpos⟩,hu⟩,hd⟩,prog⟩,other⟩ := hw
    apply Bool.or_eq_true_iff.mpr
    right
    apply List.any_eq_true.mpr
    refine ⟨m,List.mem_filter.mpr ⟨verifyPlan_mem prog, decide_eq_true hpos⟩,?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hu,hd⟩,
      List.any_eq_true.mpr ⟨t,List.mem_range.mpr ht, List.contains_iff_mem.mpr (verifyPlan_mem other)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem intervalFamily_of_tables (p family : List Nat) (tables : List (List BridgeWitness))
    (h : pairedChecks (fun ab => pairedChecks (checkIntervalPair p family ab) (intervalPairs family ab))
      (pairs (List.range (tracks p).length)) tables) :
    (pairs (List.range (tracks p).length)).all (criticalInterval p family) := by
  apply List.all_eq_true.mpr
  intro ab hab
  obtain ⟨_,hcert⟩ := pairedChecks_sound h hab
  exact checkInterval_sound hcert

private def intervalFamilies : List (List Nat × List Nat) :=
  [([0,1,2,3], [31,217,279,465,558,744,806,992]),
   ([0,1,2,3,4], [63,441,1575,1953,2142,2520,3654,4032]),
   ([0,1,2,4,3], [63,252,315,504,3591,3780,3843,4032]),
   ([0,1,3,2,4], [63,252,1827,2016,2079,2268,3843,4032]),
   ([0,1,4,3,2], [63,252,1575,1764,2331,2520,3843,4032]),
   ([0,3,2,1,4], [63,819,1197,1953,2142,2898,3276,4032]),
   ([0,4,3,2,1], [63,807,1083,1827,2268,3012,3288,4032])]

private def canonicalIntervalLists := intervalFamilies.map Prod.fst

private def HasIntervalFamily (p : List Nat) : Prop :=
  ∃ family : List Nat, (∀ m ∈ family, m ∈ longRoutes p) ∧
    (∃ x ∈ family, ∃ y ∈ family, x &&& y = 0) ∧
    (pairs (List.range (tracks p).length)).all (criticalInterval p family)

private def intervalPlansFor (p family : List Nat) :=
  (pairs (List.range (tracks p).length)).map (intervalPlans p family)

private def basePlans (p family : List Nat) : List (RoutePlan × RoutePlan) :=
  let es := tracks p
  let V := p.length+4
  family.map fun m => (routePlan es V m, routePlan es V (m ^^^ fullMask es.length))

private def checkBasePair (p : List Nat) (m : Nat) (plans : RoutePlan × RoutePlan) : Bool :=
  let es := tracks p
  let V := p.length+4
  verifyPlan V es m plans.1 && verifyPlan V es (m ^^^ fullMask es.length) plans.2

private theorem hasIntervalFamily_of_checks (p family : List Nat) (base : List (RoutePlan × RoutePlan))
    (tables : List (List BridgeWitness))
    (valid : pairedChecks (checkBasePair p) family base)
    (opposite : family.any (fun x => family.any (fun y => x &&& y == 0)))
    (checked : pairedChecks (fun ab => pairedChecks (checkIntervalPair p family ab) (intervalPairs family ab))
      (pairs (List.range (tracks p).length)) tables) : HasIntervalFamily p := by
  obtain ⟨x,hx,hy⟩ := List.any_eq_true.mp opposite
  obtain ⟨y,hy,hxy⟩ := List.any_eq_true.mp hy
  refine ⟨family, ?_, ⟨x,hx,y,hy,beq_iff_eq.mp hxy⟩, intervalFamily_of_tables p family tables checked⟩
  intro m hm
  obtain ⟨plan,hp⟩ := pairedChecks_sound valid hm
  have ⟨hd,hc⟩ := Bool.and_eq_true_iff.mp hp
  exact List.mem_filter.mpr ⟨verifyPlan_mem hd, List.contains_iff_mem.mpr (verifyPlan_mem hc)⟩

private abbrev FamilyEvidence := List (RoutePlan × RoutePlan) × List (List BridgeWitness)

private def familyEvidence (entry : List Nat × List Nat) : FamilyEvidence :=
  (basePlans entry.1 entry.2, intervalPlansFor entry.1 entry.2)

private def validFamilyEvidence (entry : List Nat × List Nat) (data : FamilyEvidence) : Bool :=
  let (p, family) := entry
  pairedChecks (checkBasePair p) family data.1 &&
    family.any (fun x => family.any (fun y => x &&& y == 0)) &&
    pairedChecks (fun ab => pairedChecks (checkIntervalPair p family ab) (intervalPairs family ab))
      (pairs (List.range (tracks p).length)) data.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem canonicalIntervalFamilies {p : List Nat} (h : p ∈ canonicalIntervalLists) : HasIntervalFamily p := by
  let data := eval% intervalFamilies.map familyEvidence
  have ok : pairedChecks validFamilyEvidence intervalFamilies data := by
    iterate 7
      apply Bool.and_eq_true_iff.mpr
      constructor
      · decide +kernel
    rfl
  obtain ⟨⟨q,family⟩, hq, rfl⟩ := List.mem_map.mp h
  obtain ⟨cert,hcert⟩ := pairedChecks_sound ok hq
  have ⟨both,checked⟩ := Bool.and_eq_true_iff.mp hcert
  have ⟨valid,opposite⟩ := Bool.and_eq_true_iff.mp both
  exact hasIntervalFamily_of_checks q family cert.1 cert.2 valid opposite checked

/-- The order on the second path can be read in either direction. Reversing the
first path reverses the numbering, and exchanging paths inverts the permutation. -/
private def relabel (l : List Nat) := l.map (fun i => l.length-1-i)
private def transposeOrder (l : List Nat) := (List.range l.length).map l.idxOf
private def orientations (l : List Nat) : List (List Nat) :=
  [l, transposeOrder l].flatMap fun t =>
    [t,t.reverse].flatMap fun s => [s,relabel s]

private def realizedOrder {V : Type} [DecidableEq V] (G : SimpleGraph V) (l : List Nat) : Prop :=
  ∃ (a b c d e f : V) (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f),
    IsLongestPath p ∧ IsLongestPath q ∧ IsLongestPath r ∧
    (¬∃ x, x ∈ p.support ∧ x ∈ q.support ∧ x ∈ r.support) ∧
    intersectionOrder p.support q.support = l

private theorem longest_reverse {V : Type} {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : IsLongestPath p) : IsLongestPath p.reverse :=
  ⟨hp.1.reverse, fun s t w hw => (length_reverse p).symm ▸ hp.2 s t w hw⟩

private theorem orientations_realized {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {l s : List Nat} (real : realizedOrder G l) (mem : s ∈ orientations l) : realizedOrder G s := by
  have inv {t} (h : realizedOrder G t) : realizedOrder G (transposeOrder t) := by
    obtain ⟨_,_,_,_,_,_,p,q,r,hp,hq,hr,no,rfl⟩ := h
    exact ⟨_,_,_,_,_,_,q,p,r,hq,hp,hr,fun ⟨x,hq,hp,hr⟩ => no ⟨x,hp,hq,hr⟩,
      order_transpose hp.1.support_nodup hq.1.support_nodup⟩
  have rev {t} (h : realizedOrder G t) : realizedOrder G t.reverse := by
    obtain ⟨_,_,_,_,_,_,p,q,r,hp,hq,hr,no,rfl⟩ := h
    exact ⟨_,_,_,_,_,_,p,q.reverse,r,hp,longest_reverse hq,hr,by simpa using no,
      by rw [support_reverse,order_reverse_second]⟩
  have flip {t} (h : realizedOrder G t) : realizedOrder G (relabel t) := by
    obtain ⟨_,_,_,_,_,_,p,q,r,hp,hq,hr,no,rfl⟩ := h
    exact ⟨_,_,_,_,_,_,p.reverse,q,r,longest_reverse hp,hq,hr,by simpa using no,
      by rw [support_reverse]; exact order_reverse_first hp.1.support_nodup hq.1.support_nodup⟩
  obtain ⟨t,ht,hts⟩ := List.mem_flatMap.mp mem
  obtain ⟨u,hu,hs⟩ := List.mem_flatMap.mp hts
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht hu hs
  have hT : realizedOrder G t := ht.elim (fun h => h ▸ real) (fun h => h ▸ inv real)
  have hU : realizedOrder G u := hu.elim (fun h => h ▸ hT) (fun h => h ▸ rev hT)
  exact hs.elim (fun h => h ▸ hU) (fun h => h ▸ flip hU)

private def classified (l : List Nat) : Prop :=
  HasIntervalFamily l ∨ twoBridges l

private theorem classified_impossible {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (conn : G.Connected) {l : List Nat} (ok : classified l) : ¬ realizedOrder G l := by
  rintro ⟨a,b,c,d,e,f,p,q,r,hp,hq,hr,no,rfl⟩
  rcases ok with ⟨family, inside, apart, checked⟩ | two
  · exact impossibleSelectedInterval conn hp hq hr no family inside apart checked
  · apply twoBridgeCase conn hp hq hr (fun ⟨x,hr,hp,hq⟩ => no ⟨x,hp,hq,hr⟩) _ _ two
    · by_contra! h
      obtain ⟨x,hr,hp,hq⟩ := common_of_overlap_le_one conn hr hp hq (by omega)
      exact no ⟨x,hp,hq,hr⟩
    · by_contra! h
      obtain ⟨x,hr,hq,hp⟩ := common_of_overlap_le_one conn hr hq hp (by omega)
      exact no ⟨x,hp,hq,hr⟩

private theorem large_pair_of_classification
    (covers : ∀ l : List Nat, l.Perm (List.range l.length) → 2 ≤ l.length → l.length ≤ 5 →
      ∃ s ∈ orientations l, classified s)
    {V : Type} [DecidableEq V] {G : SimpleGraph V} (conn : G.Connected)
    {a b c d e f : V} {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (no : ¬∃ x, x ∈ p.support ∧ x ∈ q.support ∧ x ∈ r.support) :
    6 ≤ (p.support.toFinset ∩ q.support.toFinset).card := by
  by_contra! small
  have hperm := intersectionOrder_perm hp.1.support_nodup hq.1.support_nodup
  have hl := hperm.length_eq.trans List.length_range
  have count := intersection_order_length (ys := q.support) hp.1.support_nodup
  have htwo : 2 ≤ (p.support.toFinset ∩ q.support.toFinset).card := by
    by_contra! h
    exact no (common_of_overlap_le_one conn hp hq hr (by omega))
  obtain ⟨s,hs,ok⟩ := covers (intersectionOrder p.support q.support) (by simpa only [hl] using hperm) (by omega) (by omega)
  exact classified_impossible conn ok (orientations_realized ⟨_,_,_,_,_,_,p,q,r,hp,hq,hr,no,rfl⟩ hs)

private theorem small_overlap_of_classification
    (covers : ∀ l : List Nat, l.Perm (List.range l.length) → 2 ≤ l.length → l.length ≤ 5 →
      ∃ s ∈ orientations l, classified s) :
    OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2.H1 := by
  classical
  intro V _ G conn a b c d e f p q r hp hq hr small
  by_contra no
  apply small
  exact ⟨large_pair_of_classification covers conn hp hq hr no,
    large_pair_of_classification covers conn hq hr hp (fun ⟨x,hq,hr,hp⟩ => no ⟨x,hp,hq,hr⟩),
    large_pair_of_classification covers conn hr hp hq (fun ⟨x,hr,hp,hq⟩ => no ⟨x,hp,hq,hr⟩)⟩

private def representatives := canonicalTwoLists ++ canonicalIntervalLists

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem hasRepresentative (l : List Nat) (perm : l.Perm (List.range l.length))
    (lo : 2 ≤ l.length) (hi : l.length ≤ 5) : ∃ t ∈ orientations l, t ∈ representatives := by
  have check : [2,3,4,5].all (fun n => (List.range n).permutations'.all
      (fun p => (orientations p).any representatives.contains)) = true := by decide +kernel
  have hlen : l.length ∈ [2,3,4,5] := by simp; omega
  have hmem : l ∈ (List.range l.length).permutations' := List.mem_permutations'.mpr perm
  obtain ⟨s,hs,hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check _ hlen) _ hmem)
  exact ⟨s, hs, List.contains_iff_mem.mp hm⟩

end OMA.SmallOverlap

theorem OMA.solution : OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2.H1 := by
  apply OMA.SmallOverlap.small_overlap_of_classification
  intro l perm lo hi
  obtain ⟨s,hs,covered⟩ := OMA.SmallOverlap.hasRepresentative l perm lo hi
  refine ⟨s, hs, ?_⟩
  rcases List.mem_append.mp covered with two | single
  · exact Or.inr (OMA.SmallOverlap.classifyTwoList s two)
  · exact Or.inl (OMA.SmallOverlap.canonicalIntervalFamilies single)
