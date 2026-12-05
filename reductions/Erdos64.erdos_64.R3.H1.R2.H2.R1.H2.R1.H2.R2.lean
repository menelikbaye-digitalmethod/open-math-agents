import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1

/-!
# The radius-three neighborhood of a hexagon in a graph without squares or octagons

In any bipartite graph avoiding cycles of length four and eight, every vertex
at distance at most three from an embedded hexagon has a unique nearest hexagon
vertex. The induced radius-three neighborhood retracts onto that same hexagon.
The map is specified by the nearest vertex and the parity of the distance.
These results have no finiteness, degree or connectivity hypothesis.

Godsil and Royle, Algebraic Graph Theory, chapter 6, record the retraction
onto a shortest cycle in a bipartite graph. For the global hexagon map below,
the absence of squares through a single edge is equivalent to the existence
of a homomorphism in which its ends are prescribed adjacent singleton fibers.
Every such map fixes every labeled six-cycle through that oriented edge.
This global map and the specified neighborhood map may differ.

An exterior walk of even length at most six cannot connect distinct terminals
of a hexagon. Erasing loops preserves parity. A remaining simple path between
same-color terminals uses one of the two hexagon arcs to create a four- or
eight-cycle. For the retraction, shortest spokes to different anchors are
disjoint. A horizontal edge in layer d then gives an exterior path of length
2d+1. For even d its anchors are neighbors. For odd d they are opposite.
Send even layers to their anchor and odd layers to its mate in a fixed
perfect matching. The edge images are edges and the hexagon is fixed.

Radius three is sharp for the uniqueness conclusion. Take three internally
disjoint paths of lengths two, four and eight between the same two vertices.
The simple cycles have lengths six, ten and twelve. The midpoint of the
eight-edge path has two nearest vertices of the original hexagon at distance four.

For the Erdős–Gyárfás reduction the rooted hexagon has six original degrees
at least three. A short color class forces the remaining target to be 32.
Only the balanced 32 by 32 case admits a Hamiltonian alternative. In that
case the color class containing the degree-two vertex has a compensating
degree of at least four. Deleting the degree-two vertex turns the spanning
alternative into a 62-edge simple path between its two neighbors. The
deletion equivalence holds at arbitrary cycle length. Both long-cycle
existence questions remain open.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2

namespace HexagonNeighborhood
open SimpleGraph
open OMA.R_Erdos64_erdos_64_R3_H1_R2 (joinTerminalPaths)

/-- A list certificate for a simple path, with its two endpoints specified separately. -/
private theorem pathFromList {V : Type*} {G : SimpleGraph V} {i j : V} {n : ℕ}
    (l : List V) (first : l.head? = some i) (last : l.getLast? = some j)
    (chain : l.IsChain G.Adj) (distinct : l.Nodup) (size : l.length = n + 1) :
    ∃ p : G.Walk i j, p.IsPath ∧ p.length = n := by
  have live : l ≠ [] := by rintro rfl; simp at first
  rw [List.head?_eq_some_head live] at first
  rw [List.getLast?_eq_some_getLast live] at last
  obtain rfl := Option.some.inj first
  obtain rfl := Option.some.inj last
  refine ⟨Walk.ofSupport l live chain, ?_, ?_⟩
  · simpa [Walk.isPath_def] using distinct
  · simp [size]

/-- The forward arc from one labeled vertex of a hexagon to another. -/
theorem forwardArc (i j : Fin 6) :
    ∃ q : (cycleGraph 6).Walk i j, q.IsPath ∧ q.length = (j-i).val := by
  let L := fun a b : Fin 6 => (List.range ((b-a).val+1)).map (fun k : ℕ => a + Fin.ofNat 6 k)
  have cert : ∀ a b : Fin 6, (L a b).head? = some a ∧ (L a b).getLast? = some b ∧
      (L a b).IsChain (cycleGraph 6).Adj ∧ (L a b).Nodup ∧ (L a b).length = (b-a).val+1 := by
    dsimp only [L]
    decide
  obtain ⟨first, last, chain, distinct, size⟩ := cert i j
  exact pathFromList (L i j) first last chain distinct size

/-- Any simple exterior path can be joined to either of the two arcs of the
same hexagon, with exactly the prescribed length and no repeated vertex. -/
theorem cycleFromEar {V : Type*} {G : SimpleGraph V} (f : cycleGraph 6 ↪g G)
    {i j : Fin 6} (p : G.Walk (f i) (f j)) (hp : p.IsPath)
    (exterior : ∀ z ∈ p.support, z ∈ Set.range f → z = f i ∨ z = f j)
    {t : ℕ} (arc : t = (j-i).val ∨ t = (i-j).val) (size : 3 ≤ p.length + t) :
    ∃ q : G.Walk (f i) (f i), q.IsCycle ∧ q.length = p.length + t := by
  have inside : ∃ q : (cycleGraph 6).Walk i j, q.IsPath ∧ q.length = t := by
    rcases arc with eq | eq
    · simpa only [eq] using forwardArc i j
    · obtain ⟨q, hq, len⟩ := forwardArc j i
      exact ⟨q.reverse, hq.reverse, q.length_reverse.trans (len.trans eq.symm)⟩
  obtain ⟨q, hq, qt⟩ := inside
  let r := q.map f.toHom
  have hr : r.IsPath := (Walk.isPath_map_iff_of_injective f.injective).mpr hq
  have len : r.length = t := (q.length_map _).trans qt
  obtain ⟨s, hs, eq⟩ := joinTerminalPaths p r hp hr (by
    intro z zp zr
    apply exterior z zp
    rw [show r.support = q.support.map f from q.support_map f.toHom] at zr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp zr
    exact ⟨x,rfl⟩) (by omega)
  exact ⟨s, hs, by omega⟩

/-- A forbidden cycle length forbids both corresponding exterior-ear lengths. -/
theorem forbidEar {V : Type*} {G : SimpleGraph V} (f : cycleGraph 6 ↪g G)
    {i j : Fin 6} (p : G.Walk (f i) (f j)) (hp : p.IsPath)
    (exterior : ∀ z ∈ p.support, z ∈ Set.range f → z = f i ∨ z = f j)
    {t n : ℕ} (arc : t = (j-i).val ∨ t = (i-j).val) (big : 2 < n)
    (absent : ¬ cycleGraph n ⊑ G) : p.length + t ≠ n := by
  intro eq
  obtain ⟨q,hq,len⟩ := cycleFromEar f p hp exterior arc (by omega)
  exact absent ((cycleGraph_isContained_iff big).mpr ⟨_,q,hq,len.trans eq⟩)

end HexagonNeighborhood

namespace HexagonNeighborhood
open SimpleGraph

/-- An exterior walk of even length at most six returns to the same terminal
of a hexagon. Loop erasure preserves the parity and can only shorten it. -/
theorem evenAccessWalk {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (f : cycleGraph 6 ↪g G) (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    {i j : Fin 6} (w : G.Walk (f i) (f j)) (even : Even w.length) (cap : w.length ≤ 6)
    (out : ∀ z ∈ w.support, z ∈ Set.range f → z = f i ∨ z = f j) : i = j := by
  classical
  by_contra ij
  let p := w.bypass
  have len : p.length < 7 := by have := w.length_bypass_le_length; dsimp [p]; omega
  have ep := (c.even_length_iff_congr p).mpr ((c.even_length_iff_congr w).mp even)
  obtain ⟨q, _, lq⟩ := forwardArc i j
  have ea := (c.even_length_iff_congr (q.map f.toHom)).mpr ((c.even_length_iff_congr w).mp even)
  rw [Walk.length_map, lq] at ea
  have table : ∀ a b : Fin 6, ∀ n : Fin 7, a ≠ b → Even n.val → Even (b-a).val →
      ∃ t : Fin 6, (t.val = (b-a).val ∨ t.val = (a-b).val) ∧
        (n.val+t.val = 4 ∨ n.val+t.val = 8) := by decide
  obtain ⟨t, arc, four | eight⟩ := table i j ⟨p.length,len⟩ ij ep ea
  · exact forbidEar f p w.bypass_isPath (fun z h => out z (w.support_bypass_subset_support h))
      arc (by decide : 2 < 4) no4 four
  · exact forbidEar f p w.bypass_isPath (fun z h => out z (w.support_bypass_subset_support h))
      arc (by decide : 2 < 8) no8 eight

/-- Two paths to first contact with a hexagon have the same anchor when their
combined length is even and at most six. They need not be disjoint. -/
theorem sameShortAnchor {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (f : cycleGraph 6 ↪g G) (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    {x : V} {i j : Fin 6} (p : G.Walk x (f i)) (q : G.Walk x (f j))
    (left : ∀ z ∈ p.support, z ∈ Set.range f → z = f i)
    (right : ∀ z ∈ q.support, z ∈ Set.range f → z = f j)
    (even : Even (p.length + q.length)) (cap : p.length + q.length ≤ 6) : i = j := by
  apply evenAccessWalk c f no4 no8 (p.reverse.append q) (by simpa using even) (by simpa using cap)
  intro z hz inside
  rcases (p.reverse.mem_support_append_iff q).mp hz with l | r
  · exact Or.inl (left z (by simpa [Walk.support_reverse] using l) inside)
  · exact Or.inr (right z r inside)

/-- Every vertex at distance at most three from the hexagon has a unique
nearest hexagon vertex, including when the ambient graph is disconnected. -/
theorem uniqueNearestThroughThree {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (f : cycleGraph 6 ↪g G) (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    {x : V} {d : ℕ} (cap : d ≤ 3) (minimal : ∀ k (r : G.Walk x (f k)), d ≤ r.length)
    {i j : Fin 6} (p : G.Walk x (f i)) (q : G.Walk x (f j))
    (lp : p.length = d) (lq : q.length = d) : i = j := by
  classical
  have first {k : Fin 6} (r : G.Walk x (f k)) (len : r.length = d) (z : V)
      (hz : z ∈ r.support) (inside : z ∈ Set.range f) : z = f k := by
    obtain ⟨a,rfl⟩ := inside
    by_contra ne
    have shorter := r.length_takeUntil_lt_length hz ne
    have bound := minimal a (r.takeUntil (f a) hz)
    omega
  exact sameShortAnchor c f no4 no8 p q (first p lp) (first q lq)
    ⟨d,by omega⟩ (by omega)

end HexagonNeighborhood

namespace HexagonNeighborhood
open SimpleGraph
open OMA.R_Erdos64_erdos_64_R3_H1_R2 (joinTerminalPaths)

variable {V : Type*} {G : SimpleGraph V}

private theorem arcParity (c : G.Coloring Bool) (f : cycleGraph 6 ↪g G)
    {i j : Fin 6} (p : G.Walk (f i) (f j)) : Even p.length ↔ Even (j-i).val := by
  obtain ⟨q, _, len⟩ := forwardArc i j
  have eq := (c.even_length_iff_congr p).trans (c.even_length_iff_congr (q.map f.toHom)).symm
  simpa only [Walk.length_map, len] using eq

/-- The endpoints of an exterior three-edge path are antipodal. A four-edge
exterior path cannot connect different terminals, and a five-edge one can
only connect adjacent terminals. -/
theorem shortEars (c : G.Coloring Bool) (f : cycleGraph 6 ↪g G)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    {i j : Fin 6} (p : G.Walk (f i) (f j)) (hp : p.IsPath)
    (out : ∀ z ∈ p.support, z ∈ Set.range f → z = f i ∨ z = f j) :
    (p.length = 3 → j = i+3) ∧ (p.length = 4 → i = j) ∧
    (p.length = 5 → (cycleGraph 6).Adj i j) := by
  have parity := arcParity c f p
  refine ⟨fun len => ?_, fun len => ?_, fun len => ?_⟩
  · have odd : ¬ Even (j-i).val := fun he => (by decide : ¬Even 3) (len ▸ parity.mpr he)
    have no : ¬ (1 = (j-i).val ∨ 1 = (i-j).val) := by
      intro arc
      exact forbidEar f p hp out arc (by decide : 2 < 4) no4 (by omega)
    exact (show ∀ a b : Fin 6, ¬Even (b-a).val →
      ¬(1 = (b-a).val ∨ 1 = (a-b).val) → b = a+3 by decide) i j odd no
  · have even := parity.mp (len ▸ (by decide : Even 4))
    have no : ¬ (4 = (j-i).val ∨ 4 = (i-j).val) := by
      intro arc
      exact forbidEar f p hp out arc (by decide : 2 < 8) no8 (by omega)
    exact (show ∀ a b : Fin 6, Even (b-a).val →
      ¬(4 = (b-a).val ∨ 4 = (a-b).val) → a = b by decide) i j even no
  · have odd : ¬ Even (j-i).val := fun he => (by decide : ¬Even 5) (len ▸ parity.mpr he)
    have no : ¬ (3 = (j-i).val ∨ 3 = (i-j).val) := by
      intro arc
      exact forbidEar f p hp out arc (by decide : 2 < 8) no8 (by omega)
    exact (show ∀ a b : Fin 6, ¬Even (b-a).val →
      ¬(3 = (b-a).val ∨ 3 = (a-b).val) → (cycleGraph 6).Adj a b by decide) i j odd no

/-- In a square-free graph two different vertices have at most one common neighbor. -/
theorem commonUnique (no4 : ¬ cycleGraph 4 ⊑ G) {v w a b : V}
    (vw : v ≠ w) (va : G.Adj v a) (wa : G.Adj w a) (vb : G.Adj v b) (wb : G.Adj w b) :
    a = b := by
  by_contra ne
  let p := Walk.cons va wa.symm.toWalk
  let q := Walk.cons vb wb.symm.toWalk
  have hp : p.IsPath := by simp [p, Adj.toWalk, va.ne, vw, wa.ne.symm]
  have hq : q.IsPath := by simp [q, Adj.toWalk, vb.ne, vw, wb.ne.symm]
  obtain ⟨r, hr, len⟩ := joinTerminalPaths p q hp hq (by
    intro z l h
    simp only [p, q, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons] at l h
    grind) (by change 3 ≤ 2 + 2; decide)
  apply no4
  exact (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v, r, hr, len⟩

private theorem outsideNe (f : cycleGraph 6 ↪g G) {x : V} (out : x ∉ Set.range f)
    (i : Fin 6) : x ≠ f i := fun eq => out ⟨i,eq.symm⟩

/-- Edges in the first layer run only between opposite terminals. -/
theorem firstLayerEdge (c : G.Coloring Bool) (f : cycleGraph 6 ↪g G)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    {i j : Fin 6} {x y : V} (xo : x ∉ Set.range f) (yo : y ∉ Set.range f)
    (ix : G.Adj (f i) x) (xy : G.Adj x y) (yj : G.Adj y (f j)) : j = i+3 := by
  let p := Walk.cons ix (Walk.cons xy yj.toWalk)
  have ij : f i ≠ f j := by
    intro eq
    have clash := (c.even_length_iff_congr p).mpr (by rw [eq])
    exact (by decide : ¬ Even 3) clash
  have xi := outsideNe f xo i
  have xj := outsideNe f xo j
  have yi := outsideNe f yo i
  have yj' := outsideNe f yo j
  have hp : p.IsPath := by simp [p, Adj.toWalk, ij, xi.symm, yi.symm, xy.ne, xj, yj']
  apply (shortEars c f no4 no8 p hp ?_).1 rfl
  intro z mem hz
  simp only [p, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact (xo hz).elim
  · exact (yo hz).elim
  · exact Or.inr rfl

/-- Two shortest paths from the second layer into the frame have the same
anchor and the same intermediate vertex. -/
theorem uniqueSecondLayer (c : G.Coloring Bool) (f : cycleGraph 6 ↪g G)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (attached : ∀ y, y ∉ Set.range f → ∀ i j, G.Adj y (f i) → G.Adj y (f j) → i = j)
    {i j : Fin 6} {x y z : V} (xo : x ∉ Set.range f) (yo : y ∉ Set.range f)
    (zo : z ∉ Set.range f) (ix : G.Adj (f i) x) (xz : G.Adj x z)
    (zy : G.Adj z y) (yj : G.Adj y (f j)) : i = j ∧ x = y := by
  by_cases eq : i = j
  · subst j
    exact ⟨rfl, commonUnique no4 (outsideNe f zo i).symm ix xz.symm yj.symm zy⟩
  by_cases eqxy : x = y
  · subst y
    exact (eq (attached x xo i j ix.symm yj)).elim
  have ij := f.injective.ne eq
  have xi := outsideNe f xo i
  have xj := outsideNe f xo j
  have yi := outsideNe f yo i
  have yj' := outsideNe f yo j
  have zi := outsideNe f zo i
  have zj := outsideNe f zo j
  let p := Walk.cons ix (Walk.cons xz (Walk.cons zy yj.toWalk))
  have hp : p.IsPath := by
    simp [p, Adj.toWalk, ij, xi.symm, zi.symm, yi.symm, xz.ne, eqxy, xj, zy.ne, zj, yj']
  have same := (shortEars c f no4 no8 p hp (by
    intro w mem hw
    simp only [p, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (xo hw).elim
    · exact (zo hw).elim
    · exact (yo hw).elim
    · exact Or.inr rfl)).2.1 rfl
  exact (eq same).elim

/-- Horizontal edges at distance two project to edges of the original hexagon. -/
theorem secondLayerEdge (c : G.Coloring Bool) (f : cycleGraph 6 ↪g G)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (attached : ∀ y, y ∉ Set.range f → ∀ i j, G.Adj y (f i) → G.Adj y (f j) → i = j)
    {i j : Fin 6} {a x y b : V} (ao : a ∉ Set.range f) (bo : b ∉ Set.range f)
    (xo : x ∉ Set.range f) (yo : y ∉ Set.range f)
    (xf : ∀ k, ¬ G.Adj x (f k)) (yf : ∀ k, ¬ G.Adj y (f k))
    (ia : G.Adj (f i) a) (ax : G.Adj a x) (xy : G.Adj x y)
    (yb : G.Adj y b) (bj : G.Adj b (f j)) : (cycleGraph 6).Adj i j := by
  let p := Walk.cons ia (Walk.cons ax (Walk.cons xy (Walk.cons yb bj.toWalk)))
  have ij : f i ≠ f j := by
    intro eq
    have even := (c.even_length_iff_congr p).mpr (by rw [eq])
    exact (by decide : ¬Even 5) even
  have ab : a ≠ b := by
    rintro rfl
    exact ij (congrArg f (attached a ao i j ia.symm bj))
  have ay : a ≠ y := by rintro rfl; exact yf i ia.symm
  have xb : x ≠ b := by rintro rfl; exact xf j bj
  have hp : p.IsPath := by
    simp [p, Adj.toWalk, ij, (outsideNe f ao i).symm, (outsideNe f xo i).symm,
      (outsideNe f yo i).symm, (outsideNe f bo i).symm, outsideNe f ao j,
      outsideNe f xo j, outsideNe f yo j, outsideNe f bo j, ax.ne, ay, ab, xy.ne, xb, yb.ne]
  apply (shortEars c f no4 no8 p hp ?_).2.2 rfl
  intro w mem hw
  simp only [p, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact (ao hw).elim
  · exact (xo hw).elim
  · exact (yo hw).elim
  · exact (bo hw).elim
  · exact Or.inr rfl

end HexagonNeighborhood

namespace HexagonNeighborhood
open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

private theorem suffixMinimum (f : cycleGraph 6 ↪g G) {x z} {i : Fin 6}
    (p : G.Walk x (f i)) (hz : z ∈ p.support)
    (minp : ∀ k (r : G.Walk x (f k)), p.length ≤ r.length) :
    ∀ k (r : G.Walk z (f k)), (p.dropUntil z hz).length ≤ r.length := by
  classical
  intro k r
  have split := congrArg Walk.length (p.take_spec hz)
  have lower := minp k ((p.takeUntil z hz).append r)
  simp only [Walk.length_append] at split lower
  omega

private theorem minimalFirstContact (f : cycleGraph 6 ↪g G) {x} {i : Fin 6}
    (p : G.Walk x (f i)) (minp : ∀ k (r : G.Walk x (f k)), p.length ≤ r.length) :
    ∀ z ∈ p.support, z ∈ Set.range f → z = f i := by
  classical
  rintro z hz ⟨k,rfl⟩
  by_contra ne
  exact (p.length_takeUntil_lt_length hz ne).not_ge (minp k (p.takeUntil (f k) hz))

/-- Distinct anchors give disjoint shortest spokes throughout the first three
layers. Any common vertex would have both anchors as nearest vertices. -/
theorem disjointSpokes (c : G.Coloring Bool) (f : cycleGraph 6 ↪g G)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    {x y : V} {i j : Fin 6} (p : G.Walk x (f i)) (q : G.Walk y (f j))
    (minp : ∀ k (r : G.Walk x (f k)), p.length ≤ r.length)
    (minq : ∀ k (r : G.Walk y (f k)), q.length ≤ r.length)
    (cap : p.length ≤ 3) (ij : i ≠ j) : p.support.Disjoint q.support := by
  classical
  intro z zp zq
  have mp := suffixMinimum f p zp minp
  have mq := suffixMinimum f q zq minq
  have eq := Nat.le_antisymm (mp j (q.dropUntil z zq)) (mq i (p.dropUntil z zp))
  have split := congrArg Walk.length (p.take_spec zp)
  rw [Walk.length_append] at split
  exact ij (uniqueNearestThroughThree c f no4 no8 (by omega) mp
    (p.dropUntil z zp) (q.dropUntil z zq) rfl eq.symm)

private theorem horizontalLabels (c : G.Coloring Bool) (f : cycleGraph 6 ↪g G)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (m : Fin 6 → Fin 6) (opp : ∀ i, (cycleGraph 6).Adj (m i) (m (i+3)))
    {i j : Fin 6} {d : ℕ} (cap : d ≤ 3) (w : G.Walk (f i) (f j))
    (hw : w.IsPath) (len : w.length = d+d+1)
    (out : ∀ z ∈ w.support, z ∈ Set.range f → z = f i ∨ z = f j) :
    (cycleGraph 6).Adj (if Even d then i else m i) (if Even d then j else m j) := by
  obtain ⟨q, _, lq⟩ := forwardArc i j
  have odd : ¬Even (j-i).val := by
    intro ev
    have arc : Even (q.map f.toHom).length := by simpa only [Walk.length_map, lq] using ev
    obtain ⟨n, hn⟩ := (c.even_length_iff_congr w).mpr ((c.even_length_iff_congr _).mp arc)
    omega
  have table : ∀ a b : Fin 6, ∀ k : Fin 4, ¬Even (b-a).val →
      (if Even k.val then (cycleGraph 6).Adj a b else b = a+3) ∨
      ∃ t : Fin 6, (t.val = (b-a).val ∨ t.val = (a-b).val) ∧
      (k.val+k.val+1+t.val=4 ∨ k.val+k.val+1+t.val=8) := by decide
  rcases table i j ⟨d,by omega⟩ odd with good | ⟨t,arc,h4 | h8⟩
  · change (if Even d then (cycleGraph 6).Adj i j else j = i+3) at good
    by_cases ev : Even d
    · simpa only [if_pos ev] using good
    · simp only [if_neg ev] at good ⊢
      simpa only [good] using opp i
  · exact (forbidEar f w hw out arc (by decide : 2 < 4) no4 (len ▸ h4)).elim
  · exact (forbidEar f w hw out arc (by decide : 2 < 8) no8 (len ▸ h8)).elim

private theorem adjacentLabels (c : G.Coloring Bool) (f : cycleGraph 6 ↪g G)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G)
    (m : Fin 6 → Fin 6) (near : ∀ i, (cycleGraph 6).Adj i (m i))
    (opp : ∀ i, (cycleGraph 6).Adj (m i) (m (i+3)))
    {x y : V} {i j : Fin 6} (p : G.Walk x (f i)) (q : G.Walk y (f j))
    (mp : ∀ k (r : G.Walk x (f k)), p.length ≤ r.length)
    (mq : ∀ k (r : G.Walk y (f k)), q.length ≤ r.length)
    (cp : p.length ≤ 3) (cq : q.length ≤ 3) (e : G.Adj x y) :
    (cycleGraph 6).Adj (if Even p.length then i else m i) (if Even q.length then j else m j) := by
  classical
  have a := mp j (Walk.cons e q)
  have b := mq i (Walk.cons e.symm p)
  simp only [Walk.length_cons] at a b
  by_cases level : p.length = q.length
  · let w := p.reverse.append (Walk.cons e q)
    have len : w.length = p.length+p.length+1 := by simp [w]; omega
    have ij : i ≠ j := by
      intro eq
      obtain ⟨n, hn⟩ := (c.even_length_iff_congr w).mpr (by simp [eq])
      omega
    have sep := disjointSpokes c f no4 no8 p q mp mq cp ij
    have path {v} {k : Fin 6} (r : G.Walk v (f k))
        (minimum : ∀ j (s : G.Walk v (f j)), r.length ≤ s.length) : r.IsPath := by
      have pr := r.bypass_isPath
      rwa [r.bypass_eq_self_of_length_le_length_bypass (minimum k r.bypass)] at pr
    have support : w.support = p.reverse.support ++ q.support := by
      simp only [w, Walk.support_append, Walk.support_cons, List.tail_cons]
    have hw : w.IsPath := by
      rw [Walk.isPath_def, support]
      exact (path p mp).reverse.support_nodup.append (path q mq).support_nodup
        (fun z l r => sep (by simpa only [Walk.support_reverse, List.mem_reverse] using l) r)
    have out (z) (h : z ∈ w.support) (inside : z ∈ Set.range f) : z = f i ∨ z = f j := by
      rw [support, List.mem_append] at h
      rcases h with l | r
      · exact Or.inl (minimalFirstContact f p mp z (by simpa using l) inside)
      · exact Or.inr (minimalFirstContact f q mq z r inside)
    rw [← level]
    exact horizontalLabels c f no4 no8 m opp cp w hw len out
  · have gap : p.length = q.length+1 ∨ q.length = p.length+1 := by omega
    have same : i = j := by
      rcases gap with up | down
      · exact uniqueNearestThroughThree c f no4 no8 cp mp p (Walk.cons e q) rfl (by simp [up])
      · exact (uniqueNearestThroughThree c f no4 no8 cq mq q (Walk.cons e.symm p) rfl (by simp [down])).symm
    subst j
    have flip : Even p.length ↔ ¬Even q.length := by
      simp only [Nat.even_iff]
      rcases gap with up | down <;> omega
    by_cases ev : Even p.length
    · simpa only [if_pos ev, if_neg (flip.mp ev)] using near i
    · have ey : Even q.length := by by_contra no; exact ev (flip.mpr no)
      simpa only [if_neg ev, if_pos ey] using (near i).symm

/-- The radius-three neighborhood retracts onto the given labeled hexagon.
Even layers map to their unique nearest hexagon vertex. Odd layers map to its
mate in a fixed perfect matching of the hexagon. -/
theorem radiusThreeRetract (c : G.Coloring Bool) (f : cycleGraph 6 ↪g G)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) :
    let U : Set V := {x | ∃ i, ∃ p : G.Walk x (f i), p.length ≤ 3}
    ∃ r : G.induce U →g cycleGraph 6,
      (∀ i : Fin 6, r ⟨f i, ⟨i,Walk.nil,by simp⟩⟩ = i) ∧
      ∀ (x : U) (i : Fin 6) (p : G.Walk x.val (f i)),
        (∀ k (q : G.Walk x.val (f k)), p.length ≤ q.length) →
        r x = if Even p.length then i else if i.val % 2 = 0 then i+1 else i-1 := by
  classical
  let U : Set V := {x | ∃ i, ∃ p : G.Walk x (f i), p.length ≤ 3}
  have ex (x : U) : ∃ n : ℕ, ∃ i : Fin 6, ∃ p : G.Walk x.val (f i), p.length = n := by
    obtain ⟨i,p,_⟩ := x.property
    exact ⟨p.length,i,p,rfl⟩
  have attained (x : U) := Nat.find_spec (ex x)
  choose I P matchLen using attained
  have minimal (x : U) (j : Fin 6) (q : G.Walk x.val (f j)) : (P x).length ≤ q.length := by
    rw [matchLen]
    exact Nat.find_min' (ex x) ⟨j,q,rfl⟩
  have cap (x : U) : (P x).length ≤ 3 := by
    obtain ⟨j,q,hq⟩ := x.property
    exact (minimal x j q).trans hq
  let m (i : Fin 6) := if i.val % 2 = 0 then i+1 else i-1
  have near : ∀ i, (cycleGraph 6).Adj i (m i) := by dsimp only [m]; decide
  have opp : ∀ i, (cycleGraph 6).Adj (m i) (m (i+3)) := by dsimp only [m]; decide
  let r (x : U) := if Even (P x).length then I x else m (I x)
  refine ⟨⟨r, fun {x y} e => adjacentLabels c f no4 no8 m near opp (P x) (P y)
      (minimal x) (minimal y) (cap x) (cap y) e⟩, ?_, ?_⟩
  · intro i
    let x : U := ⟨f i, ⟨i,Walk.nil,by simp⟩⟩
    have zero : (P x).length = 0 := Nat.eq_zero_of_le_zero (minimal x i Walk.nil)
    have same : i = I x := f.injective (Walk.eq_of_length_eq_zero zero)
    change (if Even (P x).length then I x else m (I x)) = i
    simpa only [zero, if_pos (by decide : Even (0 : ℕ))] using same.symm
  · intro x i q shortest
    have eq := Nat.le_antisymm (minimal x i q) (shortest (I x) (P x))
    have same := uniqueNearestThroughThree c f no4 no8 (cap x) (minimal x) (P x) q rfl eq.symm
    change (if Even (P x).length then I x else m (I x)) = _
    rw [eq, same]

end HexagonNeighborhood

namespace HexagonNeighborhood
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- For any specified edge of a bipartite graph, absence of squares through
that edge is equivalent to the existence of a homomorphism to the hexagon
whose labels three and four have exactly the two prescribed singleton fibers. -/
theorem squareFreeEdgeIffPinnedMap (c : G.Coloring Bool) {u v : V} (uv : G.Adj u v) :
    (∀ x y, G.Adj u x → x ≠ v → G.Adj v y → y ≠ u → ¬ G.Adj x y) ↔
    ∃ r : G →g cycleGraph 6, (∀ x, r x = 3 ↔ x = u) ∧ (∀ x, r x = 4 ↔ x = v) := by
  classical
  constructor
  · intro clean
    let r (x : V) : Fin 6 := if c x = c v then
        if x = v then 4 else if G.Adj u x then 2 else 0
      else if x = u then 3 else if G.Adj v x then 5 else 1
    have forward {x y : V} (edge : G.Adj x y) (xc : c x = c v) (yc : c y ≠ c v) :
        (cycleGraph 6).Adj (r x) (r y) := by
      have fromV (h : x = v) : G.Adj v y := h ▸ edge
      have fromU (h : y = u) : G.Adj u x := h ▸ edge.symm
      have no := clean x y
      simp only [r, if_pos xc, if_neg yc]
      split_ifs <;> first | decide | (exfalso; grind)
    have hom {x y : V} (edge : G.Adj x y) : (cycleGraph 6).Adj (r x) (r y) := by
      have diff := c.valid edge
      by_cases xc : c x = c v
      · exact forward edge xc (fun yc => diff (xc.trans yc.symm))
      · have yc : c y = c v :=
          (show ∀ a b k : Bool, a ≠ b → a ≠ k → b = k by decide) _ _ _ diff xc
        exact (forward edge.symm yc xc).symm
    have only3 (x : V) : r x = 3 → x = u := by simp only [r]; split_ifs <;> simp_all
    have only4 (x : V) : r x = 4 → x = v := by simp only [r]; split_ifs <;> simp_all
    have atU : r u = 3 := by simp [r, c.valid uv]
    have atV : r v = 4 := by simp [r]
    exact ⟨⟨r,hom⟩, fun x => ⟨only3 x, fun h => h ▸ atU⟩, fun x => ⟨only4 x, fun h => h ▸ atV⟩⟩
  · rintro ⟨r, three, four⟩ x y ux xv vy yu xy
    have left : (cycleGraph 6).Adj (r u) (r x) := r.map_rel' ux
    have right : (cycleGraph 6).Adj (r v) (r y) := r.map_rel' vy
    rw [(three u).mpr rfl] at left
    rw [(four v).mpr rfl] at right
    have x2 := (show ∀ i : Fin 6, (cycleGraph 6).Adj 3 i → i ≠ 4 → i = 2 by decide)
      _ left (fun e => xv ((four x).mp e))
    have y5 := (show ∀ i : Fin 6, (cycleGraph 6).Adj 4 i → i ≠ 3 → i = 5 by decide)
      _ right (fun e => yu ((three y).mp e))
    have edge : (cycleGraph 6).Adj (r x) (r y) := r.map_rel' xy
    rw [x2,y5] at edge
    exact (by decide : ¬ (cycleGraph 6).Adj 2 5) edge

/-- Every pinned map fixes every labeled six-cycle through the distinguished
oriented edge. Only a copy, not an induced embedding, is needed. -/
theorem fixesHexagonThroughPinnedEdge (f : (cycleGraph 6).Copy G) (r : G →g cycleGraph 6)
    (three : ∀ x, r x = 3 ↔ x = f 3) (four : ∀ x, r x = 4 ↔ x = f 4) :
    ∀ i : Fin 6, r (f i) = i := by
  let k := r.comp f.toHom
  have step {i j : Fin 6} (e : (cycleGraph 6).Adj i j) : (cycleGraph 6).Adj (k i) (k j) := k.map_rel' e
  have a3 : k 3 = 3 := (three _).mpr rfl
  have a4 : k 4 = 4 := (four _).mpr rfl
  have only3 (i : Fin 6) : k i = 3 ↔ i = 3 := (three (f i)).trans f.injective.eq_iff
  have only4 (i : Fin 6) : k i = 4 ↔ i = 4 := (four (f i)).trans f.injective.eq_iff
  have turn {i j l : Fin 6} (fixed : k i = i) (e : (cycleGraph 6).Adj i j) (ne : k j ≠ l)
      (sole : ∀ z : Fin 6, (cycleGraph 6).Adj i z → z ≠ l → z = j) : k j = j :=
    sole _ (fixed ▸ step e) ne
  have a2 := turn (j := 2) a3 (by decide) (mt (only4 2).mp (by decide)) (by decide)
  have a5 := turn (j := 5) a4 (by decide) (mt (only3 5).mp (by decide)) (by decide)
  have a1 := turn (j := 1) a2 (by decide) (mt (only3 1).mp (by decide)) (by decide)
  have a0 := turn (j := 0) a5 (by decide) (mt (only4 0).mp (by decide)) (by decide)
  intro i
  change k i = i
  fin_cases i <;> assumption

/-- A square-free edge of any hexagon yields a retraction with both of its
ends as singleton fibers. No condition on squares elsewhere is needed. -/
theorem globalRetractAtEdge (c : G.Coloring Bool) (f : (cycleGraph 6).Copy G)
    (clean : ∀ x y, G.Adj (f 3) x → x ≠ f 4 → G.Adj (f 4) y → y ≠ f 3 → ¬ G.Adj x y) :
    ∃ r : G →g cycleGraph 6, (∀ i : Fin 6, r (f i) = i) ∧
      (∀ x, r x = 3 ↔ x = f 3) ∧ (∀ x, r x = 4 ↔ x = f 4) := by
  obtain ⟨r,three,four⟩ := (squareFreeEdgeIffPinnedMap c
    (f.toHom.map_rel' (by decide : (cycleGraph 6).Adj 3 4))).mp clean
  exact ⟨r,fixesHexagonThroughPinnedEdge f r three four,three,four⟩

/-- The local edge condition follows from the absence of four-cycles. -/
theorem globalHexagonRetract (c : G.Coloring Bool) (f : cycleGraph 6 ↪g G)
    (no4 : ¬ cycleGraph 4 ⊑ G) :
    ∃ r : G →g cycleGraph 6, (∀ i : Fin 6, r (f i) = i) ∧
      (∀ x, r x = 3 ↔ x = f 3) ∧ (∀ x, r x = 4 ↔ x = f 4) := by
  apply globalRetractAtEdge c f.toCopy
  intro x y ux xv vy yu xy
  exact xv (commonUnique no4 yu.symm ux xy.symm (f.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 3 4)) vy.symm)

end HexagonNeighborhood

namespace HexagonNeighborhood
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Removing a specified vertex from a simple cycle is equivalent to finding
a simple path of length two less between its neighbors in the vertex-deleted
graph. This equivalence is independent of the order and degrees. -/
theorem cycleAtIffDeletedPath (s : V) {k : ℕ} (positive : 0 < k) :
    (∃ p : G.Walk s s, p.IsCycle ∧ p.length = k+2) ↔
    ∃ a b : {x : V // x ≠ s}, G.Adj s a.val ∧ G.Adj s b.val ∧
      ∃ p : (G.induce {x | x ≠ s}).Walk a b, p.IsPath ∧ p.length = k := by
  classical
  let S : Set V := {x | x ≠ s}
  constructor
  · rintro ⟨w,cycle,len⟩
    have tailLive : ¬ w.tail.Nil := by
      rw [← Walk.length_eq_zero_iff, Walk.length_tail, len]
      omega
    let q := w.tail.dropLast
    have path : q.IsPath := cycle.isPath_tail.dropLast
    have ends := w.tail.support_dropLast_concat tailLive
    have distinct := cycle.isPath_tail.support_nodup
    rw [← ends, List.nodup_append'] at distinct
    have inside (z : V) (hz : z ∈ q.support) : z ∈ S := by
      intro eq
      exact distinct.2.2 hz (by simp [eq])
    let p := q.induce S inside
    have lift : p.map (Embedding.induce (G := G) S).toHom = q := q.map_induce inside
    refine ⟨_, _, w.adj_snd cycle.not_nil, (w.tail.adj_penultimate tailLive).symm, p, ?_, ?_⟩
    · exact (Walk.isPath_map_iff_of_injective (Embedding.induce (G := G) S).injective).mp (lift ▸ path)
    · have same := congrArg Walk.length lift
      simp only [Walk.length_map] at same
      simp [same,q,len]
  · rintro ⟨a,b,sa,sb,p,path,len⟩
    let inc := (Embedding.induce (G := G) S).toHom
    let q : G.Walk a.val b.val := p.map inc
    have good : q.IsPath := (Walk.isPath_map_iff_of_injective (Embedding.induce (G := G) S).injective).mpr path
    have avoids : s ∉ q.support := by
      rw [show q.support = p.support.map inc from p.support_map inc]
      rintro hs
      obtain ⟨z,_,hz⟩ := List.mem_map.mp hs
      exact z.property hz
    have tailPath : (q.concat sb.symm).IsPath := good.concat avoids sb.symm
    let w := Walk.cons sa (q.concat sb.symm)
    have qlen : q.length = k := (p.length_map inc).trans len
    have wl : w.length = k+2 := by
      change (Walk.cons sa (q.concat sb.symm)).length = k+2
      rw [Walk.length_cons, Walk.length_concat, qlen]
    refine ⟨w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,by omega⟩, wl⟩
    apply Walk.IsPath.mk'
    have live : ¬ w.Nil := by rw [← Walk.length_eq_zero_iff, wl]; omega
    rw [w.support_tail_of_not_nil live]
    exact tailPath.support_nodup

/-- At order k+2, the k-edge path after deleting any chosen vertex is
equivalent to a spanning cycle. If that vertex has degree two, the two path
ends are the two prescribed neighbors. -/
theorem spanningCycleIffDeletedPath [Fintype V] (s : V) {k : ℕ} (positive : 0 < k)
    (order : Fintype.card V = k+2) :
    cycleGraph (k+2) ⊑ G ↔
    ∃ a b : {x : V // x ≠ s}, G.Adj s a.val ∧ G.Adj s b.val ∧
      ∃ p : (G.induce {x | x ≠ s}).Walk a b, p.IsPath ∧ p.length = k := by
  classical
  have contained := cycleGraph_isContained_iff (G := G) (show 2 < k+2 by omega)
  rw [← cycleAtIffDeletedPath s positive]
  constructor
  · intro copy
    obtain ⟨v,w,cyc,len⟩ := contained.mp copy
    have span := Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨cyc,len.trans order.symm⟩
    have visits := span.mem_support s
    exact ⟨w.rotate s visits,cyc.rotate visits,(w.length_rotate s visits).trans len⟩
  · rintro ⟨w,cyc,len⟩
    exact contained.mpr ⟨s,w,cyc,len⟩

end HexagonNeighborhood

namespace HexagonNeighborhood
open SimpleGraph Finset
open scoped Classical

/-- On any cycle the successor pairs the two colors. Each ambient color class
therefore contains at least half the cycle vertices. -/
theorem cycleFitsPart {V : Type*} [Fintype V] {G : SimpleGraph V} (c : G.Coloring Bool)
    (b : Bool) {k : ℕ} (copy : cycleGraph (k+2) ⊑ G) :
    k+2 ≤ 2 * (univ.filter (fun v => c v = b)).card := by
  classical
  obtain ⟨f⟩ := copy
  let A := univ.filter (fun i : Fin (k+2) => c (f i) = b)
  have flip (i : Fin (k+2)) : c (f i) ≠ c (f (i+1)) := by
    apply c.valid
    exact f.toHom.map_rel' (cycleGraph_adj.mpr (Or.inr (by simp)))
  have half : Aᶜ.card ≤ A.card := by
    apply card_le_card_of_injOn (fun i : Fin (k+2) => i+1)
    · intro i hi
      have ni : c (f i) ≠ b := by simpa [A] using hi
      have other := flip i
      apply mem_filter.mpr
      exact ⟨mem_univ _, (show ∀ a d z : Bool, a ≠ z → a ≠ d → d = z by decide) _ _ _ ni other⟩
    · exact fun _ _ _ _ eq => add_right_cancel eq
  have part : A.card ≤ (univ.filter (fun v => c v = b)).card := by
    apply card_le_card_of_injOn (fun i => f i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ eq => f.injective eq
  have count := card_compl_add_card A
  rw [Fintype.card_fin] at count
  omega

/-- At order at most 64, a 64-cycle requires exactly 32 vertices of each color. -/
theorem balancedWhenSpanning {V : Type*} [Fintype V] {G : SimpleGraph V} (c : G.Coloring Bool)
    (b : Bool) (cap : Fintype.card V ≤ 64) (copy : cycleGraph 64 ⊑ G) :
    (univ.filter (fun v => c v = b)).card = 32 ∧ (univ.filter (fun v => c v ≠ b)).card = 32 := by
  classical
  let A := univ.filter (fun v => c v = b)
  let B := univ.filter (fun v => c v ≠ b)
  have comp : B = Aᶜ := by ext v; simp [A,B]
  have count := card_compl_add_card A
  rw [← comp] at count
  have left := cycleFitsPart c b (k := 62) copy
  have right := cycleFitsPart c (!b) (k := 62) copy
  have ne : univ.filter (fun v => c v = !b) = B := by
    ext v
    simp only [B,mem_filter,mem_univ,true_and]
    cases c v <;> cases b <;> decide
  rw [ne] at right
  change 64 ≤ 2*A.card at left
  change A.card=32 ∧ B.card=32
  omega

/-- If the low-degree vertex is in a color class no larger than its opposite
and the opposite class meets the floor, its own class must exceed the floor
somewhere. This uses no cycle assumption. -/
theorem excessOnDeficientSide {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring Bool) (s : V) (d : ℕ) (low : G.degree s < d)
    (floor : ∀ v, c v ≠ c s → d ≤ G.degree v)
    (size : (univ.filter (fun v => c v = c s)).card ≤ (univ.filter (fun v => c v ≠ c s)).card) :
    ∃ v, c v = c s ∧ d < G.degree v := by
  classical
  by_contra! limited
  let A := univ.filter (fun v => c v = c s)
  let B := univ.filter (fun v => c v ≠ c s)
  have memA {v} : v ∈ A ↔ c v = c s := by simp [A]
  have memB {v} : v ∈ B ↔ c v ≠ c s := by simp [B]
  have bip : G.IsBipartiteWith (A : Set V) (B : Set V) := by
    refine ⟨Set.disjoint_left.mpr (fun v va vb => memB.mp vb (memA.mp va)), ?_⟩
    intro v w e
    change (v ∈ A ∧ w ∈ B) ∨ (v ∈ B ∧ w ∈ A)
    simp only [memA,memB]
    have valid := c.valid e
    revert valid
    cases c v <;> cases c w <;> cases c s <;> decide
  have strict : (∑ v ∈ A, G.degree v) < ∑ _v ∈ A, d :=
    sum_lt_sum (fun v hv => limited v (memA.mp hv)) ⟨s,memA.mpr rfl,low⟩
  have right : (∑ _v ∈ B, d) ≤ ∑ v ∈ B, G.degree v := sum_le_sum (fun v hv => floor v (memB.mp hv))
  have eq := isBipartiteWith_sum_degrees_eq bip
  change (∑ v ∈ A, G.degree v) = ∑ v ∈ B, G.degree v at eq
  rw [eq] at strict
  simp only [sum_const,smul_eq_mul] at strict right
  exact (not_lt_of_ge (Nat.mul_le_mul_right d size)) (right.trans_lt strict)

end HexagonNeighborhood

open SimpleGraph Finset HexagonNeighborhood
open scoped Classical

/-- With a color class of size below 32, the residual witness must have length 32. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (s t : V)
    (c : J.Coloring Bool) (f : cycleGraph 6 ↪g J),
    Fintype.card V ≤ 64 → s ≠ t → J.degree s = 2 → 2 ≤ J.degree t →
    (∀ v, v ≠ s → v ≠ t → 3 ≤ J.degree v) → (J.induce {v | v ≠ s}).Connected →
    c s = c t → (¬ cycleGraph 4 ⊑ J) → (¬ cycleGraph 8 ⊑ J) → (¬ cycleGraph 16 ⊑ J) →
    (∀ i, 3 ≤ J.degree (f i)) →
    (∀ y, y ∉ Set.range f → ∀ i j, J.Adj y (f i) → J.Adj y (f j) → i = j) →
    (∃ r : J →g cycleGraph 6, (∀ i : Fin 6, r (f i) = i) ∧
      (∀ x, r x = 3 ↔ x = f 3) ∧ (∀ x, r x = 4 ↔ x = f 4)) →
    (let U : Set V := {x | ∃ i, ∃ p : J.Walk x (f i), p.length ≤ 3}
     ∃ r : J.induce U →g cycleGraph 6, (∀ i : Fin 6, r ⟨f i, ⟨i,Walk.nil,by simp⟩⟩ = i) ∧
       ∀ (x : U) (i : Fin 6) (p : J.Walk x.val (f i)),
         (∀ k (q : J.Walk x.val (f k)), p.length ≤ q.length) →
         r x = if Even p.length then i else if i.val % 2 = 0 then i+1 else i-1) →
    (∀ (x : V) (d : ℕ), d ≤ 3 → (∀ k (p : J.Walk x (f k)), d ≤ p.length) →
      ∀ (i j : Fin 6) (p : J.Walk x (f i)) (q : J.Walk x (f j)), p.length = d → q.length = d → i = j) →
    (∀ (i j : Fin 6) (p : J.Walk (f i) (f j)), p.IsPath →
      (∀ z ∈ p.support, z ∈ Set.range f → z = f i ∨ z = f j) → p.length + (j-i).val ≠ 32) →
    ((univ.filter (fun v => c v = c s)).card < 32 ∨ (univ.filter (fun v => c v ≠ c s)).card < 32) →
    cycleGraph 32 ⊑ J

/-- In the 32 by 32 case, a 64-cycle is equivalent to a 62-edge path
between the two neighbors of the degree-two vertex after deleting it. The
class containing the degree defect must also contain a vertex of degree at least four. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (s t : V)
    (c : J.Coloring Bool) (f : cycleGraph 6 ↪g J),
    Fintype.card V ≤ 64 → s ≠ t → J.degree s = 2 → 2 ≤ J.degree t →
    (∀ v, v ≠ s → v ≠ t → 3 ≤ J.degree v) → (J.induce {v | v ≠ s}).Connected →
    c s = c t → (¬ cycleGraph 4 ⊑ J) → (¬ cycleGraph 8 ⊑ J) → (¬ cycleGraph 16 ⊑ J) →
    (∀ i, 3 ≤ J.degree (f i)) →
    (∀ y, y ∉ Set.range f → ∀ i j, J.Adj y (f i) → J.Adj y (f j) → i = j) →
    (∃ r : J →g cycleGraph 6, (∀ i : Fin 6, r (f i) = i) ∧
      (∀ x, r x = 3 ↔ x = f 3) ∧ (∀ x, r x = 4 ↔ x = f 4)) →
    (let U : Set V := {x | ∃ i, ∃ p : J.Walk x (f i), p.length ≤ 3}
     ∃ r : J.induce U →g cycleGraph 6, (∀ i : Fin 6, r ⟨f i, ⟨i,Walk.nil,by simp⟩⟩ = i) ∧
       ∀ (x : U) (i : Fin 6) (p : J.Walk x.val (f i)),
         (∀ k (q : J.Walk x.val (f k)), p.length ≤ q.length) →
         r x = if Even p.length then i else if i.val % 2 = 0 then i+1 else i-1) →
    (∀ (x : V) (d : ℕ), d ≤ 3 → (∀ k (p : J.Walk x (f k)), d ≤ p.length) →
      ∀ (i j : Fin 6) (p : J.Walk x (f i)) (q : J.Walk x (f j)), p.length = d → q.length = d → i = j) →
    (∀ (i j : Fin 6) (p : J.Walk (f i) (f j)), p.IsPath →
      (∀ z ∈ p.support, z ∈ Set.range f → z = f i ∨ z = f j) → p.length + (j-i).val ≠ 32) →
    (univ.filter (fun v => c v = c s)).card = 32 → (univ.filter (fun v => c v ≠ c s)).card = 32 →
    (∃ h, c h = c s ∧ 4 ≤ J.degree h) →
    cycleGraph 32 ⊑ J ∨ ∃ a b : {x : V // x ≠ s}, J.Adj s a.val ∧ J.Adj s b.val ∧
      ∃ p : (J.induce {x | x ≠ s}).Walk a b, p.IsPath ∧ p.length = 62

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro thin full V fin J dec s t cap st ds dt rest conn color no4 no8 no16 hex
  obtain ⟨c,same⟩ := color
  obtain ⟨f,healthy,attached⟩ := hex
  by_cases has : cycleGraph 32 ⊑ J
  · exact Or.inl has
  have globalFold := globalHexagonRetract c f no4
  have fold := radiusThreeRetract c f no4 no8
  have gate (x : V) (d : ℕ) (limit : d ≤ 3) (minimal : ∀ k (p : J.Walk x (f k)), d ≤ p.length)
      (i j : Fin 6) (p : J.Walk x (f i)) (q : J.Walk x (f j)) (lp : p.length = d)
      (lq : q.length = d) : i = j := uniqueNearestThroughThree c f no4 no8 limit minimal p q lp lq
  have ears (i j : Fin 6) (p : J.Walk (f i) (f j)) (hp : p.IsPath)
      (out : ∀ z ∈ p.support, z ∈ Set.range f → z = f i ∨ z = f j) : p.length+(j-i).val ≠ 32 :=
    forbidEar f p hp out (Or.inl rfl) (by decide) has
  let A := univ.filter (fun v => c v = c s)
  let B := univ.filter (fun v => c v ≠ c s)
  by_cases small : A.card < 32 ∨ B.card < 32
  · exact Or.inl (thin V J s t c f cap st ds dt rest conn same no4 no8 no16 healthy attached
      globalFold fold gate ears small)
  have comp : B = Aᶜ := by ext v; simp [A,B]
  have count := card_compl_add_card A
  rw [← comp] at count
  have ac : A.card = 32 := by omega
  have bc : B.card = 32 := by omega
  have right (v : V) (neq : c v ≠ c s) : 3 ≤ J.degree v :=
    rest v (by rintro rfl; exact neq rfl) (by rintro rfl; exact neq same.symm)
  have high := excessOnDeficientSide J c s 3 (by omega) right (show A.card ≤ B.card by omega)
  rcases full V J s t c f cap st ds dt rest conn same no4 no8 no16 healthy attached globalFold fold gate ears
      ac bc high with found | path
  · exact Or.inl found
  · exact Or.inr ((spanningCycleIffDeletedPath s (by decide : 0 < 62)
      (show Fintype.card V = 62+2 by omega)).mpr path)

/-- The residual cases together have exactly the strength of the parent long-cycle step. -/
theorem residuals_iff : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  classical
  refine ⟨fun old => ⟨?_,?_⟩, fun h => main h.1 h.2⟩
  · intro V fin J dec s t c f cap st ds dt rest conn same no4 no8 no16 healthy attached globalFold fold gate ears small
    rcases old V J s t cap st ds dt rest conn ⟨c,same⟩ no4 no8 no16 ⟨f,healthy,attached⟩ with h | h
    · exact h
    · have b := balancedWhenSpanning c (c s) cap h
      omega
  · intro V fin J dec s t c f cap st ds dt rest conn same no4 no8 no16 healthy attached globalFold fold gate ears ac bc high
    rcases old V J s t cap st ds dt rest conn ⟨c,same⟩ no4 no8 no16 ⟨f,healthy,attached⟩ with h | h64
    · exact Or.inl h
    · let g : (cycleGraph 64).Copy J := Classical.choice h64
      have lower : 64 ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective _ g.injective
      exact Or.inr ((spanningCycleIffDeletedPath s (by decide : 0 < 62)
        (show Fintype.card V = 62+2 by omega)).mp h64)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H2_R2
