import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1

/-!
# Bipartite sides at uncovered edges of Erdős–Gyárfás

A vertex-minimum biconnected counterexample has no bipartite proper side
at an uncovered edge. More generally, an odd terminal path and unique
attachments to a bipartite side C give a biconnected graph on fewer than
|C| vertices, of minimum degree at least three. Deleting a distinguished vertex
from this nonbipartite graph leaves a connected bipartite graph. Every even
cycle lifts at unchanged length into C.

Choose a connected interior region. If there are only two attachment
vertices, one occurs at each exit. Their colors are opposite. Removing them
leaves a nonempty, strictly smaller region to which the argument applies.
With at least three attachments the two exits can be identified. On splitting
the identified vertex, the only alternative to a lifted cycle would be an
even port-to-port path. The ports have opposite colors.

For the bounded parent step the auxiliary block has at most 64 vertices.
The high-degree exceptional-vertex case also occurs without an order bound
in PR #31338. At a cubic exceptional vertex a single edge meets every odd
cycle and avoids every even cycle. Its deletion gives a bipartite graph
whose two possible degree deficits are in the same color class.

After deleting all degree-two vertices, the graph has at most 63 vertices.
One colour class retains minimum degree three, and the total deficit from
degree three on the other side is at most four. H3 isolates the girth
estimate for this graph. It forces the hexagon in H2 to avoid every
degree-two vertex while retaining its induced frame and attachment property.

The cubic-apex branch has a further structural reduction. In a connected
bipartite graph with at most two degree-two defects, a degree-four-or-higher
vertex forces a cycle of length 4, 6, 8 or 16 through order 70, or through
77 with just one actual defect. The two defects may be in either color. In the
same-color application the bipartite degree sums force a high-degree vertex.

Here is the local count. Assume all cycles have length greater than eight.
Only two directions at the root can encounter a defect before depth five.
Two other directions each offer two forward branches with eight leaves each.
If the fifth sphere has at most 23 vertices, two leaves lie in different
subbranches on both sides and give two internally disjoint paths of length
eight. Avoiding this 16-cycle therefore costs at least 24 fifth-layer vertices.
A defect at distance 1, 2, or 3 costs 7, 3, or 1 vertices in the preceding
layers. The resulting lower bound is stated in `orderBoundWithoutSixteen`.

J. Tranquilli (arXiv:2608.02675) uses the cubic Moore bound to force a
hexagon below order 62. The argument here treats irregular graphs and degree
defects, and uses intersecting branches to force length 16. No enumeration
of ambient graphs or external computational certificate is used.

This builds on foldRegionDetour and splitCycleAtPorts from the ancestor
reduction. The published computational bounds of Ducoffe and Dumitru
(arXiv:2609.28594) give context for the remaining finite questions.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1

open SimpleGraph
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2 (chooseConnectedRegion componentSeesBoth
  splitCycleAtPorts trimTerminalPath bankTopologyUncovered allBankDetour deleteCycleEdge)

/-- In a bicolored region with two opposite-colored exits, find a connected
subregion having at least three distinct attachment vertices. If the current
subregion has only two, their colors are again opposite and they become the
next exits. The interior degree bound prevents the region from becoming empty. -/
theorem findThickRegion {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (block : ∀ (z : V) (S : Set V), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, G.Adj u v)
    {B : Set V} (c : (G.induce B).Coloring Bool)
    (P : Set V) (pb : P ⊆ B) (live : P.Nonempty) (floor : ∀ u ∈ P, 3 ≤ G.degree u)
    {x y : B} (opp : c x ≠ c y) (xp : x.val ∉ P) (yp : y.val ∉ P)
    (closed : ∀ u ∈ P, ∀ v, G.Adj u v → v ∈ P ∨ v = x.val ∨ v = y.val) :
    ∃ (s t : B) (R : Set V), R ⊆ P ∧ s.val ∉ R ∧ t.val ∉ R ∧ c s ≠ c t ∧
      (G.induce R).Connected ∧ (∀ u ∈ R, ∀ v, G.Adj u v → v ∈ R ∨ v = s.val ∨ v = t.val) ∧
      3 ≤ {u | u ∈ R ∧ (G.Adj s.val u ∨ G.Adj t.val u)}.ncard := by
  classical
  induction P using (measure (fun S : Set V => S.ncard)).wf.induction generalizing x y with
  | h P ih =>
    obtain ⟨R, rl, rp, conn, br⟩ := chooseConnectedRegion G P live closed
    let ports := {u | u ∈ R ∧ (G.Adj x.val u ∨ G.Adj y.val u)}
    by_cases many : 3 ≤ ports.ncard
    · exact ⟨x, y, R, rp, fun h => xp (rp h), fun h => yp (rp h), opp, conn, br, many⟩
    obtain ⟨w, wr⟩ := rl
    have xy : x.val ≠ y.val := fun e => opp (congrArg c (Subtype.ext e))
    obtain ⟨⟨u, _, xu⟩, v, _, yv⟩ := componentSeesBoth block xy R ⟨w, wr⟩
      (fun h => xp (rp h)) (fun h => yp (rp h)) br
    let U : B := ⟨u.val, pb (rp u.property)⟩
    let W : B := ⟨v.val, pb (rp v.property)⟩
    have split {i : R} (xi : G.Adj x.val i.val) (yi : G.Adj y.val i.val) : False := by
      let I : B := ⟨i.val, pb (rp i.property)⟩
      have a := c.valid (show (G.induce B).Adj x I from xi)
      have b := c.valid (show (G.induce B).Adj y I from yi)
      exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False) _ _ _ opp a b
    have uv : u.val ≠ v.val := fun e => split (i := v) (e ▸ xu) yv
    have opposite : c U ≠ c W := by
      have a := c.valid (show (G.induce B).Adj x U from xu)
      have b := c.valid (show (G.induce B).Adj y W from yv)
      exact (by decide : ∀ a b u v : Bool, a ≠ b → a ≠ u → b ≠ v → u ≠ v) _ _ _ _ opp a b
    have um : u.val ∈ ports := ⟨u.property, Or.inl xu⟩
    have vm : v.val ∈ ports := ⟨v.property, Or.inr yv⟩
    have only {i : V} (h : i ∈ ports) : i = u.val ∨ i = v.val := by
      by_contra! no
      exact many ((Set.two_lt_ncard_iff (s := ports)).mpr ⟨i, u.val, v.val, h, um, vm, no.1, no.2, uv⟩)
    let T := {i | i ∈ R ∧ i ≠ u.val ∧ i ≠ v.val}
    have sub : T ⊆ P := fun _ h => rp h.1
    have small : T ⊂ P := ⟨sub, fun h => (h (rp u.property)).2.1 rfl⟩
    have nonempty : T.Nonempty := by
      by_contra empty
      have inc : G.neighborFinset u.val ⊆ {x.val, v.val} := by
        intro j hj
        have edge := (G.mem_neighborFinset ..).mp hj
        rcases br _ u.property j edge with jr | jx | jy
        · by_cases jv : j = v.val
          · simp [jv]
          · exact (empty ⟨j, jr, edge.ne.symm, jv⟩).elim
        · simp [jx]
        · exact (split (i := u) xu (jy ▸ edge.symm)).elim
      have bound := Finset.card_le_card inc
      have two := Finset.card_insert_le x.val ({v.val} : Finset V)
      simp only [Finset.card_singleton] at two
      rw [card_neighborFinset_eq_degree] at bound
      have three := floor u.val (rp u.property)
      omega
    have bt (i) (hi : i ∈ T) (j) (edge : G.Adj i j) : j ∈ T ∨ j = U.val ∨ j = W.val := by
      rcases br i hi.1 j edge with jr | jx | jy
      · by_cases ju : j = u.val
        · exact .inr (.inl ju)
        by_cases jv : j = v.val
        · exact .inr (.inr jv)
        · exact .inl ⟨jr, ju, jv⟩
      · exact ((only ⟨hi.1, .inl (jx ▸ edge.symm)⟩).elim hi.2.1 hi.2.2).elim
      · exact ((only ⟨hi.1, .inr (jy ▸ edge.symm)⟩).elim hi.2.1 hi.2.2).elim
    obtain ⟨s, t, S, st, h⟩ := ih T (show T.ncard < P.ncard from Set.ncard_lt_ncard small)
      (sub.trans pb) nonempty (fun i hi => floor i (sub hi)) opposite (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) bt
    exact ⟨s, t, S, st.trans sub, h⟩

/-- Every even cycle in the folded graph lifts at the same length into the
original colored side. Deleting the identified vertex recovers the connected
bipartite interior. The map and the degree argument follow foldRegionDetour. -/
theorem foldEvenCore {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (block : ∀ (z : V) (S : Set V), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, G.Adj u v)
    {B : Set V} (χ : (G.induce B).Coloring Bool) {x y : V} (xb : x ∈ B) (yb : y ∈ B)
    (opp : χ ⟨x, xb⟩ ≠ χ ⟨y, yb⟩)
    (R : Set V) (rb : R ⊆ B) (xr : x ∉ R) (yr : y ∉ R) (conn : (G.induce R).Connected)
    (bound : ∀ u ∈ R, ∀ v, G.Adj u v → v ∈ R ∨ v = x ∨ v = y)
    (deg : ∀ u ∈ R, 3 ≤ G.degree u)
    (many : 3 ≤ {u | u ∈ R ∧ (G.Adj x u ∨ G.Adj y u)}.ncard) :
    ∃ (W : Type) (_ : Fintype W) (K : SimpleGraph W) (_ : DecidableRel K.Adj) (z : W),
      Fintype.card W = R.ncard + 1 ∧ 3 ≤ K.minDegree ∧
      (∀ (t : W) (S : Set W), t ∈ S → (∃ u ∈ S, u ≠ t) → (∃ v, v ∉ S) →
        ∃ u ∈ S, u ≠ t ∧ ∃ v ∉ S, K.Adj u v) ∧
      (K.induce {i | i ≠ z}).Connected ∧ (K.induce {i | i ≠ z}).Colorable 2 ∧ ¬ K.Colorable 2 ∧
      ∀ {w : W} (p : K.Walk w w), p.IsCycle → Even p.length →
        ∃ (i : B) (q : (G.induce B).Walk i i), q.IsCycle ∧ q.length = p.length := by
  classical
  have xy : x ≠ y := fun e => opp (congrArg χ (Subtype.ext e))
  have split (u : V) (ur : u ∈ R) (xu : G.Adj x u) (yu : G.Adj y u) : False := by
    let i : B := ⟨u, rb ur⟩
    have a := χ.valid (show (G.induce B).Adj ⟨x, xb⟩ i from xu)
    have b := χ.valid (show (G.induce B).Adj ⟨y, yb⟩ i from yu)
    exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False) _ _ _ opp a b
  let U := insert x R
  let z : U := ⟨x, Or.inl rfl⟩
  let π (v : V) : U := if h : v ∈ R then ⟨v, Or.inr h⟩ else z
  have inside (v : V) (hv : v ∈ R) : (π v).val = v := by simp [π, hv]
  have outside (v : V) (hv : v ∉ R) : π v = z := dif_neg hv
  have inv (t : U) : π t.val = t := by
    rcases t.property with e | h
    · exact (outside _ (e ▸ xr)).trans (Subtype.ext e.symm)
    · exact Subtype.ext (inside _ h)
  have isolated {u : V} {t : U} (eq : π u = t) (tz : t ≠ z) : u = t.val := by
    by_cases ur : u ∈ R
    · exact (inside u ur).symm.trans (congrArg Subtype.val eq)
    · exact (tz (eq.symm.trans (outside u ur))).elim
  have region {t : U} (tz : t ≠ z) : t.val ∈ R := t.property.resolve_left (fun e => tz (Subtype.ext e))
  let K := G.map π
  let : DecidableRel K.Adj := fun _ _ => Classical.propDecidable _
  have maps {u v : V} (e : G.Adj u v) (ne : π u ≠ π v) : K.Adj (π u) (π v) :=
    SimpleGraph.map_adj_apply' e ne
  have leaf (u : V) (m : u ∈ R) : π u ≠ z := by
    intro e
    have ux : u = x := (inside u m).symm.trans (congrArg Subtype.val e)
    exact xr (ux ▸ m)
  have bounds (t : U) : 3 ≤ K.degree t := by
    by_cases tz : t = z
    · subst t
      let A := {u | u ∈ R ∧ (G.Adj x u ∨ G.Adj y u)}
      have count := Finset.card_le_card_of_injOn (s := A.toFinset) (t := K.neighborFinset z) π (by
        intro u hu
        have mem := Set.mem_toFinset.mp hu
        have ne := (leaf u mem.1).symm
        apply (K.mem_neighborFinset ..).mpr
        rcases mem.2 with e | e
        · rw [← outside x xr] at ne ⊢
          exact maps e ne
        · rw [← outside y yr] at ne ⊢
          exact maps e ne) (by
        intro i hi j hj eq
        exact (inside i (Set.mem_toFinset.mp hi).1).symm.trans
          ((congrArg Subtype.val eq).trans (inside j (Set.mem_toFinset.mp hj).1)))
      rw [← Set.ncard_eq_toFinset_card', card_neighborFinset_eq_degree] at count
      exact many.trans count
    · have rt := region tz
      have border (v) (e : G.Adj t.val v) (vR : v ∉ R) : v = x ∨ v = y :=
        (bound _ rt v e).resolve_left vR
      have inj {i j : V} (ei : G.Adj t.val i) (ej : G.Adj t.val j) (eq : π i = π j) : i = j := by
        by_cases ir : i ∈ R
        · have jr : j ∈ R := by by_contra h; exact leaf i ir (eq.trans (outside j h))
          exact (inside i ir).symm.trans ((congrArg Subtype.val eq).trans (inside j jr))
        · have jr : j ∉ R := fun h => leaf j h (eq.symm.trans (outside i ir))
          rcases border i ei ir with rfl | rfl <;> rcases border j ej jr with rfl | rfl
          · rfl
          · exact (split _ rt ei.symm ej.symm).elim
          · exact (split _ rt ej.symm ei.symm).elim
          · rfl
      have count := Finset.card_le_card_of_injOn (s := G.neighborFinset t.val)
        (t := K.neighborFinset t) π (by
          intro u hu
          have e := (G.mem_neighborFinset ..).mp hu
          apply (K.mem_neighborFinset ..).mpr
          rw [← inv t]
          apply maps e
          intro eq
          exact e.ne (isolated (eq.symm.trans (inv t)) tz).symm) (by
          intro i hi j hj eq
          exact inj ((G.mem_neighborFinset ..).mp hi) ((G.mem_neighborFinset ..).mp hj) eq)
      exact (deg _ rt).trans (by simpa only [card_neighborFinset_eq_degree] using count)
  have blockK (t : U) (S : Set U) (ht : t ∈ S) (inn : ∃ u ∈ S, u ≠ t) (out : ∃ v, v ∉ S) :
      ∃ u ∈ S, u ≠ t ∧ ∃ v ∉ S, K.Adj u v := by
    obtain ⟨i, hi, it⟩ := inn
    obtain ⟨j, hj⟩ := out
    let T := {v : V | π v ∈ S}
    have mem (u : U) : u.val ∈ T ↔ u ∈ S := by simp [T, inv]
    by_cases tz : t = z
    · subst t
      have ir : i.val ∈ R := region it
      have jr : j.val ∈ R := region (fun e => hj (e ▸ ht))
      obtain ⟨p⟩ := conn.preconnected (⟨i.val, ir⟩ : R) ⟨j.val, jr⟩
      obtain ⟨d, _, h₁, h₂⟩ := p.exists_boundary_dart {u : R | u.val ∈ T} ((mem i).mpr hi) (fun h => hj ((mem j).mp h))
      exact ⟨π d.fst.val, h₁, leaf _ d.fst.property, π d.snd.val, h₂,
        maps d.adj (fun eq => h₂ (show π d.snd.val ∈ S from eq ▸ h₁))⟩
    · obtain ⟨u, hu, ut, v, hv, uv⟩ := block t.val T ((mem t).mpr ht)
        ⟨i.val, (mem i).mpr hi, fun e => it (Subtype.ext e)⟩ ⟨j.val, fun h => hj ((mem j).mp h)⟩
      exact ⟨π u, hu, fun eq => ut (isolated eq tz), π v, hv, maps uv (fun eq => hv (show π v ∈ S from eq ▸ (hu : π u ∈ S)))⟩
  have yu : y ∉ U := fun h => h.elim xy.symm yr
  let : Nonempty U := ⟨z⟩
  let D := {i : U | i ≠ z}
  let into : G.induce R →g K.induce D :=
    ⟨fun i => ⟨π i.val, leaf i.val i.property⟩, by
      intro i j e
      exact maps e (fun eq => e.ne (Subtype.ext ((inside _ i.property).symm.trans
        ((congrArg Subtype.val eq).trans (inside _ j.property)))))⟩
  have interior {u v : U} (uz : u ≠ z) (vz : v ≠ z) : K.Adj u v → G.Adj u.val v.val := by
    rintro ⟨_, i, j, e, iu, jv⟩
    simpa only [isolated iu uz, isolated jv vz] using e
  let back : K.induce D →g G.induce B :=
    ⟨fun i => ⟨i.val.val, rb (region i.property)⟩, fun {i j} e => interior i.property j.property e⟩
  have nonbip : ¬ K.Colorable 2 := by
    intro bip
    let κ := K.recolorOfEquiv finTwoEquiv bip.some
    obtain ⟨i₀⟩ := conn.nonempty
    obtain ⟨⟨i, _, xi⟩, j, _, yj⟩ := componentSeesBoth block xy R i₀ xr yr bound
    obtain ⟨walk⟩ := conn.preconnected i j
    let inc : G.induce R →g G.induce B := ⟨fun u => ⟨u.val, rb u.property⟩, fun e => e⟩
    let toK := ((Embedding.induce (G := K) D).toHom).comp into
    have a := χ.valid (show (G.induce B).Adj ⟨x, xb⟩ (inc i) from xi)
    have b := χ.valid (show (G.induce B).Adj ⟨y, yb⟩ (inc j) from yj)
    have diff : χ (inc i) ≠ χ (inc j) :=
      (by decide : ∀ a b u v : Bool, a ≠ b → a ≠ u → b ≠ v → u ≠ v) _ _ _ _ opp a b
    have zi : K.Adj z (toK i) := by
      change K.Adj z (π i.val)
      rw [← outside x xr]
      exact maps xi (by rw [outside x xr]; exact (leaf _ i.property).symm)
    have zj : K.Adj z (toK j) := by
      change K.Adj z (π j.val)
      rw [← outside y yr]
      exact maps yj (by rw [outside y yr]; exact (leaf _ j.property).symm)
    have same : κ (toK i) = κ (toK j) :=
      (by decide : ∀ z a b : Bool, z ≠ a → z ≠ b → a = b) _ _ _ (κ.valid zi) (κ.valid zj)
    have even := (κ.even_length_iff_congr (walk.map toK)).mpr (Bool.eq_iff_iff.mp same)
    apply diff
    apply Bool.eq_iff_iff.mpr
    apply (χ.even_length_iff_congr (walk.map inc)).mp
    simpa only [Walk.length_map] using even
  refine ⟨U, inferInstance, K, inferInstance, z, ?_, K.le_minDegree_of_forall_le_degree 3 bounds,
    blockK, conn.map into ?_, ⟨((G.induce B).recolorOfEquiv finTwoEquiv.symm χ).comp back⟩, nonbip, ?_⟩
  · rw [Set.fintypeCard_eq_ncard, Set.ncard_insert_of_notMem xr]
  · intro i
    exact ⟨⟨i.val.val, region i.property⟩, Subtype.ext (inv i.val)⟩
  · intro w p hp ev
    let f : U ↪ B := ⟨fun t => ⟨t.val, (Set.insert_subset xb rb) t.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun i : B => i.val) h)⟩
    apply (splitCycleAtPorts (G.induce B) K f z (y := ⟨y, yb⟩)
      (fun t e => yu ((show t.val = y from congrArg (fun i : B => i.val) e) ▸ t.property)) {i | i.val ∈ R}
      (fun _ h => region h) (fun _ _ uz vz e => interior uz vz e) (by
        rintro u ⟨zu, i, j, e, iz, ju⟩
        have eq := isolated ju (Ne.symm zu)
        have ir : i ∉ R := fun h => leaf i h iz
        change G.Adj x u.val ∨ G.Adj y u.val
        rcases (bound u.val (region zu.symm) i (eq ▸ e.symm)).resolve_left ir with h | h
        · exact Or.inl (by simpa only [h, eq] using e)
        · exact Or.inr (by simpa only [h, eq] using e)) p hp).resolve_right
    rintro ⟨r, _, lr, _⟩
    exact opp (Bool.eq_iff_iff.mpr ((χ.even_length_iff_congr r).mp (lr ▸ ev)))

/-- A bipartite side with unique attachments and an odd terminal path with
at least one interior vertex contains all even cycle lengths of a smaller block.
The bound is local in the size of the side, even if the ambient graph is large. -/
theorem oddBankCore {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (block : ∀ (z : V) (S : Set V), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, G.Adj u v)
    {a b : V} (C : Set V) {x y : C}
    (uniqueX : ∀ u : C, G.Adj a u.val → u = x) (uniqueY : ∀ u : C, G.Adj b u.val → u = y)
    (bip : (G.induce C).Colorable 2)
    (bound : ∀ i ∈ C, ∀ j, G.Adj i j → j ∈ C ∨ j = a ∨ j = b)
    (floor : ∀ i ∈ C, 3 ≤ G.degree i) (p : G.Walk a b) (hp : p.IsPath)
    (long : 2 ≤ p.length) (odd : ¬ Even p.length)
    (inside : ∀ u ∈ p.support, u ≠ a → u ≠ b → u ∈ C) :
    ∃ (W : Type) (_ : Fintype W) (K : SimpleGraph W) (_ : DecidableRel K.Adj) (z : W),
      Fintype.card W + 1 ≤ C.ncard ∧ 3 ≤ K.minDegree ∧
      (∀ (t : W) (S : Set W), t ∈ S → (∃ u ∈ S, u ≠ t) → (∃ v, v ∉ S) →
        ∃ u ∈ S, u ≠ t ∧ ∃ v ∉ S, K.Adj u v) ∧
      (K.induce {i | i ≠ z}).Connected ∧ (K.induce {i | i ≠ z}).Colorable 2 ∧ ¬ K.Colorable 2 ∧
      ∀ {w : W} (q : K.Walk w w), q.IsCycle → Even q.length →
        ∃ (v : C) (r : (G.induce C).Walk v v), r.IsCycle ∧ r.length = q.length := by
  classical
  obtain ⟨r, _, lr⟩ := trimTerminalPath C uniqueX uniqueY p hp long inside
  let c := (G.induce C).recolorOfEquiv finTwoEquiv bip.some
  have opposite : c x ≠ c y := by
    intro eq
    exact odd (lr ▸ ((c.even_length_iff_congr r).mpr (Bool.eq_iff_iff.mp eq)).add even_two)
  have xy : x.val ≠ y.val := fun e => opposite (congrArg c (Subtype.ext e))
  let P := {i : V | i ∈ C ∧ i ≠ x.val ∧ i ≠ y.val}
  have xp : x.val ∉ P := fun h => h.2.1 rfl
  have yp : y.val ∉ P := fun h => h.2.2 rfl
  have allC : insert x.val (insert y.val P) = C := by
    ext i
    by_cases hx : i = x.val
    · subst i
      simp [x.property]
    by_cases hy : i = y.val
    · subst i
      simp [y.property]
    · simp [P, hx, hy]
  have count := congrArg Set.ncard allC
  rw [Set.ncard_insert_of_notMem (fun h => h.elim xy xp), Set.ncard_insert_of_notMem yp] at count
  have live : P.Nonempty := by
    by_contra empty
    have inc : G.neighborFinset x.val ⊆ {a, y.val} := by
      intro i hi
      have edge := (G.mem_neighborFinset ..).mp hi
      rcases bound x.val x.property i edge with here | atA | atB
      · by_cases iy : i = y.val
        · simp [iy]
        · exact (empty ⟨i, here, edge.ne.symm, iy⟩).elim
      · simp [atA]
      · exact (xy (congrArg Subtype.val (uniqueY x (atB ▸ edge.symm)))).elim
    have lower := Finset.card_le_card inc
    have upper := Finset.card_insert_le a ({y.val} : Finset V)
    simp only [card_neighborFinset_eq_degree, Finset.card_singleton] at lower upper
    have := floor x.val x.property
    omega
  have boundP (i : V) (hi : i ∈ P) (j : V) (ij : G.Adj i j) : j ∈ P ∨ j = x.val ∨ j = y.val := by
    rcases bound i hi.1 j ij with jc | rfl | rfl
    · by_cases jx : j = x.val
      · exact Or.inr (Or.inl jx)
      by_cases jy : j = y.val
      · exact Or.inr (Or.inr jy)
      · exact Or.inl ⟨jc, jx, jy⟩
    · exact (hi.2.1 (congrArg Subtype.val (uniqueX ⟨i, hi.1⟩ ij.symm))).elim
    · exact (hi.2.2 (congrArg Subtype.val (uniqueY ⟨i, hi.1⟩ ij.symm))).elim
  obtain ⟨s, t, R, sub, sr, tr, st, conn, br, many⟩ := findThickRegion block c P (fun _ h => h.1) live
    (fun i h => floor i h.1) opposite xp yp boundP
  obtain ⟨W, fi, K, dec, z, size, rest⟩ := foldEvenCore G block c s.property t.property st R
    (fun _ h => (sub h).1) sr tr conn br (fun i h => floor i (sub h).1) many
  have cap := Set.ncard_le_ncard sub
  exact ⟨W, fi, K, dec, z, by omega, rest⟩

/-- A dyadic cycle in an auxiliary graph with an even-cycle lift into an
induced subgraph gives a dyadic cycle in the ambient graph. -/
theorem liftDyadicCycle {V W : Type} {G : SimpleGraph V} {K : SimpleGraph W} {C : Set V}
    (lift : ∀ {w : W} (q : K.Walk w w), q.IsCycle → Even q.length →
      ∃ (v : C) (r : (G.induce C).Walk v v), r.IsCycle ∧ r.length = q.length)
    (witness : ∃ (k : ℕ) (w : W) (q : K.Walk w w), 2 ≤ k ∧ q.IsCycle ∧ q.length = 2 ^ k) :
    ∃ (k : ℕ) (v : V) (p : G.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k := by
  obtain ⟨k, w, q, hk, hq, lq⟩ := witness
  obtain ⟨v, r, hr, lr⟩ := lift q hq (lq ▸ even_two.pow_of_ne_zero (by omega))
  let inc := (Embedding.induce (G := G) C).toHom
  exact ⟨k, v.val, r.map inc, hk, hr.map (f := inc) Subtype.val_injective, (r.length_map inc).trans (lr.trans lq)⟩

/-- Every proper side at an uncovered edge of a vertex-minimum biconnected
counterexample is nonbipartite. No paths on the opposite side or size cap
are needed. -/
theorem uncoveredBankNotBipartite {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (block : ∀ (z : V) (S : Set V), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, G.Adj u v)
    {a b : V} (ab : G.Adj a b) (C : Set V) (ne : C.Nonempty) (ca : a ∉ C) (cb : b ∉ C)
    (bound : ∀ i ∈ C, ∀ j, G.Adj i j → j ∈ C ∨ j = a ∨ j = b)
    (floor : ∀ i ∈ C, 3 ≤ G.degree i) (proper : C.ncard + 2 < Fintype.card V)
    (absent : ¬ ∃ (k : ℕ) (v : V) (p : G.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k)
    (uncov : ¬ ∃ (k : ℕ) (v : V) (p : G.Walk v v),
      1 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k + 1 ∧ s(a, b) ∈ p.edges)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      (∀ (z : W) (S : Set W), z ∈ S → (∃ u ∈ S, u ≠ z) → (∃ v, v ∉ S) →
        ∃ u ∈ S, u ≠ z ∧ ∃ v ∉ S, K.Adj u v) →
      ∃ (k : ℕ) (v : W) (p : K.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k) :
    ¬ (G.induce C).Colorable 2 := by
  intro bip
  obtain ⟨_, ⟨x, _, ux⟩, y, _, uy⟩ := bankTopologyUncovered G smaller absent block ab C ne ca cb bound floor proper uncov
  obtain ⟨j, p, hj, hp, lp, inside⟩ := allBankDetour G block ab C ne ca cb bound (fun i => floor i i.property)
    proper absent uncov smaller
  have power : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  have even : Even (2 ^ j : ℕ) := even_two.pow_of_ne_zero (by omega)
  have odd : ¬ Even p.length := by simpa only [lp, Nat.even_add_one, not_not] using even
  obtain ⟨W, fi, K, dec, _, size, low, bk, _, _, _, lift⟩ := oddBankCore G block C ux uy bip bound floor p hp
    (by omega) odd inside
  exact absent (liftDyadicCycle lift (smaller W K (by omega) low bk))

/-- In a finite regular graph an independent set occupying at least half the
vertices gives a bipartition. Each edge at the independent side crosses the
cut. An edge inside its complement would make the cut degree sum strictly
smaller on the independent side than the capacity of the complement. -/
theorem regularColorableOfLargeIndependent {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (reg : ∀ v, G.degree v = d) (A : Finset V)
    (ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (size : Fintype.card V ≤ 2 * A.card) :
    G.Colorable 2 := by
  classical
  let B := Aᶜ
  let H := G.between (A : Set V) (B : Set V)
  have sub : H ≤ G := between_le
  have hA (u : V) (hu : u ∈ A) : H.degree u = G.degree u := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp only [mem_neighborFinset]
    exact ⟨fun e => sub e, fun e => ⟨e, .inl ⟨hu, Finset.mem_compl.mpr (fun hv => ind u hu v hv e)⟩⟩⟩
  have bip : H.IsBipartiteWith (A : Set V) (B : Set V) :=
    between_isBipartiteWith (Set.disjoint_left.mpr (fun _ ha hb => (Finset.mem_compl.mp hb) ha))
  have balance := isBipartiteWith_sum_degrees_eq (s := A) (t := B) bip
  have total : (∑ u ∈ A, H.degree u) = A.card * d := by
    rw [Finset.sum_congr rfl (fun i hi => (hA i hi).trans (reg i))]
    simp
  have cards : B.card ≤ A.card := by
    have count := Finset.card_compl_add_card A
    change Aᶜ.card ≤ A.card
    omega
  have indB (u : V) (hu : u ∈ B) (v : V) (hv : v ∈ B) (edge : G.Adj u v) : False := by
    have miss : ¬ H.Adj u v := by
      rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
      · exact (Finset.mem_compl.mp hu) h
      · exact (Finset.mem_compl.mp hv) h
    have loss : H.degree u < G.degree u := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      apply Finset.card_lt_card
      refine ⟨fun i hi => (G.mem_neighborFinset ..).mpr (sub ((H.mem_neighborFinset ..).mp hi)), ?_⟩
      exact fun h => miss ((H.mem_neighborFinset ..).mp (h ((G.mem_neighborFinset ..).mpr edge)))
    have less := Finset.sum_lt_sum (s := B) (fun i _ => (show H.degree i ≤ G.degree i from H.degree_le_of_le sub))
      ⟨u, hu, loss⟩
    have sumG : (∑ u ∈ B, G.degree u) = B.card * d := by simp [reg]
    rw [sumG, ← balance, total] at less
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right d cards)) less
  refine ⟨Coloring.mk (fun u => if u ∈ A then (0 : Fin 2) else 1) ?_⟩
  intro u v e
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · exact (ind u hu v hv e).elim
  · simp [hu, hv]
  · simp [hu, hv]
  · exact (indB u (Finset.mem_compl.mpr hu) v (Finset.mem_compl.mpr hv) e).elim

/-- A finite nonbipartite regular graph that becomes bipartite on deleting
one vertex has odd order and even degree. In particular, such a graph cannot
be cubic. No connectivity assumption is needed. -/
theorem regularPuncturedParity {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (puncture : (G.induce {i | i ≠ z}).Colorable 2) (bad : ¬ G.Colorable 2)
    {d : ℕ} (reg : ∀ v, G.degree v = d) : Odd (Fintype.card V) ∧ Even d := by
  classical
  let D := {i : V | i ≠ z}
  let χ := (G.induce D).recolorOfEquiv finTwoEquiv puncture.some
  let L := Finset.univ.filter (fun i : D => χ i = false)
  let e : D ↪ V := Function.Embedding.subtype _
  have bound (T : Finset D) (color : Bool) (mono : ∀ i ∈ T, χ i = color) :
      2 * T.card < Fintype.card V := by
    by_contra! big
    apply bad
    apply regularColorableOfLargeIndependent G reg (T.map e) _ (by simpa using big)
    rintro u hu v hv uv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
    exact (χ.valid (show (G.induce D).Adj i j from uv)) ((mono i hi).trans (mono j hj).symm)
  have left := bound L false (by simp [L])
  have right := bound Lᶜ true (by
    intro u hu
    have nf : χ u ≠ false := fun h => (Finset.mem_compl.mp hu) (by simp [L, h])
    simpa only [Bool.not_eq_false] using nf)
  have total := Finset.card_compl_add_card L
  have cardD : Fintype.card D = Fintype.card V - 1 := by
    exact (Fintype.card_subtype_compl (fun i : V => i = z)).trans (by rw [Fintype.card_subtype_eq])
  have order : Odd (Fintype.card V) := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨n, hn⟩
    omega
  have hand := G.sum_degrees_eq_twice_card_edges
  have even : Even (Fintype.card V * d) := ⟨G.edgeFinset.card, by simpa [reg, two_mul] using hand⟩
  exact ⟨order, (Nat.even_mul.mp even).resolve_left (Nat.not_even_iff_odd.mpr order)⟩

/-- A single edge joining equally colored vertices of its bicolored deletion
belongs to no even simple cycle. The ambient graph can be infinite. -/
theorem evenCycleAvoidsSameColorEdge {V : Type*} {K : SimpleGraph V} {z t : V}
    (color : (K.deleteEdges {s(z, t)}).Coloring Bool) (same : color z = color t)
    {w : V} (p : K.Walk w w) (hp : p.IsCycle) (even : Even p.length) : s(z, t) ∉ p.edges := by
  intro used
  obtain ⟨r, _, len, avoid⟩ := deleteCycleEdge p hp used
  let q := r.toDeleteEdge (s(z, t)) avoid
  have parity := (color.even_length_iff_congr q).mpr (Bool.eq_iff_iff.mp same)
  have lq : q.length = r.length := Walk.length_transfer ..
  rw [lq] at parity
  rw [← len, Nat.even_add_one] at even
  exact even parity

/-- For every even length the monochromatic edge can be added or removed
without changing whether a cycle of that length exists. -/
theorem evenCycleLengthDeleteIff {V : Type*} (K : SimpleGraph V) {z t : V}
    (color : (K.deleteEdges {s(z, t)}).Coloring Bool) (same : color z = color t)
    {n : ℕ} (even : Even n) :
    (∃ (w : V) (p : K.Walk w w), p.IsCycle ∧ p.length = n) ↔
      ∃ (w : V) (q : (K.deleteEdges {s(z, t)}).Walk w w), q.IsCycle ∧ q.length = n := by
  constructor
  · rintro ⟨w, p, hp, len⟩
    have miss := evenCycleAvoidsSameColorEdge color same p hp (len ▸ even)
    exact ⟨w, p.toDeleteEdge _ miss, hp.transfer _, (Walk.length_transfer ..).trans len⟩
  · rintro ⟨w, q, hq, len⟩
    let inc : K.deleteEdges {s(z, t)} →g K := .ofLE (K.deleteEdges_le _)
    exact ⟨w, q.map inc, hq.map (f := inc) (fun _ _ h => h), (q.length_map inc).trans len⟩

/-- In a nonbipartite graph, if deleting a cubic vertex permits a bicoloring,
one can instead delete just one incident edge. Its ends get the same color
and every even simple cycle avoids that edge. -/
theorem cubicApexEdge {V : Type*} [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (z : V) (deg : K.degree z = 3) (puncture : (K.induce {i | i ≠ z}).Colorable 2)
    (bad : ¬ K.Colorable 2) :
    ∃ t, K.Adj z t ∧
      (∃ c : (K.deleteEdges {s(z, t)}).Coloring Bool, c z = c t) ∧
      ∀ (w : V) (p : K.Walk w w), p.IsCycle → Even p.length → s(z, t) ∉ p.edges := by
  classical
  let D := {i : V | i ≠ z}
  let χ := (K.induce D).recolorOfEquiv finTwoEquiv puncture.some
  let f (i : V) := if h : i ≠ z then χ ⟨i, h⟩ else false
  let N := K.neighborFinset z
  have size : N.card = 3 := deg
  obtain ⟨i, j, k, _, _, _, hs⟩ := Finset.card_eq_three.mp size
  have pick (a b t : V) (cover : N = {a, b, t}) (eq : f a = f b) :
      ∃ t ∈ N, ∃ m : Bool, ∀ u ∈ N, u ≠ t → f u = m := by
    refine ⟨t, by simp [cover], f b, ?_⟩
    intro u hu ut
    simp only [cover, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | h
    · exact eq
    · rfl
    · exact (ut h).elim
  obtain ⟨t, tn, m, major⟩ : ∃ t ∈ N, ∃ m : Bool, ∀ u ∈ N, u ≠ t → f u = m := by
    rcases (by decide : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c) (f i) (f j) (f k) with h | h | h
    · exact pick i j k hs h
    · exact pick i k j (by ext; simp [hs, or_comm]) h
    · exact pick j k i (by ext; simp [hs, or_left_comm, or_comm]) h
  have zt := (K.mem_neighborFinset z t).mp tn
  let J := K.deleteEdges {s(z, t)}
  let c (i : V) := if i = z then !m else f i
  have atZ {v : V} (edge : J.Adj z v) : c z ≠ c v := by
    obtain ⟨e, keep⟩ := deleteEdges_adj.mp edge
    have vt : v ≠ t := fun h => keep (h ▸ Set.mem_singleton _)
    have eq := major v ((K.mem_neighborFinset ..).mpr e) vt
    simp [c, e.ne.symm, eq]
  have valid {u v : V} (edge : J.Adj u v) : c u ≠ c v := by
    by_cases uz : u = z
    · subst u
      exact atZ edge
    by_cases vz : v = z
    · subst v
      exact (atZ edge.symm).symm
    have real := (deleteEdges_adj.mp edge).1
    simpa only [c, if_neg uz, if_neg vz, f, dif_pos uz, dif_pos vz] using
      χ.valid (show (K.induce D).Adj ⟨u, uz⟩ ⟨v, vz⟩ from real)
  let color : J.Coloring Bool := Coloring.mk c valid
  have same : color z = color t := by
    change c z = c t
    by_contra diff
    apply bad
    refine ⟨K.recolorOfEquiv finTwoEquiv.symm (Coloring.mk c ?_)⟩
    intro u v uv
    by_cases eq : s(u, v) = s(z, t)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact diff
      · exact Ne.symm diff
    · exact valid (deleteEdges_adj.mpr ⟨uv, eq⟩)
  exact ⟨t, zt, ⟨color, same⟩, fun _ p hp even => evenCycleAvoidsSameColorEdge color same p hp even⟩

/-- Exact local effect on degrees of deleting one edge. -/
theorem singleEdgeDegrees {V : Type*} [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj]
    {z t : V} (zt : K.Adj z t) :
    let J := K.deleteEdges {s(z, t)}
    J.degree z + 1 = K.degree z ∧ J.degree t + 1 = K.degree t ∧
      ∀ v, v ≠ z → v ≠ t → J.degree v = K.degree v := by
  classical
  let J := K.deleteEdges {s(z, t)}
  have ends (a b : V) (ab : K.Adj a b) (key : s(a, b) = s(z, t)) :
      J.degree a + 1 = K.degree a := by
    have eq : J.neighborFinset a = (K.neighborFinset a).erase b := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_erase, J, deleteEdges_adj, Set.mem_singleton_iff, ← key]
      simp [ab.ne, and_comm]
    change (J.neighborFinset a).card + 1 = (K.neighborFinset a).card
    rw [eq, Finset.card_erase_add_one ((K.mem_neighborFinset ..).mpr ab)]
  refine ⟨ends z t zt rfl, ends t z zt.symm Sym2.eq_swap, ?_⟩
  intro v vz vt
  change (J.neighborFinset v).card = (K.neighborFinset v).card
  congr 1
  ext u
  simp [J, deleteEdges_adj, vz, vt]

namespace SmallCycles

open Finset
open OMA.R_Erdos64_erdos_64_R3_H1_R2 (joinTerminalPaths)

/-- Below half the girth a vertex in a positive distance layer has exactly one
neighbor in the preceding layer. -/
theorem uniquePredecessor {V : Type*} {G : SimpleGraph V} {x v : V}
    (reach : G.Reachable x v) {i : ℕ} (dist : G.dist x v = i + 1)
    (short : ∀ (w : V) (p : G.Walk w w), p.IsCycle → 2 * (i + 1) < p.length) :
    ∃! u, G.Adj v u ∧ G.dist x u = i := by
  obtain ⟨p, lp⟩ := reach.exists_walk_length_eq_dist
  have pos : ¬ p.Nil := by intro h; have := h.length_eq_zero; omega
  have edge := p.adj_penultimate pos
  have prev : G.dist x p.penultimate = i := by
    have len := G.dist_le p.dropLast
    have low := edge.reachable.dist_triangle_right x
    rw [dist_eq_one_iff_adj.mpr edge] at low
    rw [Walk.length_dropLast] at len
    omega
  refine ⟨p.penultimate, ⟨edge.symm, prev⟩, ?_⟩
  rintro u ⟨vu, du⟩
  obtain ⟨q, lq⟩ := (reach.trans vu.reachable).exists_walk_length_eq_dist
  let r := q.concat vu.symm
  have lr : r.length = G.dist x v := by simp [r, lq, du, dist]
  have eq : r = p := by
    by_contra ne
    obtain ⟨w, _, _, c, hc, le⟩ := (r.isPath_of_length_eq_dist lr).exists_isCycle_length_le_add_of_ne
      (p.isPath_of_length_eq_dist lp) ne
    have := short w c hc
    omega
  simpa [r, Walk.penultimate_concat] using congrArg Walk.penultimate eq

/-- Distance parity is determined by the colors in a connected component. -/
theorem evenDistIff {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    {x y : V} (r : G.Reachable x y) : Even (G.dist x y) ↔ c x = c y := by
  obtain ⟨p, lp⟩ := r.exists_walk_length_eq_dist
  rw [← lp, c.even_length_iff_congr p]
  exact Bool.eq_iff_iff.symm

/-- An edge in a two-colored graph joins consecutive distance layers. -/
theorem adjacentLevels {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    {x u v : V} (r : G.Reachable x u) (e : G.Adj u v) :
    G.dist x v = G.dist x u + 1 ∨ G.dist x u = G.dist x v + 1 := by
  have diff : G.dist x v ≠ G.dist x u := by
    intro eq
    have parity := (evenDistIff c r).symm.trans (eq ▸ evenDistIff c (r.trans e.reachable))
    have bad := c.valid e
    cases h : c x <;> cases hu : c u <;> cases hv : c v <;> simp_all
  rcases e.diff_dist_adj (u := x) with h | h | h <;> omega

/-- Count edges between consecutive spheres twice. Each vertex in the outer
sphere has one predecessor and each vertex of the inner sphere has one edge
pointing back towards the root. -/
theorem sphereRecurrence {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) (x : V) (i : ℕ) (pos : 1 ≤ i)
    (short : ∀ w (p : G.Walk w w), p.IsCycle → 2 * (i + 1) < p.length) :
    let S := fun n => univ.filter (fun u => G.dist x u = n)
    (S (i + 1)).card + (S i).card = ∑ u ∈ S i, G.degree u := by
  classical
  let S := fun n => univ.filter (fun u => G.dist x u = n)
  change (S (i + 1)).card + (S i).card = _
  have mem {n u} : u ∈ S n ↔ G.dist x u = n := by simp [S]
  have inward (j : ℕ) (bound : j ≤ i) (v : V) (hv : v ∈ S (j + 1)) :
      ((S j).filter (G.Adj v)).card = 1 := by
    obtain ⟨a, ha, unique⟩ := uniquePredecessor (conn x v) (mem.mp hv)
      (fun w p hp => by have := short w p hp; omega)
    apply card_eq_one.mpr
    refine ⟨a, ?_⟩
    ext b
    simpa [mem] using (show (G.dist x b = j ∧ G.Adj v b) ↔ b = a from
      ⟨fun ⟨d,e⟩ => unique b ⟨e,d⟩, fun eq => eq ▸ ⟨ha.2,ha.1⟩⟩)
  have outward (u : V) (hu : u ∈ S i) :
      ((S (i + 1)).filter (G.Adj u)).card + 1 = G.degree u := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have part : ((S (j + 1 + 1)).filter (G.Adj u)) ∪ ((S j).filter (G.Adj u)) = G.neighborFinset u := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, mem, mem_neighborFinset]
      constructor
      · tauto
      · intro e
        have alt := adjacentLevels c (conn x u) e
        have := mem.mp hu
        rcases alt with d | d
        · exact Or.inl ⟨by omega, e⟩
        · exact Or.inr ⟨by omega, e⟩
    have disj : Disjoint ((S (j + 1 + 1)).filter (G.Adj u)) ((S j).filter (G.Adj u)) := by
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      have h := mem.mp (Finset.mem_filter.mp hv).1
      have h' := mem.mp (Finset.mem_filter.mp hv').1
      omega
    have eq := Finset.card_union_of_disjoint disj
    rw [part, card_neighborFinset_eq_degree, inward j (by omega) u hu] at eq
    exact eq.symm
  have cross := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S i) (t := S (i + 1)) G.Adj
  change (∑ u ∈ S i, ((S (i + 1)).filter (G.Adj u)).card) =
    ∑ v ∈ S (i + 1), ((S i).filter (fun u => G.Adj u v)).card at cross
  have single (v : V) (hv : v ∈ S (i + 1)) : ((S i).filter (fun u => G.Adj u v)).card = 1 := by
    simpa only [G.adj_comm v] using inward i le_rfl v hv
  rw [Finset.sum_congr rfl (fun v hv => single v hv)] at cross
  simp at cross
  rw [← Finset.sum_congr rfl (fun u hu => outward u hu), Finset.sum_add_distrib, cross]
  simp

/-- Two candidate predecessors of the same vertex coincide below half the girth. -/
theorem sameFirst {V : Type*} {G : SimpleGraph V} (conn : G.Connected)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    {x a b z : V} (xa : G.Adj x a) (xb : G.Adj x b) {i : ℕ} (hi : i ≤ 3)
    (dx : G.dist x z = i + 1) (da : G.dist a z = i) (db : G.dist b z = i) : a = b := by
  obtain ⟨v, _, uniq⟩ := uniquePredecessor (conn z x) ((G.dist_comm (u := z) (v := x)).trans dx)
    (fun v p hp => by have := short v p hp; omega)
  exact (uniq a ⟨xa, (G.dist_comm (u := z) (v := a)).trans da⟩).trans
    (uniq b ⟨xb, (G.dist_comm (u := z) (v := b)).trans db⟩).symm

/-- A short geodesic starting from `u` through `a` points away from any other
neighbor `h` of `u`. A shortcut through `h` would give two first steps. -/
theorem coneDistance {V : Type*} {G : SimpleGraph V} (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) {h u a z : V}
    (hu : G.Adj h u) (ua : G.Adj u a) (ah : a ≠ h) {i : ℕ} (hi : i ≤ 3)
    (du : G.dist u z = i + 1) (da : G.dist a z = i) : G.dist h z = i + 2 := by
  have alt := adjacentLevels c (conn z u) hu.symm
  rw [G.dist_comm (u := z) (v := u), G.dist_comm (u := z) (v := h)] at alt
  rcases alt with e | e
  · omega
  · exact (ah (sameFirst conn short ua hu.symm hi du da (by omega))).elim

/-- In a geodesic branch the number of vertices at least doubles at a forward
step if all parents have degree at least three and shortest paths stay unique. -/
theorem branchGrowth {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) {u a : V} (ua : G.Adj u a) (i : ℕ) (hi : i ≤ 2)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) :
    let T := fun j => univ.filter (fun z => G.dist u z = j + 1 ∧ G.dist a z = j)
    (∀ z ∈ T i, 3 ≤ G.degree z) → 2 * (T i).card ≤ (T (i + 1)).card := by
  classical
  let T := fun j => univ.filter (fun z => G.dist u z = j + 1 ∧ G.dist a z = j)
  change (∀ z ∈ T i, 3 ≤ G.degree z) → 2 * (T i).card ≤ (T (i + 1)).card
  intro floor
  have mem {j z} : z ∈ T j ↔ G.dist u z = j + 1 ∧ G.dist a z = j := by simp [T]
  have forward (z : V) (hz : z ∈ T i) : 2 ≤ ((T (i + 1)).filter (G.Adj z)).card := by
    obtain ⟨du, da⟩ := mem.mp hz
    obtain ⟨b, hb, uniq⟩ := uniquePredecessor (conn u z) du
      (fun v p hp => by have := short v p hp; omega)
    have incl : (G.neighborFinset z).erase b ⊆ (T (i + 1)).filter (G.Adj z) := by
      intro w hw
      obtain ⟨ne, e⟩ := Finset.mem_erase.mp hw
      have zw := (G.mem_neighborFinset z w).mp e
      have diff := adjacentLevels c (conn u z) zw
      have up : G.dist u w = i + 2 := by
        by_contra fail
        exact ne (uniq w ⟨zw, by omega⟩)
      have delta := adjacentLevels c (conn a z) zw
      have ref := adjacentLevels c (conn w u) ua
      rw [G.dist_comm (u := w) (v := u), G.dist_comm (u := w) (v := a)] at ref
      exact mem_filter.mpr ⟨mem.mpr ⟨up, by omega⟩, zw⟩
    have low := Finset.pred_card_le_card_erase (s := G.neighborFinset z) (a := b)
    rw [card_neighborFinset_eq_degree] at low
    have := card_le_card incl
    have := floor z hz
    omega
  have backward (w : V) (hw : w ∈ T (i + 1)) :
      ((T i).filter (fun z => G.Adj z w)).card ≤ 1 := by
    obtain ⟨b, _, uniq⟩ := uniquePredecessor (conn u w) (mem.mp hw).1
      (fun v p hp => by have := short v p hp; omega)
    apply card_le_one.mpr
    intro z hz z' hz'
    obtain ⟨zT, e⟩ := mem_filter.mp hz
    obtain ⟨zT', e'⟩ := mem_filter.mp hz'
    exact (uniq z ⟨e.symm, (mem.mp zT).1⟩).trans (uniq z' ⟨e'.symm, (mem.mp zT').1⟩).symm
  have left := Finset.sum_le_sum (s := T i) forward
  have right := Finset.sum_le_sum (s := T (i + 1)) backward
  have cross := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := T i) (t := T (i + 1)) G.Adj
  change (∑ z ∈ T i, ((T (i + 1)).filter (G.Adj z)).card) =
    ∑ w ∈ T (i + 1), ((T i).filter (fun z => G.Adj z w)).card at cross
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at left right
  omega

/-- Below an ordinary neighbor of the high vertex, each specified forward
branch supplies at least eight distinct endpoints in the fifth layer. -/
theorem eightLeavesInBranch {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) {h u a : V} (hu : G.Adj h u)
    (ua : G.Adj u a) (ah : a ≠ h)
    (clean : ∀ z, G.dist u z ≤ 3 → G.dist h z = G.dist u z + 1 → 3 ≤ G.degree z)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) :
    8 ≤ (univ.filter (fun z => G.dist u z = 4 ∧ G.dist a z = 3)).card := by
  classical
  let T := fun j => univ.filter (fun z => G.dist u z = j + 1 ∧ G.dist a z = j)
  have grow (i : ℕ) (hi : i ≤ 2) : 2 * (T i).card ≤ (T (i + 1)).card := by
    apply branchGrowth G conn c ua i hi short
    intro z hz
    obtain ⟨du, da⟩ := (mem_filter.mp hz).2
    have depth := coneDistance conn c short hu ua ah (by omega) du da
    exact clean z (by omega) (by omega)
  have base : 1 ≤ (T 0).card := Finset.card_pos.mpr ⟨a, by simp [T, ua]⟩
  have g0 := grow 0 (by decide)
  have g1 := grow 1 (by decide)
  have g2 := grow 2 (by decide)
  change 2 * (T 0).card ≤ (T 1).card at g0
  change 2 * (T 1).card ≤ (T 2).card at g1
  change 2 * (T 2).card ≤ (T 3).card at g2
  change 8 ≤ (T 3).card
  omega

/-- Two degree exceptions spoil at most two directions at the root. Geodesics
of lengths at most four choose a unique first edge. -/
theorem twoCleanBranches {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) {h s t : V} (high : 4 ≤ G.degree h)
    (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) :
    let clean := fun u => ∀ z, G.dist u z ≤ 3 → G.dist h z = G.dist u z + 1 → 3 ≤ G.degree z
    ∃ u v, G.Adj h u ∧ G.Adj h v ∧ u ≠ v ∧ clean u ∧ clean v := by
  classical
  let spoiled := fun z u => G.Adj h u ∧ G.dist u z ≤ 3 ∧ G.dist h z = G.dist u z + 1
  have mark (z : V) : ∃ b, ∀ u, spoiled z u → u = b := by
    by_cases existsBranch : ∃ b, spoiled z b
    · obtain ⟨b, hb, small, db⟩ := existsBranch
      refine ⟨b, ?_⟩
      rintro u ⟨hu, _, du⟩
      exact sameFirst conn short hu hb small db (by omega) rfl
    · exact ⟨h, fun u hu => (existsBranch ⟨u, hu⟩).elim⟩
  obtain ⟨b, first⟩ := mark s
  obtain ⟨d, second⟩ := mark t
  let N := ((G.neighborFinset h).erase b).erase d
  have enough : 1 < N.card := by
    have l := pred_card_le_card_erase (s := G.neighborFinset h) (a := b)
    have r := pred_card_le_card_erase (s := (G.neighborFinset h).erase b) (a := d)
    rw [card_neighborFinset_eq_degree] at l
    dsimp [N]; omega
  obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp enough
  have info (x : V) (hx : x ∈ N) : G.Adj h x ∧ ∀ z, G.dist x z ≤ 3 →
      G.dist h z = G.dist x z + 1 → 3 ≤ G.degree z := by
    simp only [N, mem_erase, mem_neighborFinset] at hx
    refine ⟨hx.2.2, ?_⟩
    intro z small len
    apply rest z
    · rintro rfl; exact hx.2.1 (first x ⟨hx.2.2, small, len⟩)
    · rintro rfl; exact hx.1 (second x ⟨hx.2.2, small, len⟩)
  exact ⟨u, v, (info u hu).1, (info v hv).1, uv, (info u hu).2, (info v hv).2⟩

/-- The distance-sensitive defect costs of the first five spheres are 7, 3, 1
at distances 1, 2, 3. Vertices at distance at least four have no cost here. -/
theorem weightedSphereBudget {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) (h s t : V) (floor : ∀ v, 2 ≤ G.degree v)
    (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) :
    let loss := fun z => if G.degree z = 2 then
      (if G.dist h z = 1 then 7 else if G.dist h z = 2 then 3 else if G.dist h z = 3 then 1 else 0) else 0
    1 + 15 * G.degree h + (univ.filter (fun z => G.dist h z = 5)).card ≤
      Fintype.card V + loss s + loss t := by
  classical
  let S := fun i => univ.filter (fun z => G.dist h z = i)
  let flag := fun i z => if G.degree z = 2 ∧ G.dist h z = i then 1 else 0
  let loss := fun z => if G.degree z = 2 then
      (if G.dist h z = 1 then 7 else if G.dist h z = 2 then 3 else if G.dist h z = 3 then 1 else 0) else 0
  change 1 + 15 * G.degree h + (S 5).card ≤ Fintype.card V + loss s + loss t
  have cost (z : V) : 7 * flag 1 z + 3 * flag 2 z + flag 3 z = loss z := by
    dsimp only [flag, loss]; split_ifs <;> omega
  have d0 : 1 ≤ (S 0).card := card_pos.mpr ⟨h, by simp [S]⟩
  have one : S 1 = G.neighborFinset h := by ext z; simp [S]
  have d1 : (S 1).card = G.degree h := by rw [one, card_neighborFinset_eq_degree]
  have recur (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) :
      2 * (S i).card ≤ (S (i + 1)).card + flag i s + flag i t := by
    have count := sphereRecurrence G conn c h i lo (fun v p hp => by have := short v p hp; omega)
    change (S (i + 1)).card + (S i).card = ∑ z ∈ S i, G.degree z at count
    let credit := fun (w z : V) => if w = z then (if G.degree z = 2 then 1 else 0) else 0
    have adjusted (w : V) : 3 ≤ G.degree w + credit w s + credit w t := by
      by_cases dw : G.degree w = 2
      · have whereIs : w = s ∨ w = t := by by_contra! a; have := rest w a.1 a.2; omega
        rcases whereIs with rfl | rfl <;> simp [credit, dw]
      · have := floor w; omega
    have charges (z : V) : (∑ w ∈ S i, credit w z) = flag i z := by
      simp only [credit, sum_ite_eq', flag]; by_cases d : G.degree z = 2 <;> simp [d, S]
    have sumAdj := Finset.sum_le_sum (s := S i) (fun w _ => adjusted w)
    simp only [sum_const, smul_eq_mul, sum_add_distrib, charges] at sumAdj
    omega
  have a := recur 1 (by decide) (by decide)
  have b := recur 2 (by decide) (by decide)
  have d := recur 3 (by decide) (by decide)
  change 2 * (S 1).card ≤ (S 2).card + _ + _ at a
  change 2 * (S 2).card ≤ (S 3).card + _ + _ at b
  change 2 * (S 3).card ≤ (S 4).card + _ + _ at d
  have total := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset V) (range 6) (G.dist h)
  change (∑ i ∈ range 6, (S i).card) = _ at total
  have bound := total.trans_le (Finset.card_le_univ _)
  simp only [sum_range_succ, sum_range_zero, zero_add] at bound
  have l := cost s
  have r := cost t
  omega

/-- Every vertex of a shortest walk splits its length additively. -/
private theorem intervalOfMem {V : Type*} {G : SimpleGraph V} (conn : G.Connected)
    {a b : V} (p : G.Walk a b) (lp : p.length = G.dist a b) {w : V} (mem : w ∈ p.support) :
    G.dist a w + G.dist w b = G.dist a b := by
  obtain ⟨q, r, eq⟩ := p.mem_support_iff_exists_append.mp mem
  have t : G.dist a b ≤ G.dist a w + G.dist w b := conn.dist_triangle
  have l := G.dist_le q
  have m := G.dist_le r
  rw [eq, Walk.length_append] at lp
  omega

/-- A shortest arm into the fifth layer, with metric labels at every vertex.
The labels distinguish different first steps and different root branches. -/
private theorem branchArm {V : Type*} {G : SimpleGraph V} (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) {h u a z : V}
    (hu : G.Adj h u) (ua : G.Adj u a) (ah : a ≠ h) (du : G.dist u z = 4) (da : G.dist a z = 3) :
    ∃ p : G.Walk u z, p.IsPath ∧ p.length = 4 ∧ ∀ w ∈ p.support,
      G.dist u w ≤ 4 ∧ G.dist h w = G.dist u w + 1 ∧
      (w = z ∨ G.dist u w ≤ 3) ∧ (w = u ∨ G.dist u w = G.dist a w + 1) := by
  obtain ⟨q, lq⟩ := conn.exists_walk_length_eq_dist a z
  let p := Walk.cons ua q
  have lp : p.length = G.dist u z := by simp [p, lq, da, du]
  refine ⟨p, p.isPath_of_length_eq_dist lp, lp.trans du, ?_⟩
  intro w hw
  have both := intervalOfMem conn p lp hw
  have bound : G.dist u w ≤ 4 := by omega
  have tip : w = z ∨ G.dist u w ≤ 3 := by
    by_cases eq : w = z
    · exact .inl eq
    · have := (conn w z).pos_dist_of_ne eq
      exact .inr (by omega)
  by_cases eq : w = u
  · subst w
    exact ⟨bound, by simp [dist_eq_one_iff_adj.mpr hu], tip, .inl rfl⟩
  have tail : w ∈ q.support := by simpa [p, eq] using hw
  have sub := intervalOfMem conn q lq tail
  have forward : G.dist u w = G.dist a w + 1 := by omega
  have deep : G.dist h w = G.dist a w + 2 :=
    coneDistance conn c short hu ua ah (by omega) forward rfl
  exact ⟨bound, by omega, tip, .inr forward⟩

/-- Two paths meeting only at their initial vertex concatenate in reverse/forward
order to a path between their endpoints. -/
private theorem forkPath {V : Type*} {G : SimpleGraph V} {u z w : V}
    (p : G.Walk u z) (q : G.Walk u w) (hp : p.IsPath) (hq : q.IsPath)
    (meet : ∀ y ∈ p.support, y ∈ q.support → y = u) : (p.reverse.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.reverse.support_nodup, hq.support_nodup.tail, ?_⟩
  intro v hv hv'
  have pMem : v ∈ p.support := by simpa using hv
  have qMem : v ∈ q.support := by rw [← q.cons_tail_support]; exact List.mem_cons_of_mem _ hv'
  have clean := hq.support_nodup
  rw [← q.cons_tail_support, List.nodup_cons] at clean
  exact clean.1 ((meet v pMem qMem) ▸ hv')

/-- Two leaves reached through different first steps give an eight-edge path.
Every interior vertex lies exclusively in the branch through `u`. -/
private theorem eightAcross {V : Type*} {G : SimpleGraph V} (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) {h u a b z w : V}
    (hu : G.Adj h u) (ua : G.Adj u a) (ub : G.Adj u b) (ah : a ≠ h) (bh : b ≠ h) (ab : a ≠ b)
    (az : G.dist u z = 4 ∧ G.dist a z = 3) (bw : G.dist u w = 4 ∧ G.dist b w = 3) :
    ∃ p : G.Walk z w, p.IsPath ∧ p.length = 8 ∧ ∀ y ∈ p.support, y ≠ z → y ≠ w →
      G.dist h y = G.dist u y + 1 ∧ G.dist u y ≤ 3 := by
  obtain ⟨p, hp, lp, geomP⟩ := branchArm conn c short hu ua ah az.1 az.2
  obtain ⟨q, hq, lq, geomQ⟩ := branchArm conn c short hu ub bh bw.1 bw.2
  have meet (y : V) (yp : y ∈ p.support) (yq : y ∈ q.support) : y = u := by
    by_contra ne
    obtain ⟨bound, _, _, left⟩ := geomP y yp
    have l := left.resolve_left ne
    have r := (geomQ y yq).2.2.2.resolve_left ne
    exact ab (sameFirst conn short ua ub (by omega) l rfl (by omega))
  refine ⟨p.reverse.append q, forkPath p q hp hq meet, by simp [lp, lq], ?_⟩
  intro y hy nz nw
  rcases (Walk.mem_support_append_iff ..).mp hy with yp | yq
  · obtain ⟨_, deep, tip, _⟩ := geomP y (by simpa using yp)
    exact ⟨deep, tip.resolve_left nz⟩
  · obtain ⟨_, deep, tip, _⟩ := geomQ y yq
    exact ⟨deep, tip.resolve_left nw⟩

/-- Two common leaves in different subbranches of each of two neighbors of
`h` force a simple 16-cycle. The two eight-edge paths have disjoint interiors. -/
theorem crossingSixteen {V : Type*} {G : SimpleGraph V} (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) {h u v a b d e z w : V}
    (hu : G.Adj h u) (hv : G.Adj h v) (uv : u ≠ v)
    (ua : G.Adj u a) (ub : G.Adj u b) (ah : a ≠ h) (bh : b ≠ h) (ab : a ≠ b)
    (vd : G.Adj v d) (ve : G.Adj v e) (dh : d ≠ h) (eh : e ≠ h) (de : d ≠ e)
    (az : G.dist u z = 4 ∧ G.dist a z = 3) (bw : G.dist u w = 4 ∧ G.dist b w = 3)
    (dz : G.dist v z = 4 ∧ G.dist d z = 3) (ew : G.dist v w = 4 ∧ G.dist e w = 3) :
    ∃ q : G.Walk z z, q.IsCycle ∧ q.length = 16 := by
  obtain ⟨p, hp, lp, left⟩ := eightAcross conn c short hu ua ub ah bh ab az bw
  obtain ⟨q, hq, lq, right⟩ := eightAcross conn c short hv vd ve dh eh de dz ew
  have overlap (y : V) (yp : y ∈ p.support) (yq : y ∈ q.support) : y = z ∨ y = w := by
    by_contra! ne
    obtain ⟨deep, bound⟩ := left y yp ne.1 ne.2
    have alt := (right y yq ne.1 ne.2).1
    exact uv (sameFirst conn short hu hv bound deep rfl (by omega))
  obtain ⟨cycle, hc, lc⟩ := joinTerminalPaths p q hp hq overlap (by omega)
  exact ⟨cycle, hc, by omega⟩

/-- Two pairs of disjoint branches, each of size at least `k` in a pool of
fewer than `3 * k` points, admit two common points matching the branches. -/
theorem crossingBranches {V : Type*} {U A B C D : Finset V} {k : ℕ}
    (pool : U.card < 3 * k) (ai : A ⊆ U) (bi : B ⊆ U) (ci : C ⊆ U) (di : D ⊆ U)
    (ab : Disjoint A B) (cd : Disjoint C D)
    (a : k ≤ A.card) (b : k ≤ B.card) (c : k ≤ C.card) (d : k ≤ D.card) :
    ((∃ z ∈ A, z ∈ C) ∧ (∃ w ∈ B, w ∈ D)) ∨
    ((∃ z ∈ A, z ∈ D) ∧ (∃ w ∈ B, w ∈ C)) := by
  classical
  have hits (X Y Z : Finset V) (xi : X ⊆ U) (yi : Y ⊆ U) (zi : Z ⊆ U)
      (xy : Disjoint X Y) (cx : k ≤ X.card) (cy : k ≤ Y.card) (cz : k ≤ Z.card) :
      (∃ z ∈ Z, z ∈ X) ∨ (∃ z ∈ Z, z ∈ Y) := by
    by_contra! miss
    have disj : Disjoint (X ∪ Y) Z := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      rcases mem_union.mp hz with h | h
      · exact miss.1 z hz' h
      · exact miss.2 z hz' h
    have bound := card_le_card (Finset.union_subset (Finset.union_subset xi yi) zi)
    rw [card_union_of_disjoint disj, card_union_of_disjoint xy] at bound
    omega
  have ac := hits C D A ci di ai cd c d a
  have bc := hits C D B ci di bi cd c d b
  have ca := hits A B C ai bi ci ab a b c
  have da := hits A B D ai bi di ab a b d
  grind

/-- Below any vertex of degree at least four, a fifth layer of fewer than
24 vertices forces a 16-cycle even if the two exceptional vertices lie in
arbitrary parts or at arbitrary distances. -/
theorem sixteenOfSmallFifthSphere {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) {h s t : V} (hh : 4 ≤ G.degree h)
    (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    (pool : (univ.filter (fun z => G.dist h z = 5)).card < 24) :
    ∃ (z : V) (q : G.Walk z z), q.IsCycle ∧ q.length = 16 := by
  classical
  let U := univ.filter (fun z => G.dist h z = 5)
  let L := fun (u a : V) => univ.filter (fun z => G.dist u z = 4 ∧ G.dist a z = 3)
  change U.card < 24 at pool
  obtain ⟨u, v, hu, hv, uv, cleanU, cleanV⟩ := twoCleanBranches G conn hh rest short
  have branches (x : V) (hx : G.Adj h x)
      (clean : ∀ z, G.dist x z ≤ 3 → G.dist h z = G.dist x z + 1 → 3 ≤ G.degree z) :
      ∃ a b, G.Adj x a ∧ G.Adj x b ∧
      a ≠ h ∧ b ≠ h ∧ a ≠ b ∧ Disjoint (L x a) (L x b) ∧ L x a ⊆ U ∧ L x b ⊆ U ∧
      8 ≤ (L x a).card ∧ 8 ≤ (L x b).card := by
    have deg := clean x (by simp) (by simp [dist_eq_one_iff_adj.mpr hx])
    have two := pred_card_le_card_erase (s := G.neighborFinset x) (a := h)
    rw [card_neighborFinset_eq_degree] at two
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (by omega : 1 < ((G.neighborFinset x).erase h).card)
    simp only [mem_erase, mem_neighborFinset] at ha hb
    have within (f : V) (xf : G.Adj x f) (fh : f ≠ h) : L x f ⊆ U := by
      intro z hz
      obtain ⟨dx, df⟩ := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _, coneDistance conn c short hx xf fh (i := 3) (by decide) dx df⟩
    have sep : Disjoint (L x a) (L x b) := by
      apply Finset.disjoint_left.mpr
      intro z az bz
      obtain ⟨dx, da⟩ := (mem_filter.mp az).2
      have db := (mem_filter.mp bz).2.2
      exact ab (sameFirst conn short ha.2 hb.2 (i := 3) (by decide) dx da db)
    exact ⟨a, b, ha.2, hb.2, ha.1, hb.1, ab, sep, within a ha.2 ha.1, within b hb.2 hb.1,
      eightLeavesInBranch G conn c hx ha.2 ha.1 clean short, eightLeavesInBranch G conn c hx hb.2 hb.1 clean short⟩
  obtain ⟨a, b, ua, ub, ah, bh, ab, left, ai, bi, ca, cb⟩ := branches u hu cleanU
  obtain ⟨d, e, vd, ve, dh, eh, de, right, di, ei, dd, ee⟩ := branches v hv cleanV
  have mk {f g : V} (vf : G.Adj v f) (vg : G.Adj v g) (fh : f ≠ h) (gh : g ≠ h) (fg : f ≠ g)
      (m : (∃ z ∈ L u a, z ∈ L v f) ∧ (∃ w ∈ L u b, w ∈ L v g)) :
      ∃ (z : V) (q : G.Walk z z), q.IsCycle ∧ q.length = 16 := by
    obtain ⟨⟨z, az, fz⟩, ⟨w, bw, gw⟩⟩ := m
    exact ⟨z, crossingSixteen conn c short hu hv uv ua ub ah bh ab vf vg fh gh fg
      (mem_filter.mp az).2 (mem_filter.mp bw).2 (mem_filter.mp fz).2 (mem_filter.mp gw).2⟩
  exact (crossingBranches pool ai bi di ei left right ca cb dd ee).elim
    (mk vd ve dh eh de) (mk ve vd eh dh de.symm)

/-- Avoiding short cycles and 16 costs a full fifth layer of 24 vertices.
Each of at most two degree-two exceptions incurs a penalty of 7, 3, 1, 0
according to its distance from a high-degree vertex. -/
theorem orderBoundWithoutSixteen {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) {h s t : V} (high : 4 ≤ G.degree h)
    (floor : ∀ v, 2 ≤ G.degree v) (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    (absent : ∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ 16) :
    let loss := fun z => if G.degree z = 2 then
      (if G.dist h z = 1 then 7 else if G.dist h z = 2 then 3 else if G.dist h z = 3 then 1 else 0) else 0
    25 + 15 * G.degree h ≤ Fintype.card V + loss s + loss t := by
  classical
  have big : 24 ≤ (univ.filter (fun z => G.dist h z = 5)).card := by
    by_contra! small
    obtain ⟨v, p, hp, len⟩ := sixteenOfSmallFifthSphere G conn c high rest short small
    exact absent v p hp len
  have budget := weightedSphereBudget G conn c h s t floor rest short
  dsimp only at budget ⊢
  omega

/-- If the exceptions have the same color, at least one being genuinely of
degree two, the two bipartite degree sums rule out an otherwise cubic graph. -/
theorem surplusOfSameColorDefects {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring Bool) {s t : V} (st : s ≠ t) (same : c s = c t)
    (ds : G.degree s = 2) (dt : 2 ≤ G.degree t) (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v) :
    ∃ h, 4 ≤ G.degree h := by
  classical
  by_contra! low
  let A := univ.filter (fun v => c v = c s)
  let B := univ.filter (fun v => c v ≠ c s)
  have memA {v} : v ∈ A ↔ c v = c s := by simp [A]
  have memB {v} : v ∈ B ↔ c v ≠ c s := by simp [B]
  have bip : G.IsBipartiteWith (A : Set V) (B : Set V) := by
    refine ⟨Set.disjoint_left.mpr (fun v ha hb => memB.mp hb (memA.mp ha)), ?_⟩
    intro v w e
    change (v ∈ A ∧ w ∈ B) ∨ (v ∈ B ∧ w ∈ A)
    simp only [memA, memB]
    have valid := c.valid e
    revert valid
    cases c v <;> cases c w <;> cases c s <;> decide
  have reg (v : V) (vs : v ≠ s) (vt : v ≠ t) : G.degree v = 3 := by
    have := rest v vs vt; have := low v; omega
  have right : (∑ v ∈ B, G.degree v) = B.card * 3 := by
    apply sum_const_nat
    intro v hv
    have ne := memB.mp hv
    exact reg v (fun eq => ne (eq ▸ rfl)) (fun eq => ne (eq ▸ same.symm))
  have balanced := isBipartiteWith_sum_degrees_eq bip
  change (∑ v ∈ A, G.degree v) = ∑ v ∈ B, G.degree v at balanced
  have corr (v : V) : G.degree v + (if v = s then 1 else 0) + (if v = t then 3 - G.degree t else 0) = 3 := by
    by_cases vs : v = s
    · subst v; simp [st, ds]
    by_cases vt : v = t
    · subst v; have := low t; simp [vs]; omega
    · simp [vs, vt, reg v vs vt]
  have left := Finset.sum_congr (s₂ := A) rfl (fun v _ => corr v)
  have sa : s ∈ A := memA.mpr rfl
  have ta : t ∈ A := memA.mpr same.symm
  simp only [sum_add_distrib, sum_ite_eq', if_pos sa, if_pos ta, sum_const, smul_eq_mul] at left
  rw [balanced, right] at left
  have := low t
  omega

/-- For at most two degree-two defects in arbitrary positions, a degree-four
vertex forces one of the four cycle lengths through order 70. With only one
actual defect the same proof works through order 77. -/
theorem fourCycleLengths {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) {s t h : V} (high : 4 ≤ G.degree h)
    (floor : ∀ v, 2 ≤ G.degree v) (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v)
    (size : Fintype.card V ≤ 70 ∨ (Fintype.card V ≤ 77 ∧ 3 ≤ G.degree t)) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
      (p.length = 4 ∨ p.length = 6 ∨ p.length = 8 ∨ p.length = 16) := by
  classical
  by_contra! denied
  have short (v : V) (p : G.Walk v v) (hp : p.IsCycle) : 8 < p.length := by
    obtain ⟨l, even⟩ := (c.even_length_iff_congr p).mpr Iff.rfl
    have := hp.three_le_length
    have miss := denied v p hp
    omega
  have absent (v : V) (p : G.Walk v v) (hp : p.IsCycle) : p.length ≠ 16 := (denied v p hp).2.2.2
  have bound := orderBoundWithoutSixteen G conn c high floor rest short absent
  let loss (z : V) := if G.degree z = 2 then
      (if G.dist h z = 1 then 7 else if G.dist h z = 2 then 3 else if G.dist h z = 3 then 1 else 0) else 0
  change 25 + 15 * G.degree h ≤ Fintype.card V + loss s + loss t at bound
  have each (z : V) : loss z ≤ 7 := by dsimp only [loss]; split_ifs <;> decide
  have a := each s
  have b := each t
  rcases size with n | ⟨n, dt⟩
  · omega
  · have empty : loss t = 0 := if_neg (by omega)
    omega

/-- Restoring a nonisolated vertex to its connected puncture preserves connectivity. -/
private theorem connectedOfPuncture {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : V} (pos : 0 < G.degree s) (conn : (G.induce {v | v ≠ s}).Connected) : G.Connected := by
  obtain ⟨u, su⟩ := (G.degree_pos_iff_exists_adj s).mp pos
  apply (G.connected_iff_exists_forall_reachable).mpr
  refine ⟨u, fun v => ?_⟩
  by_cases eq : v = s
  · exact eq ▸ su.symm.reachable
  · exact (conn ⟨u, su.ne.symm⟩ ⟨v, eq⟩).map (Embedding.induce {v | v ≠ s}).toHom

/-- In the parent's punctured, same-color situation, every hexagon-free case
already has a 4-, 8-, or 16-cycle. The bound of 70 exceeds the required 64. -/
theorem puncturedFourLengths {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : V} (st : s ≠ t) (ds : G.degree s = 2) (dt : 2 ≤ G.degree t)
    (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v) (conn : (G.induce {v | v ≠ s}).Connected)
    (color : ∃ c : G.Coloring Bool, c s = c t)
    (size : Fintype.card V ≤ 70 ∨ (Fintype.card V ≤ 77 ∧ 3 ≤ G.degree t)) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
      (p.length = 4 ∨ p.length = 6 ∨ p.length = 8 ∨ p.length = 16) := by
  obtain ⟨c, same⟩ := color
  obtain ⟨h, high⟩ := surplusOfSameColorDefects G c st same ds dt rest
  have floor (v : V) : 2 ≤ G.degree v := by
    by_cases vs : v = s
    · exact vs ▸ ds.ge
    by_cases vt : v = t
    · exact vt ▸ dt
    exact (by decide : 2 ≤ 3).trans (rest v vs vt)
  exact fourCycleLengths G (connectedOfPuncture G (by omega) conn) c high floor rest size

/-- Two different common neighbors give a square by joining two two-edge paths. -/
private theorem uniqueCommonWithoutFour {V : Type*} {G : SimpleGraph V} (no4 : ¬ cycleGraph 4 ⊑ G)
    {a b x y : V} (ab : a ≠ b) (ax : G.Adj a x) (bx : G.Adj b x)
    (ay : G.Adj a y) (by' : G.Adj b y) : x = y := by
  by_contra ne
  let p := Walk.cons ax bx.symm.toWalk
  let q := Walk.cons ay by'.symm.toWalk
  have hp : p.IsPath := by simp [p, Adj.toWalk, ax.ne, ab, bx.ne.symm]
  have hq : q.IsPath := by simp [q, Adj.toWalk, ay.ne, ab, by'.ne.symm]
  obtain ⟨r, hr, len⟩ := joinTerminalPaths p q hp hq (by
    intro z l h
    simp only [p, q, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons] at l h
    grind) (by change 3 ≤ 2 + 2; decide)
  apply no4
  exact (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨a, r, hr, len⟩

/-- In a square-free bipartite graph every hexagon is induced. Each outside
vertex has at most one neighbor on it, with no uniform-degree assumption. -/
theorem markedHexagonFrame {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (no4 : ¬ cycleGraph 4 ⊑ G) (Q : V → Prop) (copy : Copy (cycleGraph 6) G)
    (mark : ∀ i, Q (copy i)) :
    ∃ f : cycleGraph 6 ↪g G, (∀ i, Q (f i)) ∧ ∀ y, y ∉ Set.range f →
      ∀ i j, G.Adj y (f i) → G.Adj y (f j) → i = j := by
  let f := copy.toEmbedding
  have lift {i j : Fin 6} (e : (cycleGraph 6).Adj i j) : G.Adj (f i) (f j) := copy.toHom.map_rel' e
  have parity {a b z : V} (az : G.Adj a z) (bz : G.Adj b z) : c a = c b := by
    have x := c.valid az
    have y := c.valid bz
    revert x y
    cases c a <;> cases c b <;> cases c z <;> decide
  have options : ∀ i j : Fin 6, i ≠ j → ¬(cycleGraph 6).Adj i j →
      (∃ k, (cycleGraph 6).Adj i k ∧ (cycleGraph 6).Adj j k) ∨
      ∃ k l, (cycleGraph 6).Adj i k ∧ (cycleGraph 6).Adj k l ∧ (cycleGraph 6).Adj l j ∧ i ≠ l ∧ k ≠ j := by decide
  have reflects {i j : Fin 6} (e : G.Adj (f i) (f j)) : (cycleGraph 6).Adj i j := by
    by_contra notEdge
    have ne : i ≠ j := fun eq => e.ne (congrArg f eq)
    rcases options i j ne notEdge with ⟨k, ik, jk⟩ | ⟨k, l, ik, kl, lj, il, kj⟩
    · exact c.valid e (parity (lift ik) (lift jk))
    · exact kj (f.injective (uniqueCommonWithoutFour no4 (fun eq => il (f.injective eq))
        (lift ik) (lift kl).symm e (lift lj)))
  let embedding : cycleGraph 6 ↪g G := ⟨f, ⟨reflects, lift⟩⟩
  refine ⟨embedding, mark, ?_⟩
  intro y outside i j yi yj
  change G.Adj y (f i) at yi
  change G.Adj y (f j) at yj
  by_contra ne
  have eqc := parity yi.symm yj.symm
  have noEdge : ¬ (cycleGraph 6).Adj i j := fun e => c.valid (lift e) eqc
  rcases options i j ne noEdge with ⟨k, ik, jk⟩ | ⟨k, l, ik, kl, lj, _, _⟩
  · apply outside
    exact ⟨k, uniqueCommonWithoutFour no4 (fun eq => ne (f.injective eq)) (lift ik) (lift jk) yi.symm yj.symm⟩
  · exact c.valid (lift lj) ((parity (lift ik) (lift kl).symm).symm.trans eqc)

/-- Unmarked specialization of the induced-frame theorem. -/
theorem cleanHexagonFrame {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (no4 : ¬ cycleGraph 4 ⊑ G) (hex : cycleGraph 6 ⊑ G) :
    ∃ f : cycleGraph 6 ↪g G, ∀ y, y ∉ Set.range f →
      ∀ i j, G.Adj y (f i) → G.Adj y (f j) → i = j := by
  obtain ⟨copy⟩ := hex
  obtain ⟨f, _, attached⟩ := markedHexagonFrame c no4 (fun _ => True) copy (fun _ => trivial)
  exact ⟨f, attached⟩

/-- Once 4, 8 and 16 are absent on at most 64 vertices, the only admissible
powers of two are 32 and 64. This also verifies the converse interpretation
of the residual conclusion. -/
theorem dyadicIffLargePair {V : Type*} [Fintype V] (G : SimpleGraph V) (cap : Fintype.card V ≤ 64)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G) :
    (∃ (k : ℕ) (v : V) (p : G.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k) ↔
    cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G := by
  constructor
  · rintro ⟨k, v, p, hk, hp, lp⟩
    have cp : cycleGraph (2 ^ k) ⊑ G :=
      (cycleGraph_isContained_iff (by have := hp.three_le_length; omega)).mpr ⟨v, p, hp, lp⟩
    have card : 2 ^ k ≤ Fintype.card V := by
      obtain ⟨f⟩ := cp
      simpa using Fintype.card_le_of_injective _ f.injective
    have top : k ≤ 6 := by
      by_contra! big
      have large := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ k by omega)
      change 128 ≤ 2 ^ k at large
      omega
    have casesK : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases casesK with rfl | rfl | rfl | rfl | rfl
    · exact (no4 cp).elim
    · exact (no8 cp).elim
    · exact (no16 cp).elim
    · exact .inl cp
    · exact .inr cp
  · rintro (a | b)
    · obtain ⟨v, p, hp, lp⟩ := (cycleGraph_isContained_iff (by decide : 2 < 32)).mp a
      exact ⟨5, v, p, by decide, hp, lp⟩
    · obtain ⟨v, p, hp, lp⟩ := (cycleGraph_isContained_iff (by decide : 2 < 64)).mp b
      exact ⟨6, v, p, by decide, hp, lp⟩

/-- The cubic-apex residual needs only the square-, octagon- and 16-cycle-free
case with a clean induced hexagon. -/
theorem reduceToHexagon {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s t : V} (cap : Fintype.card V ≤ 64) (st : s ≠ t) (ds : G.degree s = 2) (dt : 2 ≤ G.degree t)
    (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ G.degree v) (conn : (G.induce {v | v ≠ s}).Connected)
    (color : ∃ c : G.Coloring Bool, c s = c t)
    (hard : (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) →
      (∃ f : cycleGraph 6 ↪g G, ∀ y, y ∉ Set.range f → ∀ i j, G.Adj y (f i) → G.Adj y (f j) → i = j) →
      cycleGraph 32 ⊑ G ∨ cycleGraph 64 ⊑ G) :
    ∃ (k : ℕ) (v : V) (p : G.Walk v v), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k := by
  have fromCopy (k : ℕ) (hk : 2 ≤ k) (gt : 2 < 2 ^ k) (cp : cycleGraph (2 ^ k) ⊑ G) :
      ∃ (j : ℕ) (v : V) (p : G.Walk v v), 2 ≤ j ∧ p.IsCycle ∧ p.length = 2 ^ j := by
    obtain ⟨v, p, hp, len⟩ := (cycleGraph_isContained_iff gt).mp cp
    exact ⟨k, v, p, hk, hp, len⟩
  by_cases a : cycleGraph 4 ⊑ G
  · exact fromCopy 2 (by decide) (by decide) a
  by_cases b : cycleGraph 8 ⊑ G
  · exact fromCopy 3 (by decide) (by decide) b
  by_cases d : cycleGraph 16 ⊑ G
  · exact fromCopy 4 (by decide) (by decide) d
  obtain ⟨v, p, hp, len⟩ := puncturedFourLengths G st ds dt rest conn color (.inl (by omega))
  have six : cycleGraph 6 ⊑ G := by
    rcases len with l | l | l | l
    · exact (a ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v, p, hp, l⟩)).elim
    · exact (cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v, p, hp, l⟩
    · exact (b ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨v, p, hp, l⟩)).elim
    · exact (d ((cycleGraph_isContained_iff (by decide : 2 < 16)).mpr ⟨v, p, hp, l⟩)).elim
  exact (dyadicIffLargePair G cap a b d).mpr (hard a b d (cleanHexagonFrame color.choose a six))

end SmallCycles

/-- The exceptional vertex has degree at least four. Deleting it gives a
connected bipartite graph, and the entire auxiliary block has order at most 64. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj] (z : W),
    Fintype.card W ≤ 64 → 3 ≤ K.minDegree →
    (∀ (t : W) (S : Set W), t ∈ S → (∃ u ∈ S, u ≠ t) → (∃ v, v ∉ S) →
      ∃ u ∈ S, u ≠ t ∧ ∃ v ∉ S, K.Adj u v) →
    ¬ K.Colorable 2 → (K.induce {i | i ≠ z}).Connected → (K.induce {i | i ≠ z}).Colorable 2 →
    4 ≤ K.degree z → ∃ (k : ℕ) (v : W) (q : K.Walk v v), 2 ≤ k ∧ q.IsCycle ∧ q.length = 2 ^ k

/-- In the cubic-apex case an induced hexagon is forced if lengths 4, 8, 16
are absent. An exterior vertex touches at most one of its vertices. At order
at most 64, the remaining possible power-cycle lengths are 32 and 64. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj] (s t : W),
    Fintype.card W ≤ 64 → s ≠ t → J.degree s = 2 → 2 ≤ J.degree t →
    (∀ v, v ≠ s → v ≠ t → 3 ≤ J.degree v) →
    (J.induce {i | i ≠ s}).Connected → (∃ c : J.Coloring Bool, c s = c t) →
    (¬ cycleGraph 4 ⊑ J) → (¬ cycleGraph 8 ⊑ J) → (¬ cycleGraph 16 ⊑ J) →
    (∃ f : cycleGraph 6 ↪g J, (∀ i, 3 ≤ J.degree (f i)) ∧ ∀ y, y ∉ Set.range f →
      ∀ i j, J.Adj y (f i) → J.Adj y (f j) → i = j) →
    cycleGraph 32 ⊑ J ∨ cycleGraph 64 ⊑ J

/-- The girth problem after removing the defects. Isolated vertices are
allowed and their degree deficit is counted. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring Bool) (b : Bool),
    2 ≤ Fintype.card V → Fintype.card V ≤ 68 → (∀ v, c v = b → 3 ≤ G.degree v) →
    (Finset.univ.sum (fun v => 3 - G.degree v)) ≤ 4 →
    (∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) →
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16

namespace SmallCycles
open Finset

/-- The total degree loss across an induced cut is at most the sum of the
degrees of the removed vertices. All retained vertices initially meet the floor. -/
theorem inducedDeficitBudget {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (d : ℕ) (good : ∀ v ∈ S, d ≤ G.degree v) :
    ∑ v : S, (d - (G.induce S).degree v) ≤ ∑ u ∈ Sᶜ.toFinset, G.degree u := by
  classical
  let D := Sᶜ.toFinset
  have loss (v : S) : d - (G.induce S).degree v ≤ (D.filter (G.Adj v.val)).card := by
    have keep := congrArg Finset.card (G.map_neighborFinset_induce v)
    rw [card_map, card_neighborFinset_eq_degree] at keep
    have split : (G.neighborFinset v.val ∩ S.toFinset) ∪ (D.filter (G.Adj v.val)) =
        G.neighborFinset v.val := by ext z; simp [D]; tauto
    have dis : Disjoint (G.neighborFinset v.val ∩ S.toFinset) (D.filter (G.Adj v.val)) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact (Set.mem_toFinset.mp (mem_filter.mp hz').1) (Set.mem_toFinset.mp (mem_inter.mp hz).2)
    have count := card_union_of_disjoint dis
    rw [split, card_neighborFinset_eq_degree, ← keep] at count
    have := good v v.property
    omega
  have flip := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset S)) (t := D) (fun (v : S) u => G.Adj v.val u)
  have pay (u : V) (_ : u ∈ D) :
      (univ.filter (fun v : S => G.Adj v.val u)).card ≤ G.degree u := by
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_injOn (fun (v : S) => v.val)
    · intro v h
      exact (G.mem_neighborFinset ..).mpr (mem_filter.mp h).2.symm
    · exact fun _ _ _ _ eq => Subtype.ext eq
  exact (sum_le_sum (fun v _ => loss v)).trans (flip.trans_le (sum_le_sum pay))

/-- A hexagon chosen after removing the defects has all six original degrees
at least three. The marked-frame argument keeps this very same hexagon. -/
theorem healthyFrameOfGirth (girth : H3) {V : Type} [Fintype V] (J : SimpleGraph V)
    [DecidableRel J.Adj] {s t : V} (cap : Fintype.card V ≤ 64)
    (ds : J.degree s = 2) (rest : ∀ v, v ≠ s → v ≠ t → 3 ≤ J.degree v)
    (c : J.Coloring Bool) (eqcolor : c s = c t)
    (no4 : ¬ cycleGraph 4 ⊑ J) (no8 : ¬ cycleGraph 8 ⊑ J) (no16 : ¬ cycleGraph 16 ⊑ J) :
    ∃ f : cycleGraph 6 ↪g J, (∀ i, 3 ≤ J.degree (f i)) ∧
      ∀ y, y ∉ Set.range f → ∀ i j, J.Adj y (f i) → J.Adj y (f j) → i = j := by
  classical
  let S : Set V := {v | 3 ≤ J.degree v}
  let K := J.induce S
  let : DecidableRel K.Adj := inferInstanceAs (DecidableRel (J.induce S).Adj)
  let inc : K →g J := ⟨Subtype.val, fun e => e⟩
  have inj : Function.Injective inc := Subtype.val_injective
  let ck : K.Coloring Bool := c.comp inc
  have notS : s ∉ S := by simp [S, ds]
  have smaller := Fintype.card_subtype_lt (p := fun v => v ∈ S) notS
  change Fintype.card S < Fintype.card V at smaller
  have colorDef {v : V} (bad : v ∉ S) : c v = c s := by
    by_cases vs : v = s
    · simp [vs]
    · by_cases vt : v = t
      · simpa [vt] using eqcolor.symm
      · exact (bad (rest v vs vt)).elim
  have floor (v : S) (cv : ck v = c s) : 3 ≤ K.degree v := by
    have incl : J.neighborSet v.val ⊆ S := by
      intro u hu
      by_contra bad
      exact c.valid hu (cv.trans (colorDef bad).symm)
    change 3 ≤ (J.induce S).degree v
    exact (J.degree_induce_of_neighborSet_subset incl).ge.trans' v.property
  have two : 2 ≤ Fintype.card S := by
    have incl : J.neighborFinset s ⊆ S.toFinset := by
      intro v hv
      apply Set.mem_toFinset.mpr
      by_contra bad
      exact c.valid ((J.mem_neighborFinset ..).mp hv) (colorDef bad).symm
    have cnt := card_le_card incl
    rw [card_neighborFinset_eq_degree, ds, Set.toFinset_card] at cnt
    exact cnt
  have bound := inducedDeficitBudget J S 3 (fun _ h => h)
  have charge : (∑ u ∈ Sᶜ.toFinset, J.degree u) ≤ 4 := by
    have low (u : V) (m : u ∈ Sᶜ.toFinset) : J.degree u ≤ 2 := by
      have h : ¬3 ≤ J.degree u := Set.mem_toFinset.mp m
      omega
    have incl : Sᶜ.toFinset ⊆ {s,t} := by
      intro u m
      have l := low u m
      by_contra no
      simp only [mem_insert, mem_singleton, not_or] at no
      have := rest u no.1 no.2
      omega
    have size := (card_le_card incl).trans (card_insert_le s {t})
    have pay := sum_le_sum low
    simp only [card_singleton, sum_const, smul_eq_mul] at size pay
    omega
  have budget : (∑ v, (3 - K.degree v)) ≤ 4 := by
    exact bound.trans charge
  have lift {v : S} {p : K.Walk v v} (hp : p.IsCycle) : (p.map inc).IsCycle :=
    (Walk.isCycle_map_iff_of_injective inj).mpr hp
  have transfer {v : S} (p : K.Walk v v) (hp : p.IsCycle) {n : ℕ} (gt : 2 < n) (len : p.length = n) :
      cycleGraph n ⊑ J :=
    (cycleGraph_isContained_iff gt).mpr ⟨v.val,p.map inc,lift hp,(p.length_map inc).trans len⟩
  have within : cycleGraph 6 ⊑ K := by
    by_contra no6
    have short (v : S) (p : K.Walk v v) (hp : p.IsCycle) : 8 < p.length := by
      have even : Even p.length := (ck.even_length_iff_congr p).mpr Iff.rfl
      obtain ⟨m, hm⟩ := even
      have lower := hp.three_le_length
      by_contra! small
      have options : p.length = 4 ∨ p.length = 6 ∨ p.length = 8 := by omega
      rcases options with four | six | eight
      · exact no4 (transfer p hp (by decide) four)
      · exact no6 ((cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v,p,hp,six⟩)
      · exact no8 (transfer p hp (by decide) eight)
    obtain ⟨v,p,hp,len⟩ := girth S K ck (c s) two (by omega) floor budget short
    exact no16 (transfer p hp (by decide) len)
  obtain ⟨copy⟩ := within
  exact markedHexagonFrame c no4 (fun v => 3 ≤ J.degree v) ((inc.toCopy inj).comp copy)
    (fun i => (copy i).property)

end SmallCycles

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1.H2 := by
  intro high cubic girth V G finite dec a b C D
  dsimp only
  intro floor block _ _ _ _ _ closed _ bip ux uy _ _ _ _ _ cap _ _ path
  obtain ⟨x, _, first⟩ := ux
  obtain ⟨y, _, last⟩ := uy
  obtain ⟨p, hp, len, inside, _⟩ := path
  obtain ⟨W, fi, K, dK, z, size, low, bk, conn, color, bad, lift⟩ :=
    oddBankCore G block C first last bip closed (fun i _ => floor.trans (G.minDegree_le_degree i))
      p hp (by omega) (by rw [len]; decide) inside
  have small : Fintype.card W ≤ 64 := by omega
  apply liftDyadicCycle lift
  by_cases hz : 4 ≤ K.degree z
  · exact high W K z small low bk bad conn color hz
  have three : K.degree z = 3 := by have := low.trans (K.minDegree_le_degree z); omega
  classical
  obtain ⟨t, zt, mono, _⟩ := cubicApexEdge K z three color bad
  let J := K.deleteEdges {s(z, t)}
  have sub : J ≤ K := K.deleteEdges_le _
  obtain ⟨dz, dt, unchanged⟩ := singleEdgeDegrees K zt
  change J.degree z + 1 = K.degree z at dz
  change J.degree t + 1 = K.degree t at dt
  have same : J.induce {i | i ≠ z} = K.induce {i | i ≠ z} := by
    ext i j
    apply Iff.intro (fun e => sub e)
    intro e
    apply deleteEdges_adj.mpr
    refine ⟨e, fun eq => ?_⟩
    rcases Sym2.eq_iff.mp eq with h | h
    · exact i.property h.1
    · exact j.property h.2
  have floorT := low.trans (K.minDegree_le_degree t)
  have ds : J.degree z = 2 := by omega
  have dt' : 2 ≤ J.degree t := by omega
  have rest (v : W) (vz : v ≠ z) (vt : v ≠ t) : 3 ≤ J.degree v :=
    (unchanged v vz vt).symm ▸ low.trans (K.minDegree_le_degree v)
  obtain ⟨k, v, q, hk, hq, lq⟩ := SmallCycles.reduceToHexagon J small zt.ne ds dt' rest
    (same ▸ conn) mono (by
      intro no4 no8 no16 _
      obtain ⟨c, eqc⟩ := mono
      exact cubic W J z t small zt.ne ds dt' rest (same ▸ conn) ⟨c,eqc⟩ no4 no8 no16
        (SmallCycles.healthyFrameOfGirth girth J small ds rest c eqc no4 no8 no16))
  let inc : J →g K := .ofLE sub
  exact ⟨k, v, q.map inc, hk, hq.map (f := inc) (fun _ _ e => e), (q.length_map inc).trans lq⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1
