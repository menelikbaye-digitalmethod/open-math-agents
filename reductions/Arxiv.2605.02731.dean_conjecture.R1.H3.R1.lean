import OMAReductions.R_Arxiv_2605_02731_dean_conjecture_R1

-- Reduction Arxiv.2605.02731.dean_conjecture.R1.H3.R1 of step Arxiv.2605.02731.dean_conjecture.R1.H3
-- Credit: @jeongminl
-- The step asks for a cycle of length divisible by k, for k at least 6, in a finite graph G in
-- which every vertex other than one fixed vertex z has at least k neighbours. The weak-graph,
-- clique-free and biclique-free assumptions of the step are not used: the step follows from the
-- case k at least 6 of the Dean conjecture (minimum degree at least k forces a cycle of length
-- divisible by k), which is what H1 to H4 give together.
-- * If z has no neighbour, delete z: the induced graph on the other vertices is nonempty, has
--   minimum degree at least k, and its cycles are cycles of G.
-- * If z has a neighbour w0, glue k disjoint copies of G - z at one common apex playing the role
--   of z. A vertex v of copy i keeps all its neighbours (those other than z in copy i, and the
--   apex in place of z), and the apex sees the k copies of w0, so the glued graph has minimum
--   degree at least k and contains a cycle c of length divisible by k. The copies meet only in
--   the apex, so a cycle stays in one copy; hence the projection to G, a graph homomorphism, is
--   injective on the vertices of c and maps c to a cycle of G of the same length.
-- H1 to H4 are the statements of four steps of the reduction tree of
-- Arxiv.2605.02731.dean_conjecture.variants.six_le, copied character for character:
--   H1 = six_le.R1.H1.R1.H1 (connected graphs, modulus 6),
--   H2 = six_le.R1.H2.R1.H1 = six_le.R1.H1.R1.H2.R1.H1 (rooted paths, Chiba-Ota-Yamashita),
--   H3 = six_le.R1.H1.R1.H2.R1.H2 (rooted paths give the even case, modulus at least 8),
--   H4 = six_le.R1.H2.R1.H2 (rooted paths give the odd case, modulus at least 7).

namespace OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 6 ≤ G.minDegree → ∃ m ∈ G.cycleLengths, 6 ∣ m

def H2 : Prop :=
  ∀ (k : ℕ), 5 ≤ k →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V),
      x ≠ y → 4 ≤ Fintype.card V →
      (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected →
      (∀ r : V, ((H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {v | v ≠ r}).Connected) →
      (∀ u v : V, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k ≤ H.degree u ∨ k ≤ H.degree v) →
      ∃ a d : ℕ, (d = 1 ∨ d = 2) ∧ ∀ i < k - 1, ∃ p : H.Walk x y, p.IsPath ∧ p.length = a + d * i

def H3 : Prop :=
  (∀ (k : ℕ), 5 ≤ k →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V),
      x ≠ y → 4 ≤ Fintype.card V →
      (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected →
      (∀ r : V, ((H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {v | v ≠ r}).Connected) →
      (∀ u v : V, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k ≤ H.degree u ∨ k ≤ H.degree v) →
      ∃ a d : ℕ, (d = 1 ∨ d = 2) ∧ ∀ i < k - 1, ∃ p : H.Walk x y, p.IsPath ∧ p.length = a + d * i) →
  ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ},
    8 ≤ k → Even k → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → k ≤ G.minDegree → ∃ m ∈ G.cycleLengths, k ∣ m

def H4 : Prop :=
  (∀ (k : ℕ), 5 ≤ k →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V),
      x ≠ y → 4 ≤ Fintype.card V →
      (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected →
      (∀ r : V, ((H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {v | v ≠ r}).Connected) →
      (∀ u v : V, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k ≤ H.degree u ∨ k ≤ H.degree v) →
      ∃ a d : ℕ, (d = 1 ∨ d = 2) ∧ ∀ i < k - 1, ∃ p : H.Walk x y, p.IsPath ∧ p.length = a + d * i) →
  ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ},
    7 ≤ k → Odd k → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → k ≤ G.minDegree → ∃ m ∈ G.cycleLengths, k ∣ m

open SimpleGraph

/- Part 1. The case of modulus at least six for all finite graphs.

The four lemmas below and the case analysis in `dean_six_le` are adapted from the `main`
theorems of the accepted reductions
Arxiv.2605.02731.dean_conjecture.variants.six_le.R1.lean (passage to a connected component,
even and odd split) and
Arxiv.2605.02731.dean_conjecture.variants.six_le.R1.H1.R1.lean (six versus at least eight). -/

private lemma nonempty_of_pos_minDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpos : 0 < G.minDegree) : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : G.minDegree = 0 := by
    simp [SimpleGraph.minDegree]
  omega

private lemma minDegree_le_induce_component {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    [DecidablePred (fun v : V => G.Reachable v₀ v)] :
    G.minDegree ≤ (G.induce {v | G.Reachable v₀ v}).minDegree := by
  let S : Set V := {v | G.Reachable v₀ v}
  have : Nonempty S := ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩
  obtain ⟨u, hu⟩ := (G.induce S).exists_minimal_degree_vertex
  rw [hu]
  have hle : G.minDegree ≤ G.degree u.1 := G.minDegree_le_degree u.1
  refine le_trans hle ?_
  rw [← G.card_neighborFinset_eq_degree, ← (G.induce S).card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ S then ⟨w, hw⟩ else u) ?_ ?_
  · intro w hw
    have hadj : G.Adj u.1 w := (G.mem_neighborFinset u.1 w).1 hw
    have hwS : w ∈ S := u.2.trans hadj.reachable
    simp only [dif_pos hwS, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact hadj
  · intro w1 hw1 w2 hw2 h
    have hw1S : w1 ∈ S := u.2.trans ((G.mem_neighborFinset u.1 w1).1 hw1).reachable
    have hw2S : w2 ∈ S := u.2.trans ((G.mem_neighborFinset u.1 w2).1 hw2).reachable
    simp only [dif_pos hw1S, dif_pos hw2S] at h
    exact congrArg Subtype.val h

private lemma reachable_induce_of_walk {V : Type} (G : SimpleGraph V) (v₀ : V)
    {x y : V} (w : G.Walk x y) (hx : G.Reachable v₀ x) :
    (G.induce {v | G.Reachable v₀ v}).Reachable ⟨x, hx⟩ ⟨y, hx.trans ⟨w⟩⟩ := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab p ih =>
    have hb : G.Reachable v₀ b := hx.trans hab.reachable
    have hadj : (G.induce {v | G.Reachable v₀ v}).Adj ⟨a, hx⟩ ⟨b, hb⟩ := hab
    exact hadj.reachable.trans (ih hb)

private lemma cycleLengths_induce_subset {V : Type} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).cycleLengths ⊆ G.cycleLengths := by
  intro m hm
  rcases hm with ⟨v, p, hp, rfl⟩
  let f : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  refine ⟨f v, p.map f.toHom, ?_, by simp⟩
  exact hp.map f.injective

private lemma dean_six_le (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 6 ≤ k)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : k ≤ G.minDegree) :
    ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  have hne : Nonempty V := nonempty_of_pos_minDegree G (by omega)
  obtain ⟨v₀⟩ := hne
  let S : Set V := {v | G.Reachable v₀ v}
  have : Nonempty S := ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩
  have hconn : (G.induce S).Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨w⟩ := a.2.symm.trans b.2
    exact reachable_induce_of_walk G v₀ w a.2
  have hdeg : k ≤ (G.induce S).minDegree :=
    le_trans hG (minDegree_le_induce_component G v₀)
  have key : ∃ m ∈ (G.induce S).cycleLengths, k ∣ m := by
    rcases Nat.even_or_odd k with heven | hodd
    · by_cases h6 : k = 6
      · subst h6
        exact h1 (G.induce S) hconn hdeg
      · have hk8 : 8 ≤ k := by
          obtain ⟨j, hj⟩ := heven
          omega
        exact h3 h2 hk8 heven (G.induce S) hconn hdeg
    · have hk7 : 7 ≤ k := by
        rcases hodd with ⟨t, rfl⟩
        omega
      exact h4 h2 hk7 hodd (G.induce S) hconn hdeg
  obtain ⟨m, hm, hdvd⟩ := key
  exact ⟨m, cycleLengths_induce_subset G S hm, hdvd⟩

/- Part 2. A homomorphism that is injective on the support of a cycle maps it to a cycle. -/

private lemma isCycle_map_of_injOn {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {a : V} (c : G.Walk a a) (hc : c.IsCycle)
    (hinj : ∀ x ∈ c.support, ∀ y ∈ c.support, f x = f y → x = y) : (c.map f).IsCycle := by
  rw [Walk.isCycle_def] at hc ⊢
  obtain ⟨htrail, hne, hnodup⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def] at htrail ⊢
    rw [Walk.edges_map]
    refine List.Nodup.map_on ?_ htrail
    intro e he e' he' hee
    induction e using Sym2.ind with
    | _ x y =>
      induction e' using Sym2.ind with
      | _ x' y' =>
        have hx := c.fst_mem_support_of_mem_edges he
        have hy := c.snd_mem_support_of_mem_edges he
        have hx' := c.fst_mem_support_of_mem_edges he'
        have hy' := c.snd_mem_support_of_mem_edges he'
        simp only [Sym2.map_mk, Sym2.eq_iff] at hee ⊢
        rcases hee with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl ⟨hinj x hx x' hx' e1, hinj y hy y' hy' e2⟩
        · exact Or.inr ⟨hinj x hx y' hy' e1, hinj y hy x' hx' e2⟩
  · intro h
    apply hne
    have hlen : (c.map f).length = 0 := by rw [h]; rfl
    rw [Walk.length_map] at hlen
    exact (Walk.length_eq_zero_iff.mp hlen).eq_nil
  · rw [Walk.support_map, ← List.map_tail]
    refine List.Nodup.map_on ?_ hnodup
    intro x hx y hy hxy
    exact hinj x (List.mem_of_mem_tail hx) y (List.mem_of_mem_tail hy) hxy

/- Part 3. Gluing copies of the graph at the deficient vertex. The vertex `none` is the apex and
`some (v, i)` is the vertex `v` of copy `i`. -/

private def gproj {V : Type} (z : V) (k : ℕ) : Option ({v : V // v ≠ z} × Fin k) → V
  | none => z
  | some p => p.1.1

private def glue {V : Type} (G : SimpleGraph V) (z : V) (k : ℕ) :
    SimpleGraph (Option ({v : V // v ≠ z} × Fin k)) where
  Adj a b := G.Adj (gproj z k a) (gproj z k b) ∧ ∀ p q, a = some p → b = some q → p.2 = q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun p q hp hq => (h.2 q p hq hp).symm⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl (gproj z k a) h.1⟩

private lemma glue_adj {V : Type} {G : SimpleGraph V} {z : V} {k : ℕ}
    {a b : Option ({v : V // v ≠ z} × Fin k)} :
    (glue G z k).Adj a b ↔
      G.Adj (gproj z k a) (gproj z k b) ∧ ∀ p q, a = some p → b = some q → p.2 = q.2 :=
  Iff.rfl

private def glueHom {V : Type} (G : SimpleGraph V) (z : V) (k : ℕ) : glue G z k →g G :=
  ⟨gproj z k, fun h => (glue_adj.mp h).1⟩

/-- A walk of the glued graph that does not return to the apex stays in one copy. -/
private lemma idx_const {V : Type} {G : SimpleGraph V} {z : V} {k : ℕ}
    {a b : Option ({v : V // v ≠ z} × Fin k)} (q : (glue G z k).Walk a b) :
    none ∉ q.support.tail →
      ∀ p p', some p ∈ q.support → some p' ∈ q.support → p.2 = p'.2 := by
  induction q with
  | nil =>
    intro _ p p' hp hp'
    rw [Walk.support_nil, List.mem_singleton] at hp hp'
    exact congrArg Prod.snd (Option.some.inj (hp.trans hp'.symm))
  | @cons a a' b h q ih =>
    intro hnone p p' hp hp'
    rw [Walk.support_cons, List.tail_cons] at hnone
    have ih' := ih (fun hmem => hnone (List.mem_of_mem_tail hmem))
    have ha' : a' ∈ q.support := q.start_mem_support
    obtain ⟨p0, rfl⟩ : ∃ p0, a' = some p0 := by
      cases a' with
      | none => exact absurd ha' hnone
      | some p0 => exact ⟨p0, rfl⟩
    rw [Walk.support_cons, List.mem_cons] at hp hp'
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · exact congrArg Prod.snd (Option.some.inj (hp.trans hp'.symm))
    · subst hp
      exact ((glue_adj.mp h).2 p p0 rfl rfl).trans (ih' p0 p' ha' hp')
    · subst hp'
      exact (ih' p p0 hp ha').trans ((glue_adj.mp h).2 p' p0 rfl rfl).symm
    · exact ih' p p' hp hp'

/-- A cycle of the glued graph that avoids the apex, or starts at it, stays in one copy. -/
private lemma idx_cycle {V : Type} {G : SimpleGraph V} {z : V} {k : ℕ}
    {a : Option ({v : V // v ≠ z} × Fin k)} (c : (glue G z k).Walk a a) (hc : c.IsCycle)
    (ha : none ∉ c.support ∨ a = none) :
    ∀ p p', some p ∈ c.support → some p' ∈ c.support → p.2 = p'.2 := by
  rcases ha with ha | ha
  · exact idx_const c (fun h => ha (List.mem_of_mem_tail h))
  · subst ha
    cases c with
    | nil =>
      intro p p' hp
      rw [Walk.support_nil, List.mem_singleton] at hp
      cases hp
    | cons h q =>
      have hq : q.IsPath := ((Walk.cons_isCycle_iff q h).mp hc).1
      have hrev : none ∉ q.reverse.support.tail := by
        have hnd : q.reverse.support.Nodup := hq.reverse.support_nodup
        rw [← Walk.cons_tail_support] at hnd
        exact (List.nodup_cons.mp hnd).1
      have key := idx_const q.reverse hrev
      intro p p' hp hp'
      rw [Walk.support_cons, List.mem_cons] at hp hp'
      rcases hp with hp | hp
      · cases hp
      rcases hp' with hp' | hp'
      · cases hp'
      refine key p p' ?_ ?_
      · rw [Walk.support_reverse]
        exact List.mem_reverse.mpr hp
      · rw [Walk.support_reverse]
        exact List.mem_reverse.mpr hp'

/-- The projection is injective on a list of vertices lying in one copy. -/
private lemma gproj_inj {V : Type} {z : V} {k : ℕ}
    {l : List (Option ({v : V // v ≠ z} × Fin k))}
    (hl : ∀ p p', some p ∈ l → some p' ∈ l → p.2 = p'.2) :
    ∀ x ∈ l, ∀ y ∈ l, gproj z k x = gproj z k y → x = y := by
  intro x hx y hy hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some q => exact absurd hxy.symm q.1.2
  | some p =>
    cases y with
    | none => exact absurd hxy p.1.2
    | some q =>
      have e1 : p.1 = q.1 := Subtype.ext hxy
      have e2 : p.2 = q.2 := hl p q hx hy
      rw [Prod.ext e1 e2]

/-- Every vertex of the glued graph has at least `k` neighbours. -/
private lemma glue_ncard {V : Type} [Fintype V] (G : SimpleGraph V) (z : V) (k : ℕ)
    (w0 : V) (hw0 : G.Adj z w0) (hdeg : ∀ v, v ≠ z → k ≤ (G.neighborSet v).ncard)
    (x : Option ({v : V // v ≠ z} × Fin k)) : k ≤ ((glue G z k).neighborSet x).ncard := by
  classical
  have hw0z : w0 ≠ z := fun e => G.loopless.irrefl z (e ▸ hw0)
  cases x with
  | none =>
    have hcard : (Set.univ : Set (Fin k)).ncard = k := by
      simp [Set.ncard_univ]
    refine le_trans (le_of_eq hcard.symm) (Set.ncard_le_ncard_of_injOn
      (fun i : Fin k => (some (⟨w0, hw0z⟩, i) : Option ({v : V // v ≠ z} × Fin k))) ?_ ?_)
    · intro i _
      exact glue_adj.mpr ⟨hw0, fun p q hp _ => by cases hp⟩
    · intro i _ j _ hij
      exact congrArg Prod.snd (Option.some.inj hij)
  | some p =>
    refine le_trans (hdeg p.1.1 p.1.2) (Set.ncard_le_ncard_of_injOn
      (fun w : V => if hw : w = z then (none : Option ({v : V // v ≠ z} × Fin k))
        else some (⟨w, hw⟩, p.2)) ?_ ?_)
    · intro w hw
      have hadj : G.Adj p.1.1 w := hw
      by_cases hwz : w = z
      · rw [dif_pos hwz]
        exact glue_adj.mpr ⟨hwz ▸ hadj, fun _ q _ hq => by cases hq⟩
      · rw [dif_neg hwz]
        refine glue_adj.mpr ⟨hadj, fun p1 q1 hp1 hq1 => ?_⟩
        cases hp1
        cases hq1
        rfl
    · intro w1 _ w2 _ h12
      by_cases h1 : w1 = z
      · by_cases h2 : w2 = z
        · exact h1.trans h2.symm
        · simp only [dif_pos h1, dif_neg h2] at h12
          cases h12
      · by_cases h2 : w2 = z
        · simp only [dif_neg h1, dif_pos h2] at h12
          cases h12
        · simp only [dif_neg h1, dif_neg h2] at h12
          exact congrArg (fun t => t.1.1) (Option.some.inj h12)

/- Part 4. The reduction. -/

private lemma ncard_neighborSet_eq_degree {W : Type} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (v : W) : (G.neighborSet v).ncard = G.degree v :=
  Set.ncard_eq_toFinset_card' (G.neighborSet v)

private lemma core
    (dean : ∀ {W : Type} [Fintype W] [DecidableEq W] {k : ℕ}, 6 ≤ k →
      ∀ (G : SimpleGraph W) [DecidableRel G.Adj], k ≤ G.minDegree → ∃ m ∈ G.cycleLengths, k ∣ m)
    {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (z : V) (hk : 6 ≤ k)
    (hc : 4 ≤ Fintype.card V) (hdeg : ∀ v, v ≠ z → k ≤ (G.neighborSet v).ncard) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ k ∣ p.length := by
  classical
  by_cases hz : ∃ w0, G.Adj z w0
  · -- the deficient vertex has a neighbour: glue `k` copies at it
    obtain ⟨w0, hw0⟩ := hz
    have hmin : k ≤ (glue G z k).minDegree := by
      refine SimpleGraph.le_minDegree_of_forall_le_degree _ k (fun x => ?_)
      rw [← ncard_neighborSet_eq_degree]
      exact glue_ncard G z k w0 hw0 hdeg x
    obtain ⟨m, ⟨a, c, hcyc, rfl⟩, hdvd⟩ := dean hk (glue G z k) hmin
    by_cases hnone : none ∈ c.support
    · have hcyc' : (c.rotate none hnone).IsCycle := hcyc.rotate hnone
      refine ⟨_, (c.rotate none hnone).map (glueHom G z k), ?_, ?_⟩
      · exact isCycle_map_of_injOn _ _ hcyc' (gproj_inj (idx_cycle _ hcyc' (Or.inr rfl)))
      · rw [Walk.length_map, Walk.length_rotate]
        exact hdvd
    · refine ⟨_, c.map (glueHom G z k), ?_, ?_⟩
      · exact isCycle_map_of_injOn _ _ hcyc (gproj_inj (idx_cycle _ hcyc (Or.inl hnone)))
      · rw [Walk.length_map]
        exact hdvd
  · -- the deficient vertex is isolated: delete it
    have hz' : ∀ w, ¬ G.Adj z w := fun w hw => hz ⟨w, hw⟩
    let S : Set V := {v | v ≠ z}
    have hne : Nonempty S := by
      obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) z
      exact ⟨⟨b, hb⟩⟩
    have hmin : k ≤ (G.induce S).minDegree := by
      refine SimpleGraph.le_minDegree_of_forall_le_degree _ k (fun v => ?_)
      rw [← ncard_neighborSet_eq_degree]
      refine le_trans (hdeg v.1 v.2) (Set.ncard_le_ncard_of_injOn
        (fun w : V => if hw : w ≠ z then (⟨w, hw⟩ : S) else v) ?_ ?_)
      · intro w hw
        have hadj : G.Adj v.1 w := hw
        have hwz : w ≠ z := fun e => hz' v.1 (e ▸ hadj.symm)
        rw [dif_pos hwz]
        exact hadj
      · intro w1 hw1 w2 hw2 h12
        have hadj1 : G.Adj v.1 w1 := hw1
        have hadj2 : G.Adj v.1 w2 := hw2
        have h1 : w1 ≠ z := fun e => hz' v.1 (e ▸ hadj1.symm)
        have h2 : w2 ≠ z := fun e => hz' v.1 (e ▸ hadj2.symm)
        simp only [dif_pos h1, dif_pos h2] at h12
        exact congrArg Subtype.val h12
    obtain ⟨m, hm, hdvd⟩ := dean hk (G.induce S) hmin
    obtain ⟨v, p, hp, rfl⟩ := cycleLengths_induce_subset G S hm
    exact ⟨v, p, hp, hdvd⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2605_02731_dean_conjecture_R1.H3 := by
  intro h1 h2 h3 h4 V _ G k z hk hc _ hdeg _ _
  exact core (dean_six_le h1 h2 h3 h4) G k z hk hc hdeg

end OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1
