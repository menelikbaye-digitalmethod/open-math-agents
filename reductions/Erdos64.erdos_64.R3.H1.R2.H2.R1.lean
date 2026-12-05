import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2

/-!
# A nineteen-edge path at an uncovered edge of Erdős–Gyárfás

The two sides meet only at the terminals. Lengths 5 and 11 on one side
restrict a 19-edge path in the other, bipartite side. Single chords have
span 11, exterior common neighbors have spans 4, 8, or 12, and fresh
three-edge detours have span 3 or 9. Spacing and the degree floor force at
least six unused vertices in the same region. For parallel 19-edge routes,
a four-position shortcut would give a cycle of length 19+17-4=32. Its
absence forces eight unused vertices per region. In a vertex-minimum
biconnected counterexample this raises the side bound from 34 to 50 and
gives 62 vertices in the whole graph for this configuration.

The reduction keeps the minimum-counterexample hypothesis explicit.
Without minimality a side of size below 66 still has a 19-edge witness.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1

open SimpleGraph
open scoped Classical
open OMA.R_Erdos64_erdos_64_R3_H1_R2 (joinTerminalPaths markedDetourAvoids separatedSumAvoids
  bipartiteSideParity squareOfCommonNeighbors detourLengthBound bankTopologyUncovered
  uncoveredPortsSeparated componentSpectrum chooseConnectedRegion bipartiteBankAtSixteen
  shiftExclusionsAtSixteen bankAtSixteen trimTerminalPath)

/-- Two simple paths with just their joining endpoint in common concatenate to a simple path. -/
theorem appendAtOnlyVertex {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (hp : p.IsPath) (hq : q.IsPath)
    (meet : ∀ v ∈ p.support, v ∈ q.support → v = b) : (p.append q).IsPath := by
  have nb : b ∉ q.support.tail := by
    have nod := hq.support_nodup
    rw [← q.cons_tail_support, List.nodup_cons] at nod
    exact nod.1
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail,?_⟩
  intro v hv hv'
  exact nb (meet v hv (List.mem_of_mem_tail hv') ▸ hv')

/-- Replacing a segment of a path by a fresh simple ear changes the terminal
length by exactly the difference of the two lengths. If the segment and ear
have total length at least three, they also give a cycle. -/
theorem replaceSegment {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) {i j : ℕ} (ij : i < j) (endj : j ≤ p.length)
    (r : G.Walk (p.getVert i) (p.getVert j)) (hr : r.IsPath)
    (fresh : ∀ v ∈ r.support, v ≠ p.getVert i → v ≠ p.getVert j → v ∉ p.support) :
    (∃ q : G.Walk a b, q.IsPath ∧ q.length + (j-i) = p.length + r.length ∧
      ∀ v ∈ q.support, v ∈ p.support ∨ v ∈ r.support) ∧
    (3 ≤ (j-i) + r.length → ∃ c : G.Walk (p.getVert i) (p.getVert i),
      c.IsCycle ∧ c.length = (j-i) + r.length) := by
  let A := p.take i
  let B := p.drop j
  have inj {m n : ℕ} (hm : m ≤ p.length) (hn : n ≤ p.length) (e : p.getVert m = p.getVert n) :
      m = n := hp.getVert_injOn hm hn e
  have left {v} (h : v ∈ A.support) : ∃ n ≤ i, p.getVert n = v := by
    obtain ⟨n, hn, lt⟩ := Walk.mem_support_iff_exists_getVert.mp h
    have bound : n ≤ i := by simpa only [A, Walk.take_length, Nat.min_eq_left (ij.le.trans endj)] using lt
    exact ⟨n, bound, by simpa only [A, Walk.take_getVert, Nat.min_eq_right bound] using hn⟩
  have right {v} (h : v ∈ B.support) : ∃ n, j ≤ n ∧ n ≤ p.length ∧ p.getVert n = v := by
    obtain ⟨n, hn, lt⟩ := Walk.mem_support_iff_exists_getVert.mp h
    rw [show B.length = _ from p.drop_length j] at lt
    exact ⟨j + n, by omega, by omega, by simpa only [B, Walk.drop_getVert] using hn⟩
  have lmem {v} (h : v ∈ A.support) : v ∈ p.support := by
    obtain ⟨n, _, rfl⟩ := left h
    exact p.getVert_mem_support _
  have rmem {v} (h : v ∈ B.support) : v ∈ p.support := by
    obtain ⟨n, _, _, rfl⟩ := right h
    exact p.getVert_mem_support _
  have sides {v} (ha : v ∈ A.support) (hb : v ∈ B.support) : False := by
    obtain ⟨m, hm, e⟩ := left ha
    obtain ⟨n, jn, hn, f⟩ := right hb
    have := inj (hm.trans (ij.le.trans endj)) hn (e.trans f.symm)
    omega
  have la : A.IsPath := hp.take i
  have rb : B.IsPath := hp.drop j
  have rar : (A.append r).IsPath := appendAtOnlyVertex A r la hr (by
    intro v ha hv
    by_contra hvi
    exact fresh v hv hvi (fun e => sides ha (e ▸ B.start_mem_support)) (lmem ha))
  let q := (A.append r).append B
  have hq : q.IsPath := appendAtOnlyVertex _ B rar rb (by
    intro v h hb
    rcases (Walk.mem_support_append_iff ..).mp h with ha | hv
    · exact (sides ha hb).elim
    by_contra hvj
    exact fresh v hv (fun e => sides (e ▸ A.end_mem_support) hb) hvj (rmem hb))
  constructor
  · refine ⟨q, hq,?_,?_⟩
    · simp only [q, A, B, Walk.length_append, Walk.take_length, Walk.drop_length, Nat.min_eq_left (ij.le.trans endj)]
      omega
    · intro v hv
      rcases (Walk.mem_support_append_iff ..).mp hv with h | hb
      · rcases (Walk.mem_support_append_iff ..).mp h with ha | hr'
        · exact .inl (lmem ha)
        · exact .inr hr'
      · exact .inl (rmem hb)
  · intro enough
    let s := (p.drop i).take (j-i)
    have z : (p.drop i).getVert (j-i) = p.getVert j := by rw [Walk.drop_getVert]; congr 1; omega
    let t := s.copy rfl z
    have ht : t.IsPath := (Walk.isPath_copy ..).mpr ((hp.drop i).take (j-i))
    have len : t.length = j-i := by
      simp only [t, s, Walk.length_copy, Walk.take_length, Walk.drop_length]
      omega
    have onpath {v} (h : v ∈ t.support) : v ∈ p.support := by
      obtain ⟨n, hn, _⟩ := Walk.mem_support_iff_exists_getVert.mp h
      have he : t.getVert n = p.getVert (i + min (j-i) n) := by simp [t, s, Walk.getVert_copy, Walk.take_getVert, Walk.drop_getVert]
      exact hn ▸ (he ▸ p.getVert_mem_support _)
    obtain ⟨c, hc, lc⟩ := joinTerminalPaths t r ht hr (by
      intro v hv vr
      by_contra! h
      exact fresh v vr h.1 h.2 (onpath hv)) (by omega)
    exact ⟨c, hc, by omega⟩

/-- Rerouting in the two sides can share the length increase. The total is
computed before gluing, so this also yields prescribed non-dyadic lengths. -/
theorem cycleOfTwoReplacements {V : Type*} {G : SimpleGraph V} {a b : V}
    {C D : Set V} (dis : Disjoint C D) (p q : G.Walk a b) (hp : p.IsPath) (hq : q.IsPath)
    (pc : ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ C)
    (qd : ∀ z ∈ q.support, z ≠ a → z ≠ b → z ∈ D)
    {i j s t : ℕ} (ij : i < j) (jp : j ≤ p.length) (st : s < t) (tq : t ≤ q.length)
    (r : G.Walk (p.getVert i) (p.getVert j)) (u : G.Walk (q.getVert s) (q.getVert t))
    (hr : r.IsPath) (hu : u.IsPath)
    (rf : ∀ z ∈ r.support, z ≠ p.getVert i → z ≠ p.getVert j → z ∉ p.support)
    (uf : ∀ z ∈ u.support, z ≠ q.getVert s → z ≠ q.getVert t → z ∉ q.support)
    (rc : ∀ z ∈ r.support, z ≠ a → z ≠ b → z ∈ C)
    (ud : ∀ z ∈ u.support, z ≠ a → z ≠ b → z ∈ D)
    {n : ℕ} (sum : n + (j-i) + (t-s) = p.length + q.length + r.length + u.length) (hn : 3 ≤ n) :
    ∃ w : G.Walk a a, w.IsCycle ∧ w.length = n := by
  obtain ⟨P, hP, lP, memP⟩ := (replaceSegment p hp ij jp r hr rf).1
  obtain ⟨Q, hQ, lQ, memQ⟩ := (replaceSegment q hq st tq u hu uf).1
  obtain ⟨w, hw, lw⟩ := joinTerminalPaths P Q hP hQ (by
    intro z zp zq
    by_contra! ne
    have c := (memP z zp).elim (fun h => pc z h ne.1 ne.2) (fun h => rc z h ne.1 ne.2)
    have d := (memQ z zq).elim (fun h => qd z h ne.1 ne.2) (fun h => ud z h ne.1 ne.2)
    exact Set.disjoint_left.mp dis c d) (by omega)
  exact ⟨w, hw, by omega⟩

/-- Classify all proper paths of length at most twenty in a bipartite
interior opposite paths of lengths five and eleven. -/
theorem shortOddDetours {V : Type*} {G : SimpleGraph V} {a b : V} (ab : G.Adj a b)
    {C D : Set V} (dis : Disjoint D C) (bi : (G.induce C).Colorable 2)
    {x y : C} (atA : ∀ i : C, G.Adj a i.val → i = x) (atB : ∀ i : C, G.Adj b i.val → i = y)
    (none : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (uncov : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 1 ≤ k ∧ c.IsCycle ∧ c.length = 2^k + 1 ∧ s(a, b) ∈ c.edges)
    (p : G.Walk a b) (hp : p.IsPath) (pl : p.length = 19)
    (pc : ∀ v ∈ p.support, v ≠ a → v ≠ b → v ∈ C)
    (opposite : ∀ s : ℕ, s = 5 ∨ s = 11 → ∃ w : G.Walk a b, w.IsPath ∧ w.length = s ∧
      ∀ v ∈ w.support, v ≠ a → v ≠ b → v ∈ D)
    (q : G.Walk a b) (hq : q.IsPath) (lo : 2 ≤ q.length) (hi : q.length ≤ 20)
    (qc : ∀ v ∈ q.support, v ≠ a → v ≠ b → v ∈ C) :
    q.length = 9 ∨ q.length = 13 ∨ q.length = 17 ∨ q.length = 19 := by
  have parity := bipartiteSideParity C atA atB bi p q hp (by omega) pc hq lo qc
  have odd : Odd q.length := Nat.not_even_iff_odd.mp (fun e => (by decide : ¬ Even 19) (pl ▸ parity.mpr e))
  obtain ⟨_, avoid, lower⟩ := markedDetourAvoids ab none uncov q hq lo
  have k3 := avoid 3 (by decide)
  have k4 := avoid 4 (by decide)
  have clash (s : ℕ) (hs : s = 5 ∨ s = 11) : s + q.length ≠ 16 := by
    obtain ⟨w, hw, lw, wd⟩ := opposite s hs
    have h := separatedSumAvoids none dis w q hw hq wd qc (k := 4) (by decide)
    simpa only [lw, show (2:ℕ)^4 = 16 from rfl] using h
  have a5 := clash 5 (Or.inl rfl)
  have a11 := clash 11 (Or.inr rfl)
  obtain ⟨m, hm⟩ := odd
  omega

/-- Along a nineteen-edge path with the indicated short-path spectrum, the
only genuine internal chord has span eleven. An exterior common neighbor
can only span four, eight, or twelve steps. -/
theorem nineteenSpacing {V : Type*} {G : SimpleGraph V} {a b : V} {C : Set V}
    (p : G.Walk a b) (hp : p.IsPath) (pl : p.length = 19)
    (pc : ∀ v ∈ p.support, v ≠ a → v ≠ b → v ∈ C)
    (none : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (allowed : ∀ q : G.Walk a b, q.IsPath → 2 ≤ q.length → q.length ≤ 20 →
      (∀ v ∈ q.support, v ≠ a → v ≠ b → v ∈ C) →
      q.length = 9 ∨ q.length = 13 ∨ q.length = 17 ∨ q.length = 19) :
    (∀ i j : ℕ, i < j → j ≤ 19 → G.Adj (p.getVert i) (p.getVert j) →
      j = i + 1 ∨ j = i + 11 ∨ (i = 0 ∧ j = 19)) ∧
    (∀ z ∈ C, z ∉ p.support → ∀ i j : ℕ, i < j → j ≤ 19 →
      G.Adj z (p.getVert i) → G.Adj z (p.getVert j) →
      j = i + 4 ∨ j = i + 8 ∨ j = i + 12) := by
  have forbid {v : V} {n : ℕ} (w : G.Walk v v) (hw : w.IsCycle) (len : w.length = n) :
      n ≠ 4 ∧ n ≠ 8 ∧ n ≠ 16 := by
    exact ⟨fun eq => none ⟨2, v, w, by decide, hw, len.trans eq⟩,
      fun eq => none ⟨3, v, w, by decide, hw, len.trans eq⟩, fun eq => none ⟨4, v, w, by decide, hw, len.trans eq⟩⟩
  constructor
  · intro i j ij hj edge
    by_cases near : j = i + 1
    · exact .inl near
    by_cases full : i = 0 ∧ j = 19
    · exact .inr (.inr full)
    let r := edge.toWalk
    have verts {z} (hz : z ∈ r.support) : z = p.getVert i ∨ z = p.getVert j := by simpa [r, Adj.toWalk] using hz
    have rr := replaceSegment p hp ij (by omega : j ≤ p.length) r (by simp [r, edge.ne])
      (fun z h l h' => ((verts h).elim l h').elim)
    obtain ⟨q, hq, lq, src⟩ := rr.1
    have rl : r.length = 1 := rfl
    have choices := allowed q hq (by omega) (by omega) (by
      intro z zq za zb
      rcases src z zq with onp | onr
      · exact pc z onp za zb
      · rcases verts onr with rfl | rfl <;> exact pc _ (p.getVert_mem_support _) za zb)
    obtain ⟨c, hc, lc⟩ := rr.2 (by omega)
    obtain ⟨n4, n8, _⟩ := forbid c hc lc
    omega
  · intro z zc fresh i j ij hj ei ej
    let r : G.Walk (p.getVert i) (p.getVert j) := .cons ei.symm (.cons ej .nil)
    have diff : p.getVert i ≠ p.getVert j := fun e => (Nat.ne_of_lt ij) (hp.getVert_injOn
      (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) e)
    have verts {v} (hv : v ∈ r.support) : v = p.getVert i ∨ v = z ∨ v = p.getVert j := by simpa [r] using hv
    have rr := replaceSegment p hp ij (by omega : j ≤ p.length) r
      (by simp [r, Walk.cons_isPath_iff, ei.ne.symm, ej.ne, diff])
      (by intro v h vi vj; rcases verts h with e | rfl | e; exact (vi e).elim; exact fresh; exact (vj e).elim)
    obtain ⟨q, hq, lq, src⟩ := rr.1
    have rl : r.length = 2 := rfl
    obtain ⟨c, hc, lc⟩ := rr.2 (by omega)
    obtain ⟨n4, n8, n16⟩ := forbid c hc lc
    have choices := allowed q hq (by omega) (by omega) (by
      intro v vq va vb
      rcases src v vq with h | h
      · exact pc v h va vb
      · rcases verts h with rfl | rfl | rfl
        · exact pc _ (p.getVert_mem_support _) va vb
        · exact zc
        · exact pc _ (p.getVert_mem_support _) va vb)
    omega

/-- A six-cycle ear produces the complementary length at scale 32. For a
base path of length 11 opposite 19, replace two edges by four. For a base
path of length 10 opposite 18, replace one edge by five. -/
theorem sixCycleEarAtThirtyTwo {V : Type*} {G : SimpleGraph V} {a b : V}
    {C D : Set V} (dis : Disjoint C D) (p q : G.Walk a b) (hp : p.IsPath) (hq : q.IsPath)
    (pc : ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ C)
    (qd : ∀ z ∈ q.support, z ≠ a → z ≠ b → z ∈ D)
    {i j : ℕ} (ij : i < j) (jp : j ≤ p.length)
    (r : G.Walk (p.getVert i) (p.getVert j)) (hr : r.IsPath)
    (rf : ∀ z ∈ r.support, z ≠ p.getVert i → z ≠ p.getVert j → z ∉ p.support)
    (rc : ∀ z ∈ r.support, z ≠ a → z ≠ b → z ∈ C)
    (sizes : (p.length = 11 ∧ q.length = 19 ∧ j-i = 2 ∧ r.length = 4) ∨
      (p.length = 10 ∧ q.length = 18 ∧ j-i = 1 ∧ r.length = 5)) :
    (∃ P : G.Walk a b, P.IsPath ∧ P.length + q.length = 32 ∧
      ∀ z ∈ P.support, z ≠ a → z ≠ b → z ∈ C) ∧
    ∃ w : G.Walk a a, w.IsCycle ∧ w.length = 32 := by
  obtain ⟨P, hP, lP, whereP⟩ := (replaceSegment p hp ij jp r hr rf).1
  have len : P.length + q.length = 32 := by rcases sizes with h | h <;> omega
  have inside (z) (hz : z ∈ P.support) (za : z ≠ a) (zb : z ≠ b) :=
    (whereP z hz).elim (fun h => pc z h za zb) (fun h => rc z h za zb)
  obtain ⟨w, hw, lw⟩ := joinTerminalPaths P q hP hq (by
    intro z pz qz
    by_contra! ne
    exact Set.disjoint_left.mp dis (inside z pz ne.1 ne.2) (qd z qz ne.1 ne.2)) (by omega)
  exact ⟨⟨P, hP, len, inside⟩, w, hw, lw.trans len⟩

/-- Eight distinct vertices with the cyclic adjacencies display an eight-cycle. -/
theorem eightRing {V : Type*} {G : SimpleGraph V} {a b c d e f g h : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fg : G.Adj f g) (gh : G.Adj g h) (ha : G.Adj h a)
    (distinct : [b, c, d, e, f, g, h, a].Nodup) : ∃ w : G.Walk a a, w.IsCycle ∧ w.length = 8 := by
  let t : G.Walk b a := .cons bc (.cons cd (.cons de (.cons ef (.cons fg (.cons gh (.cons ha .nil))))))
  refine ⟨.cons ab t,?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [Walk.tail_cons]
    apply (Walk.isPath_copy ..).mpr
    exact (Walk.isPath_def ..).mpr distinct
  · exact (by decide : 3 ≤ 8)

/-- Opposite parallel chords whose starting positions differ by one or three
would bound a square or an eight-cycle, respectively. -/
theorem parallelChords {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (step : ∀ n < 19, G.Adj (v n) (v (n + 1)))
    (inj : ∀ {i j}, i ≤ 19 → j ≤ 19 → v i = v j → i = j)
    (none : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    {i j : ℕ} (lt : i < j) (hi : j ≤ 7)
    (ci : G.Adj (v i) (v (i + 11))) (cj : G.Adj (v j) (v (j + 11))) :
    j ≠ i + 1 ∧ j ≠ i + 3 := by
  have ne {s t} (hs : s ≤ 19) (ht : t ≤ 19) (h : s ≠ t) : v s ≠ v t :=
    fun e => h (inj hs ht e)
  constructor <;> rintro rfl
  · obtain ⟨w, hw, lw⟩ := squareOfCommonNeighbors (ne (by omega) (by omega) (by omega : i ≠ i + 12))
      (ne (by omega) (by omega) (by omega : i + 1 ≠ i + 11))
      (step i (by omega)) cj.symm ci (step (i + 11) (by omega)).symm
    exact none ⟨2, _, w, by decide, hw, lw⟩
  · have nod : [v (i + 1), v (i + 2), v (i + 3), v (i + 14), v (i + 13), v (i + 12), v (i + 11), v i].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      repeat' constructor
      all_goals apply ne <;> omega
    obtain ⟨w, hw, lw⟩ := eightRing (step i (by omega)) (step (i + 1) (by omega)) (step (i + 2) (by omega))
      cj (step (i + 13) (by omega)).symm (step (i + 12) (by omega)).symm
      (step (i + 11) (by omega)).symm ci.symm nod
    exact none ⟨3, _, w, by decide, hw, lw⟩

/-- Exterior neighbors at the ends of two disjoint two-edge arcs with starts
congruent modulo four must include
at least three different vertices. The alternating two-neighbor pattern
would itself give an eight-cycle. -/
theorem fourSpokes {V : Type*} {G : SimpleGraph V} (v : ℕ → V) (R : Set V)
    (step : ∀ n < 19, G.Adj (v n) (v (n + 1)))
    (inj : ∀ {i j}, i ≤ 19 → j ≤ 19 → v i = v j → i = j)
    (none : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (spacing : ∀ z ∈ R, ∀ i j : ℕ, i < j → j ≤ 19 → G.Adj z (v i) → G.Adj z (v j) →
      j = i + 4 ∨ j = i + 8 ∨ j = i + 12)
    {s t : ℕ} (st : s + 4 ≤ t) (hi : t + 2 ≤ 17) (mod : s % 4 = t % 4) {A B C D : V}
    (aR : A ∈ R) (bR : B ∈ R)
    (outside : ∀ z ∈ R, ∀ i ≤ 19, z ≠ v i)
    (a0 : G.Adj A (v s)) (b2 : G.Adj B (v (s + 2)))
    (c4 : G.Adj C (v t)) (d6 : G.Adj D (v (t + 2))) :
    3 ≤ ({A, B, C, D} : Set V).ncard := by
  classical
  have ab : A ≠ B := by intro h; have := spacing A aR s (s + 2) (by omega) (by omega) a0 (h ▸ b2); omega
  have bc : B ≠ C := by intro h; have := spacing B bR (s + 2) t (by omega) (by omega) b2 (h ▸ c4); omega
  have ad : A ≠ D := by intro h; have := spacing A aR s (t + 2) (by omega) (by omega) a0 (h ▸ d6); omega
  by_cases ac : A = C
  · by_cases bd : B = D
    · subst C
      subst D
      have ne {i j} (l : i ≤ 19) (r : j ≤ 19) (h : i ≠ j) : v i ≠ v j := fun e => h (inj l r e)
      have nod : [v s, v (s + 1), v (s + 2), B, v (t + 2), v (t + 1), v t, A].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        repeat' constructor
        all_goals first
          | exact ab
          | exact Ne.symm ab
          | apply ne <;> omega
          | exact outside _ aR _ (by omega)
          | exact outside _ bR _ (by omega)
          | exact Ne.symm (outside _ aR _ (by omega))
          | exact Ne.symm (outside _ bR _ (by omega))
      obtain ⟨w, hw, lw⟩ := eightRing a0 (step s (by omega)) (step (s + 1) (by omega)) b2.symm d6
        (step (t + 1) (by omega)).symm (step t (by omega)).symm c4.symm nod
      exact (none ⟨3, _, w, by decide, hw, lw⟩).elim
    · exact (Set.two_lt_ncard_iff (s := ({A, B, C, D}:Set V))).mpr
        ⟨A, B, D, by simp, by simp, by simp, ab, ad, bd⟩
  · exact (Set.two_lt_ncard_iff (s := ({A, B, C, D}:Set V))).mpr
      ⟨A, B, C, by simp, by simp, by simp, ab, ac, bc⟩

/-- Parallel chords can have only four types of start sets. A path
vertex meeting none of those chords must have an exterior neighbor. -/
theorem freeOutsidePositions {V : Type*} [Finite V] {G : SimpleGraph V} (v : ℕ → V) (F : Set V)
    (step : ∀ n < 19, G.Adj (v n) (v (n + 1)))
    (inj : ∀ {i j}, i ≤ 19 → j ≤ 19 → v i = v j → i = j)
    (none : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (tight : ∀ i j : ℕ, i < j → j ≤ 19 → G.Adj (v i) (v j) →
      j = i + 1 ∨ (1 ≤ i ∧ j = i + 11 ∧ j ≤ 18) ∨ (i = 0 ∧ j = 19))
    (extra : ∀ m : ℕ, 2 ≤ m → m ≤ 17 →
      (∀ j ≤ 19, G.Adj (v m) (v j) → j + 1 = m ∨ j = m + 1) → ∃ z ∈ F, G.Adj z (v m)) :
    let chord (i : ℕ) := G.Adj (v i) (v (i + 11))
    let all (P : ℕ → Prop) := ∀ i : ℕ, 1 ≤ i → i ≤ 7 → chord i → P i
    (all (fun i => i % 2 = 0) ∨ all (fun i => i % 2 = 1) ∨
      all (fun i => i = 1 ∨ i = 6) ∨ all (fun i => i = 2 ∨ i = 7)) ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ 17 →
      (∀ i : ℕ, 1 ≤ i → i ≤ 7 → chord i → m ≠ i ∧ m ≠ i + 11) → ∃ z ∈ F, G.Adj z (v m)) := by
  classical
  let chord (i : ℕ) := G.Adj (v i) (v (i + 11))
  have compat {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 7) (hj : 1 ≤ j) (hj' : j ≤ 7)
      (ci : chord i) (cj : chord j) :
      j ≠ i + 1 ∧ j ≠ i + 3 ∧ i ≠ j + 1 ∧ i ≠ j + 3 := by
    rcases lt_trichotomy i j with lt | rfl | lt
    · have := parallelChords v step inj none lt hj' ci cj
      omega
    · omega
    · have := parallelChords v step inj none lt hi' cj ci
      omega
  let all (P : ℕ → Prop) := ∀ i : ℕ, 1 ≤ i → i ≤ 7 → chord i → P i
  have types : all (fun i => i % 2 = 0) ∨ all (fun i => i % 2 = 1) ∨
      all (fun i => i = 1 ∨ i = 6) ∨ all (fun i => i = 2 ∨ i = 7) := by
    by_cases e : all (fun i => i % 2 = 0)
    · exact .inl e
    by_cases o : all (fun i => i % 2 = 1)
    · exact .inr (.inl o)
    simp only [all, not_forall] at e o
    obtain ⟨i, hi, hi', ci, odd⟩ := e
    obtain ⟨j, hj, hj', cj, even⟩ := o
    have := compat hi hi' hj hj' ci cj
    rcases (show (i = 1 ∧ j = 6) ∨ (i = 7 ∧ j = 2) by omega) with h | h
    · refine .inr (.inr (.inl (fun m hm hm' cm => ?_)))
      have := compat hi hi' hm hm' ci cm
      have := compat hj hj' hm hm' cj cm
      omega
    · refine .inr (.inr (.inr (fun m hm hm' cm => ?_)))
      have := compat hi hi' hm hm' ci cm
      have := compat hj hj' hm hm' cj cm
      omega
  have free (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 17)
      (guard : ∀ i : ℕ, 1 ≤ i → i ≤ 7 → chord i → m ≠ i ∧ m ≠ i + 11) :
      ∃ z ∈ F, G.Adj z (v m) := by
    apply extra m hm hm'
    intro j hj edge
    rcases lt_trichotomy m j with lt | rfl | lt
    · rcases tight m j lt hj edge with h | ⟨low, eq, high⟩ | h
      · exact .inr h
      · exact ((guard m low (by omega) (by simpa only [chord,← eq] using edge)).1 rfl).elim
      · omega
    · exact (edge.ne rfl).elim
    · rcases tight j m lt (by omega) edge.symm with h | ⟨low, eq, high⟩ | h
      · exact .inl h.symm
      · exact ((guard j low (by omega) (by simpa only [chord,← eq] using edge.symm)).2 eq).elim
      · omega
  exact ⟨types, free⟩

/-- Under the chord and common-neighbor constraints, a 19-edge path needs
six additional vertices. Classify the possible chord starts, then count
exterior neighbors of each parity. -/
theorem sixOutside {V : Type*} [Finite V] {G : SimpleGraph V} (v : ℕ → V) (F : Set V)
    (step : ∀ n < 19, G.Adj (v n) (v (n + 1)))
    (inj : ∀ {i j}, i ≤ 19 → j ≤ 19 → v i = v j → i = j)
    (none : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (tight : ∀ i j : ℕ, i < j → j ≤ 19 → G.Adj (v i) (v j) →
      j = i + 1 ∨ (1 ≤ i ∧ j = i + 11 ∧ j ≤ 18) ∨ (i = 0 ∧ j = 19))
    (spacing : ∀ z ∈ F, ∀ i j : ℕ, i < j → j ≤ 19 → G.Adj z (v i) → G.Adj z (v j) →
      j = i + 4 ∨ j = i + 8 ∨ j = i + 12)
    (outside : ∀ z ∈ F, ∀ i ≤ 19, z ≠ v i)
    (extra : ∀ m : ℕ, 2 ≤ m → m ≤ 17 →
      (∀ j ≤ 19, G.Adj (v m) (v j) → j + 1 = m ∨ j = m + 1) → ∃ z ∈ F, G.Adj z (v m)) :
    6 ≤ F.ncard := by
  classical
  let chord (i : ℕ) := G.Adj (v i) (v (i + 11))
  obtain ⟨types, free⟩ := freeOutsidePositions v F step inj none tight extra
  let group (s t : ℕ) := s + 4 ≤ t ∧ t + 2 ≤ 17 ∧ s % 4 = t % 4 ∧
    ∀ m, m = s ∨ m = s + 2 ∨ m = t ∨ m = t + 2 → ∃ z ∈ F, G.Adj z (v m)
  have select (s t : ℕ) (lo : 2 ≤ s) (st : s + 4 ≤ t) (hi : t + 2 ≤ 17) (mod : s % 4 = t % 4)
      (guard : ∀ m, m = s ∨ m = s + 2 ∨ m = t ∨ m = t + 2 → ∀ i, 1 ≤ i → i ≤ 7 → chord i → m ≠ i ∧ m ≠ i + 11) :
      group s t := ⟨st, hi, mod, fun m hm => free m (by omega) (by omega) (guard m hm)⟩
  have groups : ∃ a b c d : ℕ, a % 2 ≠ c % 2 ∧ group a b ∧ group c d := by
    rcases types with ev | od | p | q
    · refine ⟨3, 7, 10, 14, by decide, select _ _ (by decide) (by decide) (by decide) (by decide) ?_,
        select _ _ (by decide) (by decide) (by decide) (by decide) ?_⟩ <;>
        intro m hm i hi hi' ci <;> have := ev i hi hi' ci <;> omega
    · refine ⟨2, 6, 11, 15, by decide, select _ _ (by decide) (by decide) (by decide) (by decide) ?_,
        select _ _ (by decide) (by decide) (by decide) (by decide) ?_⟩ <;>
        intro m hm i hi hi' ci <;> have := od i hi hi' ci <;> omega
    · refine ⟨2, 14, 3, 7, by decide, select _ _ (by decide) (by decide) (by decide) (by decide) ?_,
        select _ _ (by decide) (by decide) (by decide) (by decide) ?_⟩ <;>
        intro m hm i hi hi' ci <;> have := p i hi hi' ci <;> omega
    · refine ⟨6, 10, 3, 15, by decide, select _ _ (by decide) (by decide) (by decide) (by decide) ?_,
        select _ _ (by decide) (by decide) (by decide) (by decide) ?_⟩ <;>
        intro m hm i hi hi' ci <;> have := q i hi hi' ci <;> omega
  obtain ⟨s, u, t, w, par, gs, gt⟩ := groups
  have three (i j : ℕ) (g : group i j) :
      ∃ T : Set V, T ⊆ F ∧ 3 ≤ T.ncard ∧ ∀ z ∈ T, ∃ m : ℕ, m ≤ 19 ∧ m % 2 = i % 2 ∧ G.Adj z (v m) := by
    obtain ⟨st, hi, mod, pos⟩ := g
    obtain ⟨A, aF, ea⟩ := pos i (by simp)
    obtain ⟨B, bF, eb⟩ := pos (i + 2) (by simp)
    obtain ⟨C, cF, ec⟩ := pos j (by simp)
    obtain ⟨D, dF, ed⟩ := pos (j + 2) (by simp)
    refine ⟨{A, B, C, D},?_, fourSpokes v F step inj none spacing st hi mod aF bF outside ea eb ec ed,?_⟩
    · intro z hz
      rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz :
        z = A ∨ z = B ∨ z = C ∨ z = D) with rfl | rfl | rfl | rfl <;> assumption
    · intro z hz
      rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz :
        z = A ∨ z = B ∨ z = C ∨ z = D) with rfl | rfl | rfl | rfl
      · exact ⟨i, by omega, rfl, ea⟩
      · exact ⟨i + 2, by omega, by omega, eb⟩
      · exact ⟨j, by omega, by omega, ec⟩
      · exact ⟨j + 2, by omega, by omega, ed⟩
  obtain ⟨S, sf, ns, si⟩ := three s u gs
  obtain ⟨T, tf, nt, ti⟩ := three t w gt
  have dis : Disjoint S T := Set.disjoint_left.mpr (by
    intro z hz h'
    obtain ⟨i, hi, ip, ei⟩ := si z hz
    obtain ⟨j, hj, jp, ej⟩ := ti z h'
    rcases lt_trichotomy i j with lt | eq | lt
    · have := spacing z (sf hz) i j lt hj ei ej
      omega
    · omega
    · have := spacing z (sf hz) j i lt hi ej ei
      omega)
  have count := Set.ncard_le_ncard (Set.union_subset sf tf)
  rw [Set.ncard_union_eq dis] at count
  omega

/-- If shared exterior neighbors cannot span four positions either, eight
chord-free positions can be chosen with pairwise different neighbors. -/
theorem eightOutside {V : Type*} [Finite V] {G : SimpleGraph V} (v : ℕ → V) (F : Set V)
    (step : ∀ n < 19, G.Adj (v n) (v (n + 1)))
    (inj : ∀ {i j}, i ≤ 19 → j ≤ 19 → v i = v j → i = j)
    (none : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (tight : ∀ i j : ℕ, i < j → j ≤ 19 → G.Adj (v i) (v j) →
      j = i + 1 ∨ (1 ≤ i ∧ j = i + 11 ∧ j ≤ 18) ∨ (i = 0 ∧ j = 19))
    (spacing : ∀ z ∈ F, ∀ i j : ℕ, i < j → j ≤ 19 → G.Adj z (v i) → G.Adj z (v j) →
      j = i + 8 ∨ j = i + 12)
    (extra : ∀ m : ℕ, 2 ≤ m → m ≤ 17 →
      (∀ j ≤ 19, G.Adj (v m) (v j) → j + 1 = m ∨ j = m + 1) → ∃ z ∈ F, G.Adj z (v m)) :
    8 ≤ F.ncard := by
  classical
  obtain ⟨types, free⟩ := freeOutsidePositions v F step inj none tight extra
  let chord (i : ℕ) := G.Adj (v i) (v (i + 11))
  have pick (T : Finset ℕ) (card : T.card = 8)
      (lo : ∀ m ∈ T, 2 ≤ m ∧ m ≤ 17)
      (apart : ∀ i ∈ T, ∀ j ∈ T, i < j → j ≠ i + 8 ∧ j ≠ i + 12)
      (clean : ∀ m ∈ T, ∀ i, 1 ≤ i → i ≤ 7 → chord i → m ≠ i ∧ m ≠ i + 11) : 8 ≤ F.ncard := by
    have f (i : T) := free i.val (lo _ i.property).1 (lo _ i.property).2 (clean _ i.property)
    let g (i : T) : F := ⟨(f i).choose, (f i).choose_spec.1⟩
    have adj (i : T) : G.Adj (g i).val (v i.val) := (f i).choose_spec.2
    have inject : Function.Injective g := by
      intro i j eq
      have same := congrArg Subtype.val eq
      apply Subtype.ext
      rcases lt_trichotomy i.val j.val with lt | h | lt
      · have hit := spacing (g i).val (g i).property _ _ lt (by have := (lo _ j.property).2; omega)
          (adj i) (by simpa only [same] using adj j)
        have := apart _ i.property _ j.property lt
        omega
      · exact h
      · have hit := spacing (g j).val (g j).property _ _ lt (by have := (lo _ i.property).2; omega)
          (adj j) (by simpa only [same] using adj i)
        have := apart _ j.property _ i.property lt
        omega
    have n := Nat.card_le_card_of_injective g inject
    simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe, card] using n
  rcases types with ev | od | p | q
  · refine pick {3, 5, 7, 9, 8, 10, 12, 14} (by decide) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · intro i hi j hj lt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      omega
    · intro m hm i hi hi' ci
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have := ev i hi hi' ci
      omega
  · refine pick {2, 4, 6, 8, 9, 11, 13, 15} (by decide) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · intro i hi j hj lt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      omega
    · intro m hm i hi hi' ci
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have := od i hi hi' ci
      omega
  · refine pick {4, 8, 10, 14, 3, 5, 7, 9} (by decide) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · intro i hi j hj lt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      omega
    · intro m hm i hi hi' ci
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have := p i hi hi' ci
      omega
  · refine pick {4, 6, 8, 10, 5, 9, 11, 15} (by decide) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · intro i hi j hj lt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      omega
    · intro m hm i hi hi' ci
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have := q i hi hi' ci
      omega

/-- Trim the common first and last edges, keeping track of the component
containing all remaining interior vertices. -/
theorem trimInRegion {V : Type*} {G : SimpleGraph V} {a b : V} {C R : Set V} {x y : C}
    (atA : ∀ u : C, G.Adj a u.val → u = x) (atB : ∀ u : C, G.Adj b u.val → u = y)
    (sub : R ⊆ C) (p : G.Walk a b) (hp : p.IsPath) (lo : 2 ≤ p.length)
    (inside : ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ insert x.val (insert y.val R)) :
    ∃ r : G.Walk x.val y.val, r.IsPath ∧ r.length + 2 = p.length ∧
      ∀ z ∈ r.support, z ≠ x.val → z ≠ y.val → z ∈ R := by
  let T := insert x.val (insert y.val R)
  have inc : T ⊆ C := Set.insert_subset x.property (Set.insert_subset y.property sub)
  let X : T := ⟨x.val, Or.inl rfl⟩
  let Y : T := ⟨y.val, Or.inr (Or.inl rfl)⟩
  obtain ⟨r, hr, lr⟩ := trimTerminalPath T (x := X) (y := Y)
    (fun u h => Subtype.ext (congrArg (fun w : C => w.val) (atA ⟨u.val, inc u.property⟩ h)))
    (fun u h => Subtype.ext (congrArg (fun w : C => w.val) (atB ⟨u.val, inc u.property⟩ h))) p hp lo inside
  let f := Embedding.induce (G := G) T
  have all (z : V) (hz : z ∈ (r.map f.toHom).support) : z ∈ T := by
    rw [Walk.support_map] at hz
    obtain ⟨w, _, eq⟩ := List.mem_map.mp hz
    change w.val = z at eq
    exact eq ▸ w.property
  exact ⟨r.map f.toHom, hr.map f.injective,
    (congrArg (· + 2) (Walk.length_map f.toHom r)).trans lr,
    fun z hz zx zy => ((all z hz).resolve_left zx).resolve_left zy⟩

/-- Terminal paths in parallel inner components yield a cycle four edges
shorter than their total: both copies of the two shared end edges drop out. -/
theorem parallelRegionCycle {V : Type*} {G : SimpleGraph V} {a b : V} {C R S : Set V} {x y : C}
    (atA : ∀ u : C, G.Adj a u.val → u = x) (atB : ∀ u : C, G.Adj b u.val → u = y)
    (rr : R ⊆ C) (ss : S ⊆ C) (dis : Disjoint R S) (p q : G.Walk a b) (hp : p.IsPath) (hq : q.IsPath)
    (lp : 2 ≤ p.length) (lq : 2 ≤ q.length) (large : 7 ≤ p.length + q.length)
    (pc : ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ insert x.val (insert y.val R))
    (qc : ∀ z ∈ q.support, z ≠ a → z ≠ b → z ∈ insert x.val (insert y.val S)) :
    ∃ c : G.Walk x.val x.val, c.IsCycle ∧ c.length + 4 = p.length + q.length := by
  obtain ⟨r, hr, lr, ir⟩ := trimInRegion atA atB rr p hp lp pc
  obtain ⟨s, hs, ls, is⟩ := trimInRegion atA atB ss q hq lq qc
  obtain ⟨c, hc, lc⟩ := joinTerminalPaths r s hr hs (by
    intro z zr zs
    by_contra! ne
    exact Set.disjoint_left.mp dis (ir z zr ne.1 ne.2) (is z zs ne.1 ne.2)) (by omega)
  exact ⟨c, hc, by omega⟩

/-- A common neighbor outside a simple path replaces four edges by two,
inside the same specified set. -/
theorem shortenByTwo {V : Type*} {G : SimpleGraph V} {a b z : V} {T : Set V}
    (p : G.Walk a b) (hp : p.IsPath) (inside : ∀ u ∈ p.support, u ≠ a → u ≠ b → u ∈ T)
    {i j : ℕ} (span : j = i + 4) (hi : j ≤ p.length) (zt : z ∈ T) (fresh : z ∉ p.support)
    (ei : G.Adj z (p.getVert i)) (ej : G.Adj z (p.getVert j)) :
    ∃ q : G.Walk a b, q.IsPath ∧ q.length + 2 = p.length ∧
      ∀ u ∈ q.support, u ≠ a → u ≠ b → u ∈ T := by
  let r : G.Walk (p.getVert i) (p.getVert j) := .cons ei.symm (.cons ej .nil)
  have ne : p.getVert i ≠ p.getVert j := fun h => by
    have := hp.getVert_injOn (by change i ≤ p.length; omega) hi h
    omega
  have mem {u} (hu : u ∈ r.support) : u = p.getVert i ∨ u = z ∨ u = p.getVert j := by simpa [r] using hu
  obtain ⟨q, hq, lq, mq⟩ := (replaceSegment p hp (by omega : i < j) hi r
    (by simp [r, Walk.cons_isPath_iff, ei.ne.symm, ej.ne, ne])
    (by intro u hu ui uj; rcases mem hu with h | rfl | h; exact (ui h).elim; exact fresh; exact (uj h).elim)).1
  have rl : r.length = 2 := rfl
  refine ⟨q, hq, by omega,?_⟩
  intro u hu ua ub
  rcases mq u hu with h | h
  · exact inside u h ua ub
  · rcases mem h with rfl | rfl | rfl
    · exact inside _ (p.getVert_mem_support _) ua ub
    · exact zt
    · exact inside _ (p.getVert_mem_support _) ua ub

/-- A 19-edge route through a region with two ports needs six unused vertices
in that same region. Only the degrees of the interior path vertices matter. -/
theorem nineteenLocalSize {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {C R : Set V} {x y : C}
    (atA : ∀ i : C, G.Adj a i.val → i = x) (atB : ∀ i : C, G.Adj b i.val → i = y)
    (sub : R ⊆ C) (p : G.Walk a b) (hp : p.IsPath) (pl : p.length = 19)
    (inside : ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ insert x.val (insert y.val R))
    (closed : ∀ u ∈ R, ∀ z, G.Adj u z → z ∈ R ∨ z ∈ p.support)
    (floor : ∀ u ∈ R, 3 ≤ G.degree u)
    (none : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (allowed : ∀ q : G.Walk a b, q.IsPath → 2 ≤ q.length → q.length ≤ 20 →
      (∀ z ∈ q.support, z ≠ a → z ≠ b → z ∈ C) →
      q.length = 9 ∨ q.length = 13 ∨ q.length = 17 ∨ q.length = 19) :
    (6 ≤ {z | z ∈ R ∧ z ∉ p.support}.ncard ∧ 22 ≤ R.ncard) ∧
    ((¬ ∃ q : G.Walk a b, q.IsPath ∧ q.length = 17 ∧
      ∀ z ∈ q.support, z ≠ a → z ≠ b → z ∈ insert x.val (insert y.val R)) → 24 ≤ R.ncard) := by
  classical
  let v := p.getVert
  let F := {z | z ∈ R ∧ z ∉ p.support}
  have inc := Set.insert_subset x.property (Set.insert_subset y.property sub)
  have pc (z) (h : z ∈ p.support) (za : z ≠ a) (zb : z ≠ b) := inc (inside z h za zb)
  have inj {i j : ℕ} (hi : i ≤ 19) (hj : j ≤ 19) (h : v i = v j) : i = j :=
    hp.getVert_injOn (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) h
  have step (i : ℕ) (hi : i < 19) : G.Adj (v i) (v (i + 1)) := p.adj_getVert_succ (by omega)
  have first : v 0 = a := p.getVert_zero
  have last : v 19 = b := pl ▸ p.getVert_length
  have middle {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ 18) : v i ∈ insert x.val (insert y.val R) :=
    inside _ (p.getVert_mem_support _) (fun h => by have := inj (by omega) (by decide) (h.trans first.symm); omega)
      (fun h => by have := inj (by omega) (by decide) (h.trans last.symm); omega)
  have vx : v 1 = x.val := congrArg Subtype.val
    (atA ⟨v 1, inc (middle (by decide) (by decide))⟩ (first ▸ step 0 (by decide)))
  have vy : v 18 = y.val := congrArg Subtype.val
    (atB ⟨v 18, inc (middle (by decide) (by decide))⟩ (last ▸ (step 18 (by decide)).symm))
  have deep {i : ℕ} (lo : 2 ≤ i) (hi : i ≤ 17) : v i ∈ R := by
    rcases middle (by omega : 1 ≤ i) (by omega) with eq | eq | h
    · have := inj (by omega) (by decide) (eq.trans vx.symm)
      omega
    · have := inj (by omega) (by decide) (eq.trans vy.symm)
      omega
    · exact h
  obtain ⟨chords, spacing⟩ := nineteenSpacing p hp pl pc none allowed
  have tight (i j : ℕ) (ij : i < j) (hi : j ≤ 19) (e : G.Adj (v i) (v j)) :
      j = i + 1 ∨ (1 ≤ i ∧ j = i + 11 ∧ j ≤ 18) ∨ (i = 0 ∧ j = 19) := by
    rcases chords i j ij hi e with h | h | h
    · exact .inl h
    · by_cases li : i = 0
      · subst i
        have eq := congrArg Subtype.val (atA ⟨v j, inc (middle (by omega) (by omega))⟩ (first ▸ e))
        have := inj hi (by decide) (eq.trans vx.symm)
        omega
      by_cases hj : j = 19
      · have eq := congrArg Subtype.val (atB ⟨v i, inc (middle (by omega) (by omega))⟩ (by simpa only [hj, last] using e.symm))
        have := inj (by omega) (by decide) (eq.trans vy.symm)
        omega
      exact .inr (.inl ⟨by omega, h, by omega⟩)
    · exact .inr (.inr h)
  have extra (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 17)
      (clean : ∀ j ≤ 19, G.Adj (v m) (v j) → j + 1 = m ∨ j = m + 1) : ∃ z ∈ F, G.Adj z (v m) := by
    by_contra! fail
    have mr := deep hm hm'
    have cap : G.neighborFinset (v m) ⊆ {v (m-1), v (m + 1)} := by
      intro z hz
      have edge := (G.mem_neighborFinset ..).mp hz
      have onp : z ∈ p.support := by
        rcases closed _ mr _ edge with h | h
        · by_contra no
          exact fail z (show z ∈ F from ⟨h, no⟩) edge.symm
        · exact h
      obtain ⟨j, eq, hj⟩ := Walk.mem_support_iff_exists_getVert.mp onp
      change v j = z at eq
      have pos := clean j (by omega) (by rw [eq]; exact edge)
      rcases pos with e | e
      · have index : j = m-1 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact .inl (eq.symm.trans (congrArg v index))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (eq.symm.trans (congrArg v e)))
    have card := Finset.card_le_card cap
    have two := Finset.card_insert_le (v (m-1)) ({v (m + 1)} : Finset V)
    simp only [Finset.card_singleton] at two
    rw [card_neighborFinset_eq_degree] at card
    have := floor _ mr
    omega
  have size := sixOutside v F step inj none tight
    (fun z hz => spacing z (sub hz.1) hz.2)
    (fun z hz i _ eq => hz.2 (eq ▸ p.getVert_mem_support i)) extra
  have cap := detourLengthBound (C := insert x.val (insert y.val (R \ F))) p hp (by
    intro z hz za zb
    rcases inside z hz za zb with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h, fun hf => hf.2 hz⟩))
  have one := Set.ncard_insert_le x.val (insert y.val (R \ F))
  have two := Set.ncard_insert_le y.val (R \ F)
  have split := Set.ncard_sdiff_add_ncard_of_subset (show F ⊆ R from fun _ h => h.1)
  refine ⟨⟨size, by omega⟩,?_⟩
  intro no17
  have spaced (z : V) (hz : z ∈ F) (i j : ℕ) (ij : i < j) (hj : j ≤ 19)
      (ei : G.Adj z (v i)) (ej : G.Adj z (v j)) : j = i + 8 ∨ j = i + 12 := by
    rcases spacing z (sub hz.1) hz.2 i j ij hj ei ej with h | h | h
    · obtain ⟨q, hq, lq, qc⟩ := shortenByTwo p hp inside h (by omega) (Or.inr (Or.inr hz.1)) hz.2 ei ej
      exact (no17 ⟨q, hq, by omega, qc⟩).elim
    · exact .inl h
    · exact .inr h
  have eight := eightOutside v F step inj none tight spaced extra
  omega

/-- A fresh three-edge ear on the nineteen-edge path can span only three
or nine positions. Span one would increase the path to 21 and close a
32-cycle with the opposite path of length eleven. -/
theorem threeEdgeEarSpacing {V : Type*} {G : SimpleGraph V} {a b : V} {C D : Set V}
    (dis : Disjoint D C) (p w : G.Walk a b) (hp : p.IsPath) (hw : w.IsPath)
    (pl : p.length = 19) (wl : w.length = 11)
    (pc : ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ C)
    (wd : ∀ z ∈ w.support, z ≠ a → z ≠ b → z ∈ D)
    (none : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (allowed : ∀ q : G.Walk a b, q.IsPath → 2 ≤ q.length → q.length ≤ 20 →
      (∀ z ∈ q.support, z ≠ a → z ≠ b → z ∈ C) →
      q.length = 9 ∨ q.length = 13 ∨ q.length = 17 ∨ q.length = 19)
    {i j : ℕ} (ij : i < j) (jp : j ≤ p.length)
    (r : G.Walk (p.getVert i) (p.getVert j)) (hr : r.IsPath) (rl : r.length = 3)
    (fresh : ∀ z ∈ r.support, z ≠ p.getVert i → z ≠ p.getVert j → z ∉ p.support)
    (rc : ∀ z ∈ r.support, z ≠ a → z ≠ b → z ∈ C) :
    j = i + 3 ∨ j = i + 9 := by
  obtain ⟨⟨q, hq, lq, memq⟩, cycle⟩ := replaceSegment p hp ij jp r hr fresh
  have qc (z) (hz : z ∈ q.support) (za : z ≠ a) (zb : z ≠ b) :=
    (memq z hz).elim (fun h => pc z h za zb) (fun h => rc z h za zb)
  have clash := separatedSumAvoids none dis w q hw hq wd qc (k := 5) (by decide)
  have hi : q.length ≤ 20 := by norm_num [wl] at clash; omega
  have options := allowed q hq (by omega) hi qc
  obtain ⟨c, hc, lc⟩ := cycle (by omega)
  have no8 : c.length ≠ 8 := fun eq => none ⟨3, _, c, by decide, hc, eq⟩
  have no16 : c.length ≠ 16 := fun eq => none ⟨4, _, c, by decide, hc, eq⟩
  omega

/-- In a vertex-minimum biconnected counterexample, each component beyond the two
ports needs at least 22 vertices when the opposite side supplies lengths 5 and 11.
If both components have fewer than 32 vertices, parallel 19-edge paths force
at least 24 in each. The two ports and the disjoint 11-edge path give 62 overall. -/
theorem bipartiteOppositeFifty {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (block : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y)
    {a b : V} (ab : G.Adj a b) (C : Set V) (ne : C.Nonempty) (ca : a ∉ C) (cb : b ∉ C)
    (bound : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b)
    (floor : ∀ i, 3 ≤ G.degree i) (proper : C.ncard + 2 < Fintype.card V)
    (absent : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (uncov : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2^k + 1 ∧ s(a, b) ∈ c.edges)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      (∀ (z : W) (S : Set W), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
        ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, K.Adj x y) →
      ∃ (k : ℕ) (w : W) (c : K.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (bip : (G.induce C).Colorable 2) {D : Set V} (dis : Disjoint D C)
    (paths : ∀ l : ℕ, l = 5 ∨ l = 11 → ∃ p : G.Walk a b, p.IsPath ∧ p.length = l ∧
      ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ D) :
    50 ≤ C.ncard ∧ 62 ≤ Fintype.card V := by
  classical
  obtain ⟨_, ⟨x, ax, uniqueX⟩, y, byEdge, uniqueY⟩ :=
    bankTopologyUncovered G smaller absent block ab C ne ca cb bound
      (fun u _ => floor u) proper uncov
  obtain ⟨xy, _, apart⟩ := uncoveredPortsSeparated ab C ca cb x.property y.property ax byEdge absent uncov
  let P := {i : V | i ∈ C ∧ i ≠ x.val ∧ i ≠ y.val}
  have boundP (i : V) (hi : i ∈ P) (j : V) (ij : G.Adj i j) : j ∈ P ∨ j = x.val ∨ j = y.val := by
    rcases bound i hi.1 j ij with jc | rfl | rfl
    · by_cases jx : j = x.val
      · exact Or.inr (Or.inl jx)
      by_cases jy : j = y.val
      · exact Or.inr (Or.inr jy)
      · exact Or.inl ⟨jc, jx, jy⟩
    · exact (hi.2.1 (congrArg Subtype.val (uniqueX ⟨i, hi.1⟩ ij.symm))).elim
    · exact (hi.2.2 (congrArg Subtype.val (uniqueY ⟨i, hi.1⟩ ij.symm))).elim
  obtain ⟨_, gap, cert⟩ := bipartiteBankAtSixteen G block ab C ne ca cb bound floor proper absent uncov smaller bip
  obtain ⟨large, k, hk, _, p, hp, pl, pc⟩ := cert D dis (paths 5 (.inl rfl)) (paths 11 (.inr rfl))
  have k16 : 2^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have powerEven : Even (2^k : ℕ) := even_two.pow_of_ne_zero (by omega)
  have odd : ¬ Even p.length := by
    rw [pl]
    intro e
    obtain ⟨j, hj⟩ := powerEven
    obtain ⟨m, hm⟩ := e
    omega
  have no16 : ¬ ∃ c : G.Walk a a, c.IsCycle ∧ c.length = 16 := by
    rintro ⟨c, hc, lc⟩
    exact absent ⟨4, a, c, by decide, hc, lc⟩
  let route (R : Set V) (l : ℕ) := ∃ q : G.Walk a b, q.IsPath ∧ q.length = l ∧
    ∀ z ∈ q.support, z ≠ a → z ≠ b → z ∈ insert x.val (insert y.val R)
  have classify (R : Set V) (live : R.Nonempty) (rp : R ⊆ P) (conn : (G.induce R).Connected)
      (br : ∀ u ∈ R, ∀ v, G.Adj u v → v ∈ R ∨ v = x.val ∨ v = y.val) :
      32 ≤ R.ncard ∨ (route R 19 ∧ 22 ≤ R.ncard ∧ (¬ route R 17 → 24 ≤ R.ncard)) := by
    have sub : R ⊆ C := fun _ h => (rp h).1
    let T := insert x.val (insert y.val R)
    have inc : T ⊆ C := Set.insert_subset x.property (Set.insert_subset y.property sub)
    have disT := dis.mono_right inc
    obtain ⟨no5, big⟩ := (shiftExclusionsAtSixteen (a := a) (b := b) disT no16).2
      (paths 5 (.inl rfl)) (paths 11 (.inr rfl))
    rcases componentSpectrum G block ab C ca cb x.property y.property ax byEdge xy R live sub
      (fun h => (rp h).2.1 rfl) (fun h => (rp h).2.2 rfl) conn br
      (fun i hi => apart i (rp hi).1) floor absent uncov smaller with
      ⟨_, j, hj, q, hq, ql, qi⟩ | ⟨_, _, _, _, ⟨_, short⟩ | ⟨j, hj, size, q, hq, ql, qi⟩⟩
    · have j4 : 2^2 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
      have parity := bipartiteSideParity C uniqueX uniqueY bip p q hp (by omega) pc hq (by omega)
        (fun z h za zb => inc (qi z h za zb))
      exact (odd (parity.mpr (ql ▸ (even_two.pow_of_ne_zero (by omega)).add even_two))).elim
    · exact (no5 short).elim
    · have four := big j hj ⟨q, hq, ql, qi⟩
      by_cases high : 5 ≤ j
      · have largePower : 2^5 ≤ 2^j := Nat.pow_le_pow_right (by decide) high
        exact .inl (by omega)
      have index : j = 4 := by omega
      have len : q.length = 19 := by norm_num [index] at ql; exact ql
      have qc (z) (h : z ∈ q.support) (za : z ≠ a) (zb : z ≠ b) := inc (qi z h za zb)
      have allowed := shortOddDetours ab dis bip uniqueX uniqueY absent uncov q hq len qc paths
      have firstPort : x.val ∈ q.support := by
        have one := q.getVert_mem_support 1
        have ends : q.getVert 1 ≠ b := fun h => by
          have := hq.getVert_injOn (by change 1 ≤ q.length; omega) (by change q.length ≤ q.length; exact le_rfl)
            (h.trans q.getVert_length.symm)
          omega
        have edge : G.Adj a (q.getVert 1) := by simpa using q.adj_getVert_succ (i := 0) (by omega)
        have eq := congrArg Subtype.val (uniqueX ⟨_, qc _ one edge.ne.symm ends⟩ edge)
        exact eq ▸ one
      have lastPort : y.val ∈ q.support := by
        have two := q.getVert_mem_support 18
        have endb : q.getVert 19 = b := len ▸ q.getVert_length
        have edge : G.Adj b (q.getVert 18) := by
          have e : G.Adj (q.getVert 19) (q.getVert 18) := (q.adj_getVert_succ (i := 18) (by omega)).symm
          simpa only [endb] using e
        have ends : q.getVert 18 ≠ a := fun h => by
          have := hq.getVert_injOn (by change 18 ≤ q.length; omega) (by change 0 ≤ q.length; omega)
            (h.trans q.getVert_zero.symm)
          omega
        have eq := congrArg Subtype.val (uniqueY ⟨_, qc _ two ends edge.ne.symm⟩ edge)
        exact eq ▸ two
      have closed (u) (hu : u ∈ R) (z) (uz : G.Adj u z) : z ∈ R ∨ z ∈ q.support := by
        rcases br u hu z uz with h | rfl | rfl
        · exact .inl h
        · exact .inr firstPort
        · exact .inr lastPort
      have pack := nineteenLocalSize uniqueX uniqueY sub q hq len qi closed (fun u _ => floor u) absent allowed
      exact .inr ⟨⟨q, hq, len, qi⟩, pack.1.2, pack.2⟩
  have live : P.Nonempty := by
    by_contra empty
    have sub : C ⊆ {x.val, y.val} := by
      intro z zc
      by_contra! no
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at no
      exact empty ⟨z, zc, no⟩
    have cap₁ := Set.ncard_le_ncard sub
    have cap₂ := Set.ncard_insert_le x.val ({y.val} : Set V)
    rw [Set.ncard_singleton] at cap₂
    omega
  obtain ⟨R, rl, rp, rc, br⟩ := chooseConnectedRegion G P live boundP
  have rsize := classify R rl rp rc br
  have rest : (P \ R).Nonempty := by
    by_contra empty
    have eq : R = P := Set.Subset.antisymm rp (fun z hz => by
      by_contra no
      exact empty ⟨z, hz, no⟩)
    apply gap x y ax byEdge
    change (G.induce P).Connected
    rwa [← eq]
  obtain ⟨S, sl, srest, sc, bs⟩ := chooseConnectedRegion G (P \ R) rest (by
    intro i hi j ij
    rcases boundP i hi.1 j ij with jp | endpts
    · refine Or.inl ⟨jp, fun jr => ?_⟩
      rcases br j jr i ij.symm with ir | ix | iy
      · exact hi.2 ir
      · exact hi.1.2.1 ix
      · exact hi.1.2.2 iy
    · exact Or.inr endpts)
  have sp : S ⊆ P := fun _ h => (srest h).1
  have ssize := classify S sl sp sc bs
  have disRS : Disjoint R S := Set.disjoint_left.mpr fun _ hr hs => (srest hs).2 hr
  have both : R ∪ S ⊆ P := Set.union_subset rp sp
  have withoutX : x.val ∉ R ∪ S := fun h => (both h).2.1 rfl
  have withoutY : y.val ∉ R ∪ S := fun h => (both h).2.2 rfl
  have subset : insert x.val (insert y.val (R ∪ S)) ⊆ C :=
    Set.insert_subset x.property (Set.insert_subset y.property (fun _ h => (both h).1))
  have cap := Set.ncard_le_ncard subset
  rw [Set.ncard_insert_of_notMem (by simp [xy, withoutX]), Set.ncard_insert_of_notMem withoutY,
    Set.ncard_union_eq disRS] at cap
  have no17 {U T : Set V} (uc : U ⊆ C) (tc : T ⊆ C) (ut : Disjoint U T)
      (long : route T 19) : ¬ route U 17 := by
    rintro ⟨u, hu, lu, iu⟩
    obtain ⟨t, ht, lt, it⟩ := long
    obtain ⟨cycle, hc, lcycle⟩ := parallelRegionCycle uniqueX uniqueY uc tc ut u t hu ht
      (by omega) (by omega) (by omega) iu it
    exact absent ⟨5, x.val, cycle, by decide, hc, by omega⟩
  have bank : 50 ≤ C.ncard := by
    rcases rsize with hr | ⟨r19, hr, rr⟩ <;> rcases ssize with hs | ⟨s19, hs, ss⟩
    · omega
    · omega
    · omega
    · have r24 := rr (no17 (fun _ h => (rp h).1) (fun _ h => (sp h).1) disRS s19)
      have s24 := ss (no17 (fun _ h => (sp h).1) (fun _ h => (rp h).1) disRS.symm r19)
      omega
  obtain ⟨w, hw, len, wd⟩ := paths 11 (.inr rfl)
  let U : Set V := ↑w.support.toFinset
  have away : Disjoint C U := Set.disjoint_left.mpr (by
    intro z zc zu
    have onp : z ∈ w.support := by simpa [U] using zu
    exact Set.disjoint_left.mp dis (wd z onp (fun e => ca (e ▸ zc)) (fun e => cb (e ▸ zc))) zc)
  have fit := Set.ncard_le_ncard (Set.subset_univ (C ∪ U))
  rw [Set.ncard_union_eq away, Set.ncard_univ, Nat.card_eq_fintype_card] at fit
  have extra : U.ncard = 12 := by
    simp only [U, Set.ncard_coe_finset, List.toFinset_card_of_nodup hw.support_nodup, w.length_support, len]
  exact ⟨bank, by omega⟩

/-- The wide branch retains all parent assumptions and raises the required bipartite-side bound to 66. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    let n := Fintype.card V
    let covered (a b : V) := ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2^k+1 ∧ s(a,b) ∈ c.edges
    let bad (a b : V) := G.Adj a b ∧ ¬ covered a b
    let bank (a b : V) (C : Set V) := C.Nonempty ∧ a ∉ C ∧ b ∉ C ∧ C.ncard+2 < n ∧
      ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = a ∨ y = b
    let path (a b : V) (C : Set V) (l : ℕ) := ∃ p : G.Walk a b, p.IsPath ∧ p.length = l ∧
      ∀ x ∈ p.support, x ≠ a → x ≠ b → x ∈ C
    3 ≤ G.minDegree → (∃ a b, bad a b) →
    (∀ a b, bad a b → G.degree a = 3 ∧ (∀ c, bad a c → b = c) ∧
      ∃ S : Set V, a ∈ S ∧ b ∈ S ∧ (∃ x ∈ S, x ≠ a ∧ x ≠ b) ∧ (∃ y, y ∉ S) ∧
        ∀ x ∈ S, x ≠ a → x ≠ b → ∀ y ∉ S, ¬ G.Adj x y) →
    (∃ H : SimpleGraph V, H ≤ G ∧ n+7 ≤ H.edgeFinset.card ∧
      14 ≤ (Finset.univ.filter (fun v => 3 ≤ H.degree v)).card ∧
      (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
        ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, H.Adj x y) ∧ ∀ a b, H.Adj a b → covered a b) →
    (∀ a b, bad a b → ∀ C, bank a b C →
      let p := path a b
      (G.induce C).Connected ∧ (∃! x : C, G.Adj a x.val) ∧ (∃! x : C, G.Adj b x.val) ∧
      (∃ k : ℕ, 2 ≤ k ∧ p C (2^k+1)) ∧
      ((∃ k : ℕ, 2 ≤ k ∧ p C (2^k+2)) ∨ (18 ≤ C.ncard ∧
        (∀ x y : C, G.Adj a x.val → G.Adj b y.val →
          ¬(G.induce {i | i ∈ C ∧ i ≠ x.val ∧ i ≠ y.val}).Connected) ∧
        (p C 5 ∨ ∃ k : ℕ, 3 ≤ k ∧ 2*2^k+2 ≤ C.ncard ∧ p C (2^k+3)))) ∧
      (∀ D, Disjoint D C → (p D 6 → p D 10 → 17 ≤ C.ncard) ∧
        (p D 5 → p D 11 → (G.induce C).Colorable 2 → 66 ≤ C.ncard)) ∧
      (2*C.ncard+2 < n → 9 ≤ C.ncard ∧ ∃ (k s t : ℕ), 4 ≤ k ∧ 5 ≤ s ∧
        s+2 ≤ 2^(k-1) ∧ 2^(k-1)+2 ≤ t ∧ s+t = 2^k ∧ p C s ∧ p C t ∧
        ∀ D : Set V, Disjoint C D → ¬ p D s ∧ ¬ p D t)) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

/-- The bounded branch: the bipartite side has fewer than 66 vertices and
contains a 19-edge terminal path. Its chord and exterior-neighbor spacings
are prescribed, and at least six vertices of the side lie off this path. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (a b : V) (C D : Set V),
    let block {W : Type} (K : SimpleGraph W) := ∀ (z : W) (S : Set W), z ∈ S →
      (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) → ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, K.Adj x y
    let dyadic {W : Type} (K : SimpleGraph W) := ∃ (k : ℕ) (v : W) (c : K.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k
    let inside (T : Set V) (p : G.Walk a b) := ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ T
    let path (T : Set V) (l : ℕ) := ∃ p : G.Walk a b, p.IsPath ∧ p.length=l ∧ inside T p
    3 ≤ G.minDegree → block G → G.Adj a b → G.degree a=3 →
    (¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 1 ≤ k ∧ c.IsCycle ∧ c.length=2^k+1 ∧ s(a,b) ∈ c.edges) →
    a ∉ C → b ∉ C → (∀ u ∈ C, ∀ z, G.Adj u z → z ∈ C ∨ z=a ∨ z=b) →
    (G.induce C).Connected → (G.induce C).Colorable 2 →
    (∃! x : C, G.Adj a x.val) → (∃! y : C, G.Adj b y.val) →
    Disjoint D C → path D 5 → path D 11 → ¬ path D 13 →
    34 ≤ C.ncard → C.ncard < 66 →
    ((∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree → block K → dyadic K) →
      50 ≤ C.ncard ∧ 62 ≤ Fintype.card V) →
    (∀ l, 2 ≤ l → l ≤ 20 → path C l → l=9 ∨ l=13 ∨ l=17 ∨ l=19) →
    (∃ p : G.Walk a b, let v := p.getVert
      p.IsPath ∧ p.length=19 ∧ inside C p ∧
      6 ≤ {z | z ∈ C ∧ z ∉ p.support}.ncard ∧
      (∀ i j : ℕ, i < j → j ≤ 19 → G.Adj (v i) (v j) →
        j=i+1 ∨ j=i+11 ∨ (i=0 ∧ j=19)) ∧
      (∀ z ∈ C, z ∉ p.support → ∀ i j : ℕ, i < j → j ≤ 19 →
        G.Adj z (v i) → G.Adj z (v j) → j=i+4 ∨ j=i+8 ∨ j=i+12) ∧
      (∀ i j, i < j → j ≤ 19 → ∀ r : G.Walk (v i) (v j), r.IsPath → r.length=3 →
        (∀ z ∈ r.support, z ≠ v i → z ≠ v j → z ∉ p.support ∧ z ∈ C) → j=i+3 ∨ j=i+9)) →
    dyadic G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2.H2 := by
  intro wide bounded V G finite dec
  dsimp only
  intro low existsBad ports spanning banks
  classical
  by_contra absent
  let path (a b : V) (C : Set V) (l : ℕ) := ∃ p : G.Walk a b, p.IsPath ∧ p.length=l ∧
    ∀ z ∈ p.support, z ≠ a → z ≠ b → z ∈ C
  let bank (a b : V) (C : Set V) := C.Nonempty ∧ a ∉ C ∧ b ∉ C ∧ C.ncard+2 < Fintype.card V ∧
    ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y=a ∨ y=b
  let bad (a b : V) := G.Adj a b ∧ ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v),
    1 ≤ k ∧ c.IsCycle ∧ c.length=2^k+1 ∧ s(a,b) ∈ c.edges
  have strengthen (a b : V) (ab : bad a b) (C : Set V) (good : bank a b C)
      (D : Set V) (dis : Disjoint D C) (five : path a b D 5) (eleven : path a b D 11)
      (bip : (G.induce C).Colorable 2) : 66 ≤ C.ncard := by
    by_contra! small
    obtain ⟨connected,pu,pv,⟨j,hj,r,hr,rl,rc⟩,spectrum,est,_⟩ := banks a b ab C good
    obtain ⟨live,ca,cb,proper,bound⟩ := good
    obtain ⟨x,ax,ux⟩ := pu
    obtain ⟨y,byEdge,uy⟩ := pv
    have large := (est D dis).2 five eleven bip
    have no16 : ¬ ∃ c : G.Walk a a, c.IsCycle ∧ c.length=16 := by
      rintro ⟨c,h,l⟩
      exact absent ⟨4,a,c,by decide,h,l⟩
    obtain ⟨_,altern⟩ := bankAtSixteen (b := b) dis no16 (spectrum.imp_right (fun h => ⟨h.1,h.2.2⟩))
    rcases altern five eleven with ⟨k,hk,q,hq,ql,qc⟩ | ⟨_,k,hk,half,p,hp,pl,pc⟩
    · have jp : 2^2 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
      have kp : 2^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
      have je : Even (2^j : ℕ) := even_two.pow_of_ne_zero (by omega)
      have odd : ¬ Even r.length := by simpa only [rl,Nat.even_add_one,not_not] using je
      have parity := bipartiteSideParity C ux uy bip r q hr (by omega) rc hq (by omega) qc
      exact odd (parity.mpr (ql ▸ (even_two.pow_of_ne_zero (by omega)).add even_two))
    · have four : k=4 := by
        by_contra nk
        have kp : 2^5 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have len : p.length=19 := by norm_num [four] at pl; exact pl
      have opp (l : ℕ) (h : l=5 ∨ l=11) : path a b D l := by
        rcases h with rfl | rfl <;> assumption
      have allowed := shortOddDetours ab.1 dis bip ux uy absent ab.2 p hp len pc opp
      obtain ⟨chords,spacing⟩ := nineteenSpacing p hp len pc absent allowed
      have add := (nineteenLocalSize (R := C) ux uy (Set.Subset.rfl) p hp len
        (fun z h za zb => Or.inr (.inr (pc z h za zb))) (by
          intro u hu z adj
          rcases bound u hu z adj with inC | rfl | rfl
          · exact .inl inC
          · exact .inr p.start_mem_support
          · exact .inr p.end_mem_support)
        (fun u _ => low.trans (G.minDegree_le_degree u)) absent allowed).1.1
      obtain ⟨B,leB,_,_,bicon,_⟩ := spanning
      have block (z : V) (S : Set V) (zs : z ∈ S) (inside : ∃ x ∈ S, x ≠ z) (out : ∃ y, y ∉ S) :
          ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y := by
        obtain ⟨x,xs,xz,y,ys,edge⟩ := bicon z S zs inside out
        exact ⟨x,xs,xz,y,ys,leB edge⟩
      have no13 : ¬ path a b D 13 := by
        rintro ⟨w,hw,wl,wd⟩
        have clash := separatedSumAvoids absent dis w p hw hp wd pc (k := 5) (by decide)
        norm_num [wl,len] at clash
      apply absent
      exact bounded V G a b C D low block ab.1 (ports a b ab).1 ab.2 ca cb bound connected bip
        ⟨x,ax,ux⟩ ⟨y,byEdge,uy⟩ dis five eleven no13 large small
        (fun smaller => bipartiteOppositeFifty G block ab.1 C live ca cb bound
          (fun u => low.trans (G.minDegree_le_degree u)) proper absent ab.2 smaller bip dis opp)
        (by rintro l lo hi ⟨w,hw,rfl,wd⟩; exact allowed w hw lo hi wd)
        ⟨p,hp,len,pc,add,chords,spacing,by
          intro i j ij hi t ht lt fresh
          obtain ⟨w,hw,wl,wd⟩ := eleven
          apply threeEdgeEarSpacing dis p w hp hw len wl pc wd absent allowed ij (by omega) t ht lt
            (fun z h zi zj => (fresh z h zi zj).1)
          intro z hz za zb
          by_cases ei : z = p.getVert i
          · exact pc _ (ei ▸ p.getVert_mem_support _) za zb
          by_cases ej : z = p.getVert j
          · exact pc _ (ej ▸ p.getVert_mem_support _) za zb
          exact (fresh z hz ei ej).2⟩
  apply absent
  apply wide V G low existsBad ports spanning
  intro a b ab C good
  obtain ⟨conn,ax,byEdge,route,spec,est,small⟩ := banks a b ab C good
  exact ⟨conn,ax,byEdge,route,spec,fun D dis =>
    ⟨(est D dis).1,strengthen a b ab C good D dis⟩,small⟩

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1
