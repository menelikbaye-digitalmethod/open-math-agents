import OMAReductions.R_Erdos64_erdos_64_R2
import Mathlib

/-!
# A finite search for critical triangle graphs with a small dominating set

Credit: @wchen-ai. This strengthens the triangle branch of the parent reduction.
The port-neighborhood count and private triangular detours are recorded in the
problem notes. The parent reduction treats a cycle with a detour at every edge;
here an arbitrary subset of edges with outside cubic triangle vertices suffices.

For any dominating set D of at most six vertices in a graph with minimum
degree three and no four- or eight-cycle, the order is at most 336. At most
15 outside vertices see two or more members of D (a pair has at most one
common neighbor). Each remaining outside vertex is the center of a four-edge
path between distinct vertices of D whose three internal vertices lie outside D.
For a fixed unordered pair of roots, these triples meet pairwise, else two
disjoint triples yield an eight-cycle. Every center belongs to the closed
outside neighborhood of a fixed representative triple. Each of its vertices
has at most six outside neighbors, giving at most 21 centers per root pair.
Consequently the order is at most 6 + 15 + 15*21.

H1 is a finite graph search with this dominating-set certificate. H2 concerns
graphs in which every six vertices miss a vertex and all its neighbors.
Both branches also receive the port degree inequality and the exclusion of
strictly larger powers of two reached by private detours. Garcia
(arXiv:2609.04686) reports a DRAT-certified exclusion through order 23.
We do not invoke that computation in Lean. H1 still requires proof.
-/

namespace OMA.E64Domination

open SimpleGraph

theorem cycle_of_ring_list {V : Type*} {G : SimpleGraph V} (l : List V) (v : V)
    (hn : 3 ≤ l.length) (nd : l.Nodup) (head : l.head? = some v)
    (chain : (l ++ [v]).IsChain G.Adj) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = l.length := by
  have nz : l ++ [v] ≠ [] := by simp
  have fst : (l ++ [v]).head nz = v := by
    cases l with
    | nil => simp at hn
    | cons a as => simpa using head
  let p : G.Walk v v := (Walk.ofSupport (l ++ [v]) nz chain).copy fst (by simp)
  have supp : p.support = l ++ [v] := by simp [p]
  have len : p.length = l.length := by simp [p]
  refine ⟨v, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, len⟩
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ (by rw [← Walk.length_eq_zero_iff]; omega)]
  apply p.tail_support_perm_dropLast_support.nodup_iff.mpr
  simpa [supp] using nd

namespace PrivateEars
open SimpleGraph

private lemma expand_chain {I V : Type*} {G : SimpleGraph V} (p : I → V)
    (extra : I → List V) (r : I → I → Prop)
    (join : ∀ a b, r a b → ∀ tail : List V, (p b :: tail).IsChain G.Adj →
      (p a :: extra a ++ p b :: tail).IsChain G.Adj)
    (l : List I) (z : I) (h : (l ++ [z]).IsChain r) :
    (l.flatMap (fun a => p a :: extra a) ++ [p z]).IsChain G.Adj := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil =>
      simpa using join a z (by simpa using h) [] (by simp)
    | cons b tail =>
      have hab : r a b := h.rel
      have hc := ih h.of_cons
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc] at hc ⊢
      exact join a b hab _ hc

private lemma indices_chain (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    (List.finRange m ++ [0]).IsChain (fun a b : Fin m => a + 1 = b) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  have him : i < m := by simpa using hi
  rw [List.getElem_append_left (by simpa using him)]
  by_cases hs : i + 1 < m
  · rw [List.getElem_append_left (by simpa using hs)]
    simp only [List.getElem_finRange]
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt hs]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hs)]
    have hi' : i + 1 = m := by omega
    simp only [List.getElem_finRange, List.length_finRange]
    have wrap : (⟨i, him⟩ : Fin m) + 1 = 0 := by
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < m by omega), hi']
    simpa using wrap

/-- Private triangular detours on any subset of a cycle's edges give every
length between the length of the cycle and that length plus the number of detours. -/
theorem cycle_lengths {V : Type*} {G : SimpleGraph V} {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) (p : Fin m ↪ V) (base : ∀ i, G.Adj (p i) (p (i + 1)))
    (marked : Finset (Fin m)) (ear : Fin m → V)
    (distinct : Set.InjOn ear (marked : Set (Fin m)))
    (fresh : ∀ i ∈ marked, ∀ j, ear i ≠ p j)
    (detour : ∀ i ∈ marked, G.Adj (p i) (ear i) ∧ G.Adj (ear i) (p (i+1)))
    {k : ℕ} (hk : k ≤ marked.card) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length = m + k := by
  classical
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq hk
  let extra (i : Fin m) : List V := if i ∈ s then [ear i] else []
  let block (i : Fin m) := p i :: extra i
  let L := (List.finRange m).flatMap block
  have hc : (L ++ [p 0]).IsChain G.Adj := by
    apply expand_chain p extra (fun a b : Fin m => a + 1 = b) _ _ _ (indices_chain m hm)
    rintro a _ rfl tail ht
    by_cases ha : a ∈ s
    · obtain ⟨h₁,h₂⟩ := detour a (hsub ha)
      simpa [extra, ha, List.isChain_cons_cons, h₁,h₂] using ht
    · simpa [extra, ha, List.isChain_cons_cons, base] using ht
  have nd : L.Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      by_cases hi : i ∈ s
      · simpa [block, extra, hi] using (fresh i (hsub hi) i).symm
      · simp [block, extra, hi]
    · apply (List.nodup_finRange m).imp
      intro a b hab
      apply List.disjoint_left.mpr
      intro x hxa hxb
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
        simp [block, extra, ha, hb] at hxa hxb <;>
        grind [Set.InjOn]
  have lenaux (l : List (Fin m)) : (l.flatMap block).length =
      l.length + (l.filter (· ∈ s)).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases ha : a ∈ s <;>
        simp [List.flatMap_cons, block, extra, ha, ih, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm]
  have filt : ((List.finRange m).filter (· ∈ s)).length = k := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    simpa using hcard
  have hlen : L.length = m + k := by simpa [L, filt] using lenaux (List.finRange m)
  have head : L.head? = some (p 0) := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => simp [L, List.finRange_succ, block]
  obtain ⟨x,c,cyc,hlen'⟩ := cycle_of_ring_list L (p 0) (by omega) nd head hc
  exact ⟨x,c,cyc,hlen'.trans hlen⟩

private theorem uniq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (codeg : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {w a b c d : V} (hw : G.degree w = 3)
    (wa : G.Adj w a) (wb : G.Adj w b) (wc : G.Adj w c) (wd : G.Adj w d)
    (ab : G.Adj a b) (cd : G.Adj c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have align {x y z : V} (wx : G.Adj w x) (wy : G.Adj w y) (wz : G.Adj w z)
      (xy : G.Adj x y) (xz : G.Adj x z) : y = z := by
    apply Finset.card_le_one.mp (codeg w x wx.ne)
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wy, (G.mem_neighborFinset _ _).mpr xy⟩
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wz, (G.mem_neighborFinset _ _).mpr xz⟩
  by_cases hac : a = c
  · subst c; exact Or.inl ⟨rfl, align wa wb wd ab cd⟩
  by_cases had : a = d
  · subst d; exact Or.inr ⟨rfl, align wa wb wc ab cd.symm⟩
  by_cases hbc : b = c
  · subst c; exact Or.inr ⟨align wb wa wd ab.symm cd, rfl⟩
  by_cases hbd : b = d
  · subst d; exact Or.inl ⟨align wb wa wc ab.symm cd.symm, rfl⟩
  have sub : ({a,b,c,d} : Finset V) ⊆ G.neighborFinset w := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> apply (G.mem_neighborFinset _ _).mpr <;> assumption
  have count := Finset.card_le_card sub
  rw [G.card_neighborFinset_eq_degree, hw] at count
  simp [ab.ne, cd.ne, hac, had, hbc, hbd] at count

/-- In a graph with codegrees at most one, a cubic common neighbor can mark only one cycle edge. -/
theorem cubic_marks_injective {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (codeg : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (p : Fin m ↪ V) (base : ∀ i, G.Adj (p i) (p (i+1)))
    (s : Finset (Fin m)) (e : Fin m → V) (degree : ∀ i ∈ s, G.degree (e i) = 3)
    (detour : ∀ i ∈ s, G.Adj (p i) (e i) ∧ G.Adj (e i) (p (i+1))) :
    Set.InjOn e (s : Set (Fin m)) := by
  intro i hi j hj eq
  obtain ⟨ia,ib⟩ := detour i hi
  obtain ⟨ja,jb⟩ := detour j hj
  rw [←eq] at ja jb
  rcases uniq codeg (degree i hi) ia.symm ib ja.symm jb (base i) (base j) with h | h
  · exact p.injective h.1
  · have h₁ := p.injective h.1
    have h₂ := p.injective h.2
    have bad : (1 + 1 : Fin m) = 0 := add_left_cancel (a := j) (by
      calc
        j + (1+1) = (j + 1) + 1 := (add_assoc _ _ _).symm
        _ = j := by simpa only [←h₁] using h₂
        _ = j + 0 := by simp)
    have := congrArg Fin.val bad
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt (show 2 < m by omega)] at this

/-- A power of two in the interval supplied by cubic detours proves the exact cycle goal. -/
theorem power_of_cubic_marks {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (codeg : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {m : ℕ} [NeZero m] (hm : 3 ≤ m) (p : Fin m ↪ V) (base : ∀ i, G.Adj (p i) (p (i+1)))
    (s : Finset (Fin m)) (e : Fin m → V) (degree : ∀ i ∈ s, G.degree (e i) = 3)
    (fresh : ∀ i ∈ s, ∀ j, e i ≠ p j)
    (detour : ∀ i ∈ s, G.Adj (p i) (e i) ∧ G.Adj (e i) (p (i+1)))
    (hgap : ∃ k : ℕ, 2 ≤ k ∧ m ≤ 2^k ∧ 2^k ≤ m + s.card) :
    ∃ (k : ℕ) (x : V) (c : G.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
  obtain ⟨k,hk,lo,hi⟩ := hgap
  obtain ⟨x,c,cyc,len⟩ := cycle_lengths hm p base s e
    (cubic_marks_injective codeg hm p base s e degree detour) fresh detour
    (k := 2^k - m) (by omega)
  exact ⟨k,x,c,hk,cyc,by omega⟩

end PrivateEars

/- Outside intersections of the three external neighbourhoods of a triangle. -/

namespace TrianglePort

open SimpleGraph Finset
open scoped Classical

/-- The ring is given in cyclic order, with distinct vertices. -/
private theorem eight_cycle {V : Type*} {G : SimpleGraph V} (p : Fin 8 → V)
    (hinj : Function.Injective p) (step : ∀ i, G.Adj (p i) (p (i + 1))) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  apply (cycleGraph_isContained_iff (by decide : 3 ≤ 8)).mp
  refine ⟨⟨⟨p, ?_⟩, hinj⟩⟩
  intro i j h
  rcases cycleGraph_adj.mp h with h | h
  · have hi : i = j + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    exact hi ▸ (step j).symm
  · have hj : j = i + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    exact hj ▸ step i

/-- A length-two path between external neighbours of the triangle, via each of
two different outside vertices, closes to give an eight-cycle. The left summand
of the labelling is the triangle, the right summand its three external neighbours. -/
theorem eight_of_overlaps {V : Type*} {G : SimpleGraph V}
    (e : (Fin 3 ⊕ Fin 3) ↪ V)
    (tri : ∀ i j, i ≠ j → G.Adj (e (.inl i)) (e (.inl j)))
    (arm : ∀ i, G.Adj (e (.inl i)) (e (.inr i)))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {x y : V} (hx : x ∉ Set.range e) (hy : y ∉ Set.range e) (hxy : x ≠ y)
    (ix : G.Adj (e (.inr i)) x) (jx : G.Adj (e (.inr j)) x)
    (jy : G.Adj (e (.inr j)) y) (ky : G.Adj (e (.inr k)) y) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  let vs := [e (.inr i), e (.inl i), e (.inl j), e (.inl k), e (.inr k), y, e (.inr j), x]
  have ex (u) : e u ≠ x := fun h => hx ⟨u, h⟩
  have ey (u) : e u ≠ y := fun h => hy ⟨u, h⟩
  have hn : vs.Nodup := by
    simp [vs, e.injective.eq_iff, hij, hjk, hik, hjk.symm, ex, ey,
      (ey _).symm, hxy.symm]
  apply eight_cycle vs.get (List.nodup_iff_injective_get.mp hn)
  intro v
  fin_cases v
  · exact (arm i).symm
  · exact tri i j hij
  · exact tri j k hjk
  · exact arm k
  · exact ky
  · exact jy.symm
  · exact jx
  · exact ix.symm

/-- In a graph with neither a four- nor an eight-cycle, the outside
neighbourhoods of the three ports lose at most two vertices to overlap. -/
theorem union_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : (Fin 3 ⊕ Fin 3) ↪ V)
    (tri : ∀ i j, i ≠ j → G.Adj (e (.inl i)) (e (.inl j)))
    (arm : ∀ i, G.Adj (e (.inl i)) (e (.inr i)))
    (pair : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (no8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8)
    (s : Fin 3 → Finset V)
    (mem : ∀ {i x}, x ∈ s i → x ∉ Set.range e ∧ G.Adj (e (.inr i)) x) :
    (s 0).card + (s 1).card + (s 2).card ≤ (s 0 ∪ s 1 ∪ s 2).card + 2 := by
  classical
  have small {i j : Fin 3} (h : i ≠ j) : (s i ∩ s j).card ≤ 1 := by
    apply le_trans (Finset.card_le_card _) (pair (e (.inr i)) (e (.inr j))
      (fun h' => h (Sum.inr.inj (e.injective h'))))
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hi,hj⟩
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem hi).2,
      (G.mem_neighborFinset _ _).mpr (mem hj).2⟩
  have cross {x y : V} (hx : x ∈ s 0 ∩ s 2) (hy : y ∈ s 1 ∩ s 2) : x = y := by
    rcases Finset.mem_inter.mp hx with ⟨x0,x2⟩
    rcases Finset.mem_inter.mp hy with ⟨y1,y2⟩
    by_contra different
    apply no8
    exact eight_of_overlaps e tri arm (i:=0) (j:=2) (k:=1) (by decide) (by decide) (by decide)
      (mem x0).1 (mem y1).1 different (mem x0).2 (mem x2).2 (mem y2).2 (mem y1).2
  have joint : ((s 0 ∪ s 1) ∩ s 2).card ≤ 1 := by
    rw [Finset.union_inter_distrib_right]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact Finset.card_le_one.mp (small (by decide : (0 : Fin 3) ≠ 2)) _ hx _ hy
    · exact cross hx hy
    · exact (cross hy hx).symm
    · exact Finset.card_le_one.mp (small (by decide : (1 : Fin 3) ≠ 2)) _ hx _ hy
  have h01 := small (by decide : (0 : Fin 3) ≠ 1)
  have h1 := Finset.card_union_add_card_inter (s 0) (s 1)
  have h2 := Finset.card_union_add_card_inter (s 0 ∪ s 1) (s 2)
  omega

/-- The order exceeds the sum of the degrees of any three distinct
external neighbours attached to the different vertices of one triangle. -/
theorem degrees_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : (Fin 3 ⊕ Fin 3) ↪ V)
    (tri : ∀ i j, i ≠ j → G.Adj (e (.inl i)) (e (.inl j)))
    (arm : ∀ i, G.Adj (e (.inl i)) (e (.inr i)))
    (pair : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (no8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) :
    G.degree (e (.inr 0)) + G.degree (e (.inr 1)) + G.degree (e (.inr 2)) + 1 ≤
      Fintype.card V := by
  classical
  let F := Finset.univ.image e
  let S (i : Fin 3) := G.neighborFinset (e (.inr i)) \ F
  have core (w : V) : w ∈ F ↔ w ∈ Set.range e := by simp [F, Set.mem_range]
  have mem {i x} (hx : x ∈ S i) : x ∉ Set.range e ∧ G.Adj (e (.inr i)) x :=
    ⟨fun h => (Finset.mem_sdiff.mp hx).2 ((core x).mpr h),
     (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hx).1⟩
  have uniq {u v a b : V} (huv : u ≠ v) (au : G.Adj u a) (av : G.Adj v a)
      (bu : G.Adj u b) (bv : G.Adj v b) : a = b := by
    apply Finset.card_le_one.mp (pair u v huv)
    · simp [au,av]
    · simp [bu,bv]
  have inner (i : Fin 3) : G.neighborFinset (e (.inr i)) ∩ F = {e (.inl i)} := by
    ext w
    constructor
    · intro hw
      obtain ⟨ha,hf⟩ := Finset.mem_inter.mp hw
      have adj := (G.mem_neighborFinset _ _).mp ha
      obtain ⟨u,rfl⟩ := (core w).mp hf
      cases u with
      | inl j =>
        by_cases h : i = j
        · simp [h]
        · obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
            fin_cases i <;> fin_cases j <;> decide
          have nec : e (.inl i) ≠ e (.inl j) := fun eq => h (Sum.inl.inj (e.injective eq))
          have eq := uniq nec (tri i k hki.symm) (tri j k hkj.symm) (arm i) adj.symm
          exact nomatch e.injective eq
      | inr j =>
        by_cases h : i = j
        · subst j; exact (adj.ne rfl).elim
        · have nec : e (.inl i) ≠ e (.inr j) := fun eq => nomatch e.injective eq
          have eq := uniq nec (tri i j h) (arm j).symm (arm i) adj.symm
          exact nomatch e.injective eq
    · intro hw
      rw [Finset.mem_singleton.mp hw]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (arm i).symm,
        (core _).mpr ⟨_,rfl⟩⟩
  have deg (i : Fin 3) : (S i).card + 1 = G.degree (e (.inr i)) := by
    simpa only [S, inner i, Finset.card_singleton, G.card_neighborFinset_eq_degree] using
      (Finset.card_sdiff_add_card_inter (G.neighborFinset (e (.inr i))) F)
  have dis : Disjoint (S 0 ∪ S 1 ∪ S 2) F := by
    apply Finset.disjoint_left.mpr
    intro w hw hf
    rcases Finset.mem_union.mp hw with h01|h2
    · rcases Finset.mem_union.mp h01 with h|h <;> exact (mem h).1 ((core _).mp hf)
    · exact (mem h2).1 ((core _).mp hf)
  have total := Finset.card_le_univ ((S 0 ∪ S 1 ∪ S 2) ∪ F)
  rw [Finset.card_union_of_disjoint dis] at total
  have six : F.card = 6 := by simp [F, Finset.card_image_of_injective _ e.injective]
  have ub := union_bound e tri arm pair no8 S (fun h => mem h)
  have d0 := deg 0
  have d1 := deg 1
  have d2 := deg 2
  omega

/-- The degree condition supplies separate outside neighbours for any triangle. -/
theorem order_of_triangle {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (md : 3 ≤ G.minDegree)
    (pair : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a)
    (no8 : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 8) :
    10 ≤ Fintype.card V := by
  classical
  let v : Fin 3 → V := [a,b,c].get
  have hv : Function.Injective v := by
    apply List.nodup_iff_injective_get.mp
    simp [ab.ne, bc.ne, ca.ne.symm]
  have tri : ∀ i j, i ≠ j → G.Adj (v i) (v j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | exact ab | exact bc | exact ca | exact ab.symm | exact bc.symm | exact ca.symm
  let F := Finset.univ.image v
  have cardF : F.card = 3 := by simp [F, Finset.card_image_of_injective _ hv]
  have vi (i) : v i ∈ F := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have exists_port (i) : ∃ w ∉ F, G.Adj (v i) w := by
    have sub : G.neighborFinset (v i) ∩ F ⊆ F.erase (v i) := by
      intro w hw
      have ⟨hw1,hw2⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hw1).ne.symm, hw2⟩
    have room := Finset.card_le_card sub
    have er := Finset.card_erase_add_one (vi i)
    have spl := Finset.card_sdiff_add_card_inter (G.neighborFinset (v i)) F
    rw [G.card_neighborFinset_eq_degree] at spl
    have high := md.trans (G.minDegree_le_degree (v i))
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset (v i) \ F).card by omega)
    exact ⟨w,(Finset.mem_sdiff.mp hw).2,(G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw).1⟩
  choose w out arm using exists_port
  have winj : Function.Injective w := by
    intro i j eq
    by_contra ij
    obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> decide
    have a1 : v k ∈ G.neighborFinset (v i) ∩ G.neighborFinset (v j) := by
      simp [tri i k hki.symm,tri j k hkj.symm]
    have a2 : w i ∈ G.neighborFinset (v i) ∩ G.neighborFinset (v j) := by
      have aj : G.Adj (v j) (w i) := eq ▸ arm j
      simp [arm i,aj]
    exact out i ((Finset.card_le_one.mp (pair _ _ (hv.ne ij)) _ a2 _ a1) ▸ vi k)
  let e : (Fin 3 ⊕ Fin 3) ↪ V :=
    ⟨Sum.elim v w, by
      intro i j eq
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl (hv eq)
        | inr j =>
          change v i = w j at eq
          exact (out j (eq ▸ vi i)).elim
      | inr i =>
        cases j with
        | inl j =>
          change w i = v j at eq
          exact (out i (eq.symm ▸ vi j)).elim
        | inr j => exact congrArg Sum.inr (winj eq)⟩
  have count := degrees_bound e tri arm pair no8
  have h0 := md.trans (G.minDegree_le_degree (e (.inr 0)))
  have h1 := md.trans (G.minDegree_le_degree (e (.inr 1)))
  have h2 := md.trans (G.minDegree_le_degree (e (.inr 2)))
  omega

end TrianglePort

namespace DomBound
open SimpleGraph Finset

/-- Disjoint triples with the same roots form an eight-cycle. -/
theorem eight_of_disjoint_paths {V : Type*} [DecidableEq V] (G : SimpleGraph V) (R : Finset V)
    {a b x y z x' y' z' : V} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    (h : (x ∉ R ∧ y ∉ R ∧ z ∉ R ∧ x ≠ z ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z b)) (h' : (x' ∉ R ∧ y' ∉ R ∧ z' ∉ R ∧ x' ≠ z' ∧ G.Adj a x' ∧ G.Adj x' y' ∧ G.Adj y' z' ∧ G.Adj z' b))
    (dis : Disjoint ({x,y,z} : Finset V) {x',y',z'}) :
    ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 8 := by
  obtain ⟨xo,yo,zo,xz,ax,xy,yz,zb⟩ := h
  obtain ⟨xo',yo',zo',xz',ax',xy',yz',zb'⟩ := h'
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or] at dis
  let vs := [a,x,y,z,b,z',y',x']
  have nd : vs.Nodup := by
    simp [vs]
    grind [SimpleGraph.Adj.ne]
  let p : Fin 8 → V := vs.get
  have pinj : Function.Injective p := List.nodup_iff_injective_get.mp nd
  have adj : ∀ i : Fin 8, G.Adj (p i) (p (i+1)) := by
    intro i
    fin_cases i
    · exact ax
    · exact xy
    · exact yz
    · exact zb
    · exact zb'.symm
    · exact yz'.symm
    · exact xy'.symm
    · exact ax'.symm
  apply (cycleGraph_isContained_iff (by decide : 3 ≤ 8)).mp
  refine ⟨⟨⟨p,?_⟩,pinj⟩⟩
  intro i j hij
  rcases cycleGraph_adj.mp hij with hij | hij
  · have eq : i = j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp hij
    simpa only [eq] using (adj j).symm
  · have eq : j = i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp hij
    simpa only [eq] using adj i

/-- In the absence of an eight-cycle all centers for one root pair are in
the closed outside-neighborhood of a representative path's three vertices. -/
theorem centers_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) {a b : V} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    (no8 : ¬ ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 8)
    (d : ℕ) (degree : ∀ v ∉ R, (G.neighborFinset v \ R).card ≤ d)
    (C : Finset V) (witness : ∀ y ∈ C, ∃ x z, (x ∉ R ∧ y ∉ R ∧ z ∉ R ∧ x ≠ z ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z b)) :
    C.card ≤ 3 * (d+1) := by
  classical
  by_cases nonempty : C.Nonempty
  · obtain ⟨y, hy⟩ := nonempty
    obtain ⟨x,z,h⟩ := witness y hy
    let hood (v : V) := insert v (G.neighborFinset v \ R)
    have size (v : V) (hv : v ∉ R) : (hood v).card ≤ d+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (degree v hv) 1)
    have subset : C ⊆ (hood x ∪ hood y) ∪ hood z := by
      intro y' hy'
      obtain ⟨x',z',h'⟩ := witness y' hy'
      have meet : ¬ Disjoint ({x,y,z} : Finset V) {x',y',z'} :=
        fun dis => no8 (eight_of_disjoint_paths G R ha hb hab h h' dis)
      obtain ⟨v,hv,hv'⟩ := Finset.not_disjoint_iff.mp meet
      obtain ⟨_,out,_,_,_,hxy,hyz,_⟩ := h'
      have mem : y' ∈ hood v := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy,out⟩)
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hyz.symm,out⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [mem]
    have u1 := Finset.card_union_le (hood x) (hood y)
    have u2 := Finset.card_union_le (hood x ∪ hood y) (hood z)
    have cover := Finset.card_le_card subset
    obtain ⟨ox,oy,oz,_⟩ := h
    have sx := size x ox
    have sy := size y oy
    have sz := size z oz
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

end DomBound

namespace DomBound
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma two_common
    (codeg : ∀ x y, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1)
    {x y a b : V} (hab : a ≠ b) (hxa : G.Adj x a) (hya : G.Adj y a)
    (hxb : G.Adj x b) (hyb : G.Adj y b) : x = y := by
  by_contra hxy
  have sub : ({a,b} : Finset V) ⊆ G.neighborFinset x ∩ G.neighborFinset y := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [*]
  have hc := card_le_card sub
  have bound := codeg x y hxy
  simp [hab] at hc
  omega

/-- The outside neighbours of any outside vertex inject into the dominating set. -/
theorem outside_degree_le (D : Finset V)
    (codeg : ∀ x y, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1)
    (dominates : ∀ v ∉ D, ∃ d ∈ D, G.Adj v d) (v : V) (hv : v ∉ D) :
    (G.neighborFinset v \ D).card ≤ D.card := by
  classical
  let N := G.neighborFinset v \ D
  have attach (w : N) : ∃ d : D, G.Adj w.val d.val := by
    obtain ⟨d, hd, ha⟩ := dominates w (mem_sdiff.mp w.prop).2
    exact ⟨⟨d, hd⟩, ha⟩
  choose f hf using attach
  have injective : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have xadj := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp x.prop).1
    have yadj := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp y.prop).1
    have adj : G.Adj (y : V) ((f x : D) : V) := hxy ▸ hf y
    have separate : v ≠ (f x : V) := by
      intro h
      exact hv (h.symm ▸ (f x).prop)
    exact two_common G codeg separate xadj.symm yadj.symm (hf x) adj
  simpa only [Fintype.card_coe, N] using Fintype.card_le_of_injective f injective

/-- Choose two dominating-set neighbours of a heavy vertex. The unordered pair determines it. -/
theorem heavy_card_le (D : Finset V)
    (codeg : ∀ x y, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1) :
    ((univ \ D).filter (fun x => 2 ≤ (G.neighborFinset x ∩ D).card)).card ≤ D.card.choose 2 := by
  classical
  let H := (univ \ D).filter (fun x => 2 ≤ (G.neighborFinset x ∩ D).card)
  have wit (x : H) : ∃ a b : V,
      a ∈ G.neighborFinset x.val ∩ D ∧ b ∈ G.neighborFinset x.val ∩ D ∧ a ≠ b :=
    one_lt_card_iff.mp (mem_filter.mp x.prop).2
  choose a b ha hb hne using wit
  let f (x : H) : D.powersetCard 2 := ⟨{a x, b x}, by
    apply mem_powersetCard.mpr
    constructor
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_inter.mp (ha x)).2
      · exact (mem_inter.mp (hb x)).2
    · simp [hne]⟩
  have adjacent (x : H) (z : V) (hz : z ∈ (f x).val) : G.Adj x.val z := by
    change z ∈ ({a x, b x} : Finset V) at hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (ha x)).1
    · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (hb x)).1
  have injective : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have h1 : a x ∈ (f x).val := by simp [f]
    have h2 : b x ∈ (f x).val := by simp [f]
    exact two_common G codeg (hne x) (adjacent x _ h1) (adjacent y _ (he ▸ h1))
      (adjacent x _ h2) (adjacent y _ (he ▸ h2))
  simpa only [Fintype.card_coe, card_powersetCard] using Fintype.card_le_of_injective f injective

end DomBound

namespace DomAssembly
open SimpleGraph Finset
open scoped Classical

theorem dominating_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (hd : D.card ≤ 6) (md : 3 ≤ G.minDegree)
    (codeg : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (domin : ∀ x ∉ D, ∃ d ∈ D, G.Adj x d)
    (hheavy : ((univ \ D).filter (fun y => 2 ≤ (G.neighborFinset y ∩ D).card)).card ≤ D.card.choose 2)
    (centerBound : ∀ (a b : V), a ∈ D → b ∈ D → a ≠ b → ∀ C : Finset V,
      (∀ y ∈ C, ∃ x z, (x ∉ D ∧ y ∉ D ∧ z ∉ D ∧ x ≠ z ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z b)) → C.card ≤ 21) :
    Fintype.card V ≤ 336 := by
  classical
  let heavy := (univ \ D).filter (fun y => 2 ≤ (G.neighborFinset y ∩ D).card)
  let pairs := D.powersetCard 2
  let C (q : Finset V) := univ.filter fun y => ∃ a ∈ q, ∃ b ∈ q,
    a ≠ b ∧ ∃ x z, (x ∉ D ∧ y ∉ D ∧ z ∉ D ∧ x ≠ z ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z b)
  have cb (q : Finset V) (hq : q ∈ pairs) : (C q).card ≤ 21 := by
    obtain ⟨sub, size⟩ := mem_powersetCard.mp hq
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp size
    apply centerBound a b (sub (by simp)) (sub (by simp)) hab (C _)
    intro y hy
    obtain ⟨u,hu,v,hv,huv,x,z,ht⟩ := (mem_filter.mp hy).2
    have hh : (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
      simp only [mem_insert, mem_singleton] at hu hv
      grind
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨x,z,ht⟩
    · obtain ⟨hx,hy,hz,hxz,ax,xy,yz,zb⟩ := ht
      exact ⟨z,x,hz,hy,hx,hxz.symm,zb.symm,yz.symm,xy.symm,ax.symm⟩
  have cover : univ ⊆ D ∪ heavy ∪ pairs.biUnion C := by
    intro y _
    by_cases hy : y ∈ D
    · exact mem_union_left _ (mem_union_left _ hy)
    by_cases heavy_y : y ∈ heavy
    · exact mem_union_left _ (mem_union_right _ heavy_y)
    apply mem_union_right
    have small : (G.neighborFinset y ∩ D).card < 2 := by
      by_contra! h
      exact heavy_y (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hy⟩,h⟩)
    have hdeg := md.trans (G.minDegree_le_degree y)
    have split := card_sdiff_add_card_inter (G.neighborFinset y) D
    rw [G.card_neighborFinset_eq_degree] at split
    obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp (show 1 < (G.neighborFinset y \ D).card by omega)
    obtain ⟨yx,hxD⟩ := mem_sdiff.mp hx
    obtain ⟨yz,hzD⟩ := mem_sdiff.mp hz
    obtain ⟨a,ha,xa⟩ := domin x hxD
    obtain ⟨b,hb,zb⟩ := domin z hzD
    have ya : y ≠ a := fun he => hy (he ▸ ha)
    have hab : a ≠ b := by
      rintro rfl
      apply hxz
      apply card_le_one.mp (codeg y a ya)
      · exact mem_inter.mpr ⟨yx,(G.mem_neighborFinset _ _).mpr xa.symm⟩
      · exact mem_inter.mpr ⟨yz,(G.mem_neighborFinset _ _).mpr zb.symm⟩
    apply mem_biUnion.mpr
    refine ⟨{a,b},mem_powersetCard.mpr ⟨?_,by simp [hab]⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ha
      · exact (mem_singleton.mp hu) ▸ hb
    · exact ⟨a,by simp,b,by simp,hab,x,z,hxD,hy,hzD,hxz,xa.symm,
        ((G.mem_neighborFinset _ _).mp yx).symm,(G.mem_neighborFinset _ _).mp yz,zb⟩
  have upper := card_le_card cover
  have h1 := card_union_le (D ∪ heavy) (pairs.biUnion C)
  have h2 := card_union_le D heavy
  have h3 := card_biUnion_le (s := pairs) (t := C)
  have h4 : (∑ q ∈ pairs, (C q).card) ≤ pairs.card * 21 := by
    simpa [smul_eq_mul] using (sum_le_sum cb)
  have choose : D.card.choose 2 ≤ 15 := (Nat.choose_le_choose 2 hd).trans (by decide)
  have count : pairs.card ≤ 15 := by simpa [pairs] using choose
  have heavyBound : heavy.card ≤ 15 := hheavy.trans choose
  rw [card_univ] at upper
  omega

end DomAssembly

end OMA.E64Domination

namespace OMA.R_Erdos64_erdos_64_R2_H2_R2

open SimpleGraph Finset OMA.E64Domination
open scoped Classical

def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
  3 ≤ G.minDegree →
  (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
  (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
  (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
    (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
    ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
  (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
  (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2*m) ↪ Fin n,
    (∀ i, G.Adj (e i) (e (i+1))) →
    ¬ (∀ i : Fin m, G.Adj (e ⟨2*i.val,by omega⟩)
      (e ⟨2*(i+1).val,by have := (i+1).isLt; omega⟩))) →
  2*n ≤ 3*(univ.filter (fun x => G.degree x = 3)).card →
  10 ≤ n →
  (¬ ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 8) →
  (∀ e : (Fin 3 ⊕ Fin 3) ↪ Fin n,
    (∀ i j, i ≠ j → G.Adj (e (.inl i)) (e (.inl j))) →
    (∀ i, G.Adj (e (.inl i)) (e (.inr i))) →
    G.degree (e (.inr 0))+G.degree (e (.inr 1))+G.degree (e (.inr 2))+1 ≤ n) →
  (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ p : Fin m ↪ Fin n,
    (∀ i, G.Adj (p i) (p (i+1))) → ∀ (s : Finset (Fin m)) (e : Fin m → Fin n),
    (∀ i ∈ s, G.degree (e i) = 3) → (∀ i ∈ s, ∀ j, e i ≠ p j) →
    (∀ i ∈ s, G.Adj (p i) (e i) ∧ G.Adj (e i) (p (i+1))) →
    ∀ k : ℕ, 2 ≤ k → m < 2^k → m+s.card < 2^k) →
  n ≤ 336 → (∃ D : Finset (Fin n), D.card ≤ 6 ∧ ∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
  ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
  3 ≤ G.minDegree →
  (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
  (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
  (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
    (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
    ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
  (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
  (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2*m) ↪ Fin n,
    (∀ i, G.Adj (e i) (e (i+1))) →
    ¬ (∀ i : Fin m, G.Adj (e ⟨2*i.val,by omega⟩)
      (e ⟨2*(i+1).val,by have := (i+1).isLt; omega⟩))) →
  2*n ≤ 3*(univ.filter (fun x => G.degree x = 3)).card →
  10 ≤ n →
  (¬ ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 8) →
  (∀ e : (Fin 3 ⊕ Fin 3) ↪ Fin n,
    (∀ i j, i ≠ j → G.Adj (e (.inl i)) (e (.inl j))) →
    (∀ i, G.Adj (e (.inl i)) (e (.inr i))) →
    G.degree (e (.inr 0))+G.degree (e (.inr 1))+G.degree (e (.inr 2))+1 ≤ n) →
  (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ p : Fin m ↪ Fin n,
    (∀ i, G.Adj (p i) (p (i+1))) → ∀ (s : Finset (Fin m)) (e : Fin m → Fin n),
    (∀ i ∈ s, G.degree (e i) = 3) → (∀ i ∈ s, ∀ j, e i ≠ p j) →
    (∀ i ∈ s, G.Adj (p i) (e i) ∧ G.Adj (e i) (p (i+1))) →
    ∀ k : ℕ, 2 ≤ k → m < 2^k → m+s.card < 2^k) →
  (∀ D : Finset (Fin n), D.card ≤ 6 → ∃ v ∉ D, ∀ d ∈ D, ¬ G.Adj v d) →
  ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2.H2 := by
  intro bounded large n G inst md edge nbr pair cut tri ring cubic
  classical
  by_contra bad
  have no8 : ¬ ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 8 := by
    rintro ⟨v,c,cyc,hc⟩
    exact bad ⟨3,v,c,by decide,cyc,hc⟩
  obtain ⟨a,b,c,ab,bc,ca⟩ := tri
  have ht : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := ⟨a,b,c,ab,bc,ca⟩
  have horder : 10 ≤ n := by simpa using TrianglePort.order_of_triangle G md pair ab bc ca no8
  have port : ∀ e : (Fin 3 ⊕ Fin 3) ↪ Fin n,
    (∀ i j, i ≠ j → G.Adj (e (.inl i)) (e (.inl j))) →
    (∀ i, G.Adj (e (.inl i)) (e (.inr i))) →
    G.degree (e (.inr 0))+G.degree (e (.inr 1))+G.degree (e (.inr 2))+1 ≤ n := by
    intro e t ar
    simpa using TrianglePort.degrees_bound e t ar pair no8
  have gaps : ∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ p : Fin m ↪ Fin n,
    (∀ i, G.Adj (p i) (p (i+1))) → ∀ (s : Finset (Fin m)) (e : Fin m → Fin n),
    (∀ i ∈ s, G.degree (e i) = 3) → (∀ i ∈ s, ∀ j, e i ≠ p j) →
    (∀ i ∈ s, G.Adj (p i) (e i) ∧ G.Adj (e i) (p (i+1))) →
    ∀ k : ℕ, 2 ≤ k → m < 2^k → m+s.card < 2^k := by
    intro m _ hm p base s e deg ext det k hk low
    by_contra! high
    exact bad (PrivateEars.power_of_cubic_marks pair hm p base s e deg ext det ⟨k,hk,low.le,high⟩)
  by_cases small : ∃ D : Finset (Fin n), D.card ≤ 6 ∧ ∀ v ∉ D, ∃ d ∈ D, G.Adj v d
  · obtain ⟨D,hd,dom⟩ := small
    have finiteBound := DomAssembly.dominating_bound G D hd md pair dom
      (DomBound.heavy_card_le G D pair) (by
        intro a b ha hb hab C h
        apply le_trans (DomBound.centers_bound G D ha hb hab no8 D.card
          (fun v hv => DomBound.outside_degree_le G D pair dom v hv) C h)
        omega)
    exact bad (bounded n G md (fun {_ _} h => edge h) nbr pair cut ht ring cubic horder no8 port gaps (by simpa using finiteBound) ⟨D,hd,dom⟩)
  · apply bad (large n G md (fun {_ _} h => edge h) nbr pair cut ht ring cubic horder no8 port gaps ?_)
    intro D hd
    by_contra! all
    exact small ⟨D,hd,all⟩

end OMA.R_Erdos64_erdos_64_R2_H2_R2
