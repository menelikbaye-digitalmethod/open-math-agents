import OMAReductions.R_erdos_1212_R1
import Mathlib

/-!
# Step erdos-1212.R1.H2: König's infinity lemma on the grid

If the component of `v` in the subgraph of the grid `ℕ × ℕ` induced by `G` is infinite, then `G`
contains a ray: an injective sequence of vertices, consecutive ones adjacent. This is König's
infinity lemma (D. König, Über eine Schlussweise aus dem Endlichen ins Unendliche, Acta Sci. Math.
(Szeged) 3 (1927)) for a locally finite graph. The proof is the usual one, keeping a finite set of
visited vertices.

1. `decomp`: a vertex `w ≠ x` reachable from `x` inside `G` while avoiding `F` is reachable from
   a neighbour `y ≠ x` of `x` while avoiding `F ∪ {x}` (cut the walk after its last visit to `x`;
   induction on the walk).
2. `step`: `x` has at most four neighbours (`adj_finite`), so if the reachable set of `x` is
   infinite, the reachable set of some neighbour, avoiding `x` as well, is infinite.
3. The ray: starting from `(v, ∅)`, `next` moves to such a neighbour and adds the current vertex to
   the visited set. Every earlier vertex is in the visited set and the current one is not, so the
   sequence is injective.
-/

namespace OMA.Erdos1212

open OMA.S_erdos_1212

/-- A move inside `G` between two vertices outside the finite set `F`. -/
def R (G : ℕ × ℕ → Prop) (F : Finset (ℕ × ℕ)) (a b : ℕ × ℕ) : Prop :=
  G a ∧ G b ∧ a ∉ F ∧ b ∉ F ∧ LatticeAdj a b

/-- The vertices reachable from `x` by such moves. -/
def A (G : ℕ × ℕ → Prop) (F : Finset (ℕ × ℕ)) (x : ℕ × ℕ) : Set (ℕ × ℕ) :=
  {w | Relation.ReflTransGen (R G F) x w}

/-- Cutting a walk from `x` after its last visit to `x`: every other reachable vertex is reached
from a neighbour of `x` without passing through `x`. -/
theorem decomp (G : ℕ × ℕ → Prop) (F : Finset (ℕ × ℕ)) (x w : ℕ × ℕ)
    (h : Relation.ReflTransGen (R G F) x w) :
    w = x ∨ ∃ y, R G F x y ∧ y ≠ x ∧ Relation.ReflTransGen (R G (insert x F)) y w := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail u w' hxu huw ih =>
    by_cases hw : w' = x
    · exact Or.inl hw
    · right
      by_cases hu : u = x
      · subst hu
        exact ⟨w', huw, hw, Relation.ReflTransGen.refl⟩
      · obtain ⟨y, hy, hyx, hyu⟩ := ih.resolve_left hu
        obtain ⟨g1, g2, f1, f2, adj⟩ := huw
        refine ⟨y, hy, hyx, hyu.tail ⟨g1, g2, ?_, ?_, adj⟩⟩
        · simp only [Finset.mem_insert, not_or]
          exact ⟨hu, f1⟩
        · simp only [Finset.mem_insert, not_or]
          exact ⟨hw, f2⟩

theorem adj_finite (x : ℕ × ℕ) : {y : ℕ × ℕ | LatticeAdj x y}.Finite := by
  apply ((Set.finite_Iic (x.1 + 1)).prod (Set.finite_Iic (x.2 + 1))).subset
  intro y hy
  change LatticeAdj x y at hy
  unfold LatticeAdj at hy
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

/-- König's step: an infinite reachable set has a neighbour of `x` whose reachable set avoiding
`x` is still infinite (the grid is locally finite). -/
theorem step (G : ℕ × ℕ → Prop) (F : Finset (ℕ × ℕ)) (x : ℕ × ℕ) (hinf : (A G F x).Infinite) :
    ∃ y, R G F x y ∧ y ≠ x ∧ (A G (insert x F) y).Infinite := by
  by_contra hno
  apply hinf
  have hsub : A G F x ⊆ {x} ∪ ⋃ y ∈ {y | R G F x y ∧ y ≠ x}, A G (insert x F) y := by
    intro w hw
    rcases decomp G F x w hw with rfl | ⟨y, hy, hyx, hyw⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_biUnion ⟨hy, hyx⟩ hyw)
  refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton x) ?_) hsub
  refine Set.Finite.biUnion ?_ fun y hy => ?_
  · exact (adj_finite x).subset fun y hy => hy.1.2.2.2.2
  · exact Set.not_infinite.mp fun hi => hno ⟨y, hy.1, hy.2, hi⟩

/-- The state of the construction: the current vertex, the visited vertices, and the invariant. -/
def St (G : ℕ × ℕ → Prop) : Type :=
  {s : (ℕ × ℕ) × Finset (ℕ × ℕ) // G s.1 ∧ s.1 ∉ s.2 ∧ (A G s.2 s.1).Infinite}

noncomputable def next (G : ℕ × ℕ → Prop) (s : St G) : St G :=
  ⟨(Classical.choose (step G s.1.2 s.1.1 s.2.2.2), insert s.1.1 s.1.2), by
    obtain ⟨hR, hne, hinf⟩ := Classical.choose_spec (step G s.1.2 s.1.1 s.2.2.2)
    refine ⟨hR.2.1, ?_, hinf⟩
    simp only [Finset.mem_insert, not_or]
    exact ⟨hne, hR.2.2.2.1⟩⟩

end OMA.Erdos1212

open OMA.Erdos1212 in
theorem OMA.solution : OMA.R_erdos_1212_R1.H2 := by
  intro G v hv hinf
  have h0 : (A G ∅ v).Infinite := by
    refine hinf.mono fun w hw => ?_
    exact Relation.ReflTransGen.mono (fun a b h => ⟨h.1, h.2.1, Finset.notMem_empty _,
      Finset.notMem_empty _, h.2.2⟩) v w hw
  let s0 : St G := ⟨(v, ∅), hv, Finset.notMem_empty _, h0⟩
  let seq : ℕ → St G := fun n => (next G)^[n] s0
  have hstep : ∀ n, R G (seq n).1.2 (seq n).1.1 (seq (n + 1)).1.1 ∧
      (seq (n + 1)).1.2 = insert (seq n).1.1 (seq n).1.2 := by
    intro n
    have e : seq (n + 1) = next G (seq n) := Function.iterate_succ_apply' (next G) n s0
    rw [e]
    exact ⟨(Classical.choose_spec (step G (seq n).1.2 (seq n).1.1 (seq n).2.2.2)).1, rfl⟩
  have hvis : ∀ n, ∀ m < n, (seq m).1.1 ∈ (seq n).1.2 := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      rw [(hstep n).2, Finset.mem_insert]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
      · exact Or.inr (ih m h)
      · exact Or.inl (h ▸ rfl)
  refine ⟨fun n => (seq n).1.1, fun m n hmn => ?_, fun n => (seq n).2.1,
    fun n => (hstep n).1.2.2.2.2⟩
  by_contra hne
  have hmn' : (seq m).1.1 = (seq n).1.1 := hmn
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h1 := hvis n m h
    rw [hmn'] at h1
    exact (seq n).2.2.1 h1
  · have h1 := hvis m n h
    rw [← hmn'] at h1
    exact (seq m).2.2.1 h1
