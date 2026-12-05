import OMAReductions.R_opg_stable_set_meeting_all_longest_directed_paths_R2
import Mathlib

/-!
# Stable transversals from vertex insertion and bipartitions

If a vertex is comparable by an arc with every vertex on a directed path
avoiding it, it can be inserted in the path. Thus the vertex together with
all its nonneighbors meets every longest path. When this set is stable we
have the required transversal. This includes orientations of complete
multipartite graphs. A separate argument chooses one part of a bipartition.
The remaining cases distinguish digraphs with and without directed triangles.
-/

namespace OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2_H2_R1

open OMA.S_opg_stable_set_meeting_all_longest_directed_paths

private lemma insert_chain {V : Type*} (R : V → V → Prop) (v : V) (xs : List V)
    (hc : xs.IsChain R) (cmp : ∀ x ∈ xs, R v x ∨ R x v) :
    ∃ ys : List V, ys.Perm (v :: xs) ∧ ys.IsChain R ∧
      ∀ y ∈ ys.head?, y = v ∨ y ∈ xs.head? := by
  induction xs with
  | nil => exact ⟨[v], .refl _, by simp, by simp⟩
  | cons x xs ih =>
    by_cases hvx : R v x
    · exact ⟨v :: x :: xs, .refl _, List.isChain_cons_cons.mpr ⟨hvx, hc⟩, by simp⟩
    · have hxv := (cmp x (by simp)).resolve_left hvx
      obtain ⟨ys, hp, hys, hhead⟩ := ih (List.isChain_cons.mp hc).2
        (fun a ha => cmp a (List.mem_cons_of_mem _ ha))
      refine ⟨x :: ys, (hp.cons x).trans (.swap _ _ _), List.isChain_cons.mpr ⟨?_, hys⟩, by simp⟩
      intro y hy
      obtain rfl | hy' := hhead y hy
      · exact hxv
      · exact (List.isChain_cons.mp hc).1 y hy'

private lemma insert_vertex {V : Type*} (D : Digraph V) {n : ℕ}
    {p : Fin (n+1) → V} (hp : IsDirectedPath D p) {v : V}
    (avoid : ∀ i, p i ≠ v) (cmp : ∀ i, D.Adj v (p i) ∨ D.Adj (p i) v) :
    ∃ q : Fin (n+2) → V, IsDirectedPath D q := by
  have hchain : (List.ofFn p).IsChain D.Adj :=
    List.isChain_ofFn.mpr (fun i hi => hp.2 ⟨i, by omega⟩)
  obtain ⟨ys, hperm, hys, _⟩ := insert_chain D.Adj v (List.ofFn p) hchain
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact cmp i)
  have hnodup : ys.Nodup := hperm.nodup_iff.mpr (List.nodup_cons.mpr
    ⟨fun h => by obtain ⟨i, hi⟩ := List.mem_ofFn.mp h; exact avoid i hi, List.nodup_ofFn.mpr hp.1⟩)
  have hlen : ys.length = n+2 := by simpa using hperm.length_eq
  let q : Fin (n+2) → V := fun i => ys[i.val]'(by omega)
  have heq : List.ofFn q = ys := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      exact List.getElem_ofFn h1
  refine ⟨q, List.nodup_ofFn.mp (heq ▸ hnodup), ?_⟩
  intro i
  exact List.isChain_iff_getElem.mp hys i.val (by omega)

private lemma insert_transversal {N : ℕ} (D : Digraph (Fin N)) (v : Fin N)
    (hs : {x | ¬ D.Adj v x ∧ ¬ D.Adj x v}.Pairwise (fun x y => ¬ D.Adj x y))
    (hl : ∀ x, ¬ D.Adj x x) :
    ∃ S : Set (Fin N), S.Pairwise (fun x y => ¬ D.Adj x y) ∧
      ∀ (n : ℕ) (p : Fin (n+1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m+1) → Fin N), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S := by
  refine ⟨_, hs, ?_⟩
  intro n p hp hmax
  by_contra! h
  have hnot (i) : ¬ (¬ D.Adj v (p i) ∧ ¬ D.Adj (p i) v) := h i
  have avoid : ∀ i, p i ≠ v := by
    rintro i hEq
    exact hnot i (by rw [hEq]; exact ⟨hl v, hl v⟩)
  obtain ⟨q, hq⟩ := insert_vertex D hp avoid (fun i => by have hi := hnot i; tauto)
  exact (Nat.not_succ_le_self n) (hmax (n+1) q hq)

private lemma bipartite_transversal {N : ℕ} (D : Digraph (Fin N)) (hl : ∀ x, ¬ D.Adj x x)
    (color : Fin N → Bool) (hc : ∀ x y, D.Adj x y → color x ≠ color y) :
    ∃ S : Set (Fin N), S.Pairwise (fun x y => ¬ D.Adj x y) ∧
      ∀ (n : ℕ) (p : Fin (n+1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m+1) → Fin N), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S := by
  by_cases arc : ∃ x y, D.Adj x y
  · obtain ⟨x,y,hxy⟩ := arc
    have hne : x ≠ y := by rintro rfl; exact hl _ hxy
    have pair : IsDirectedPath D ![x,y] := by
      constructor
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      · intro i
        fin_cases i
        exact hxy
    refine ⟨{a | color a = false}, ?_, ?_⟩
    · intro a ha b hb _ hab
      exact hc a b hab (ha.trans hb.symm)
    · intro n p hp hmax
      have hn := hmax 1 _ pair
      let i : Fin n := ⟨0, by omega⟩
      have hdiff := hc _ _ (hp.2 i)
      cases h : color (p i.castSucc) with
      | false => exact ⟨i.castSucc, h⟩
      | true =>
        refine ⟨i.succ, ?_⟩
        change color (p i.succ) = false
        cases h' : color (p i.succ) <;> simp_all
  · exact ⟨Set.univ, fun x _ y _ _ h => arc ⟨x,y,h⟩, fun _ _ _ _ => ⟨0, Set.mem_univ _⟩⟩

/-- Non-bipartite digraphs with no stable closed nonneighborhood and no directed triangle. -/
def H1 : Prop :=
  ∀ (N : ℕ) (D : Digraph (Fin N)), (∀ v, ¬ D.Adj v v) → (∃ v, Relation.TransGen D.Adj v v) →
    (∀ v, ¬ {x | ¬ D.Adj v x ∧ ¬ D.Adj x v}.Pairwise (fun x y => ¬ D.Adj x y)) →
    (¬ ∃ c : Fin N → Bool, ∀ x y, D.Adj x y → c x ≠ c y) →
    (¬ ∃ a b c, D.Adj a b ∧ D.Adj b c ∧ D.Adj c a) →
    ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n+1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m+1) → Fin N), IsDirectedPath D q → m ≤ n) → ∃ i, p i ∈ S

/-- Non-bipartite digraphs with no stable closed nonneighborhood and a directed triangle. -/
def H2 : Prop :=
  ∀ (N : ℕ) (D : Digraph (Fin N)), (∀ v, ¬ D.Adj v v) → (∃ v, Relation.TransGen D.Adj v v) →
    (∀ v, ¬ {x | ¬ D.Adj v x ∧ ¬ D.Adj x v}.Pairwise (fun x y => ¬ D.Adj x y)) →
    (¬ ∃ c : Fin N → Bool, ∀ x y, D.Adj x y → c x ≠ c y) →
    (∃ a b c, D.Adj a b ∧ D.Adj b c ∧ D.Adj c a) →
    ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n+1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m+1) → Fin N), IsDirectedPath D q → m ≤ n) → ∃ i, p i ∈ S

theorem main : H1 → H2 → OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2.H2 := by
  intro h1 h2 N D hl cyc
  by_cases h : ∃ v, {x | ¬ D.Adj v x ∧ ¬ D.Adj x v}.Pairwise (fun x y => ¬ D.Adj x y)
  · obtain ⟨v,hv⟩ := h
    exact insert_transversal D v hv hl
  push Not at h
  by_cases b : ∃ c : Fin N → Bool, ∀ x y, D.Adj x y → c x ≠ c y
  · obtain ⟨c,hc⟩ := b
    exact bipartite_transversal D hl c hc
  by_cases tri : ∃ a b c, D.Adj a b ∧ D.Adj b c ∧ D.Adj c a
  · exact h2 N D hl cyc h b tri
  · exact h1 N D hl cyc h b tri

end OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2_H2_R1
