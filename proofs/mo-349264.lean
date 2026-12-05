import OMAStatements.S_mo_349264
import Mathlib

namespace OMA.P_mo_349264

open SimpleGraph OMA.S_mo_349264
open scoped Sym2

abbrev CompleteWalk {n : ℕ} (a b : Fin n) := (completeGraph (Fin n)).Walk a b

private theorem cost_nil {n : ℕ} (w : EdgeWeights n) (a : Fin n) :
    walkCost w (Walk.nil : CompleteWalk a a) = 0 := rfl

private theorem cost_cons {n : ℕ} (w : EdgeWeights n) {a b c : Fin n}
    (h : (completeGraph (Fin n)).Adj a b) (p : CompleteWalk b c) :
    walkCost w (p.cons h) = w s(a, b) + walkCost w p := rfl

private theorem cost_append {n : ℕ} (w : EdgeWeights n) {a b c : Fin n}
    (p : CompleteWalk a b) (q : CompleteWalk b c) :
    walkCost w (p.append q) = walkCost w p + walkCost w q := by
  simp [walkCost, Walk.edges_append]

private theorem cost_reverse {n : ℕ} (w : EdgeWeights n) {a b : Fin n}
    (p : CompleteWalk a b) : walkCost w p.reverse = walkCost w p := by
  simp [walkCost, Walk.edges_reverse]

private theorem cost_nonneg {n : ℕ} {w : EdgeWeights n} (hw : PositiveWeights w)
    {a b : Fin n} (p : CompleteWalk a b) : 0 ≤ walkCost w p := by
  induction p with
  | nil => simp [cost_nil]
  | cons h p ih => exact add_nonneg (hw _ _ h.ne).le ih

private theorem cost_pos {n : ℕ} {w : EdgeWeights n} (hw : PositiveWeights w)
    {a b : Fin n} (p : CompleteWalk a b) (hab : a ≠ b) : 0 < walkCost w p := by
  cases p with
  | nil => exact (hab rfl).elim
  | cons h p => exact add_pos_of_pos_of_nonneg (hw _ _ h.ne) (cost_nonneg hw p)

private theorem shortest_left {n : ℕ} {w : EdgeWeights n} {a b c : Fin n}
    (p : CompleteWalk a b) (q : CompleteWalk b c) (h : IsShortest w (p.append q)) :
    IsShortest w p := by
  intro r
  have hr := h (r.append q)
  simpa only [cost_append, add_le_add_iff_right] using hr

private theorem shortest_right {n : ℕ} {w : EdgeWeights n} {a b c : Fin n}
    (p : CompleteWalk a b) (q : CompleteWalk b c) (h : IsShortest w (p.append q)) :
    IsShortest w q := by
  intro r
  have hr := h (p.append r)
  simpa only [cost_append, add_le_add_iff_left] using hr

private theorem prefix_cost {n : ℕ} {w : EdgeWeights n} (hw : PositiveWeights w)
    {a b x : Fin n} (p : CompleteWalk a b) (hx : x ∈ p.support) :
    walkCost w (p.takeUntil x hx) ≤ walkCost w p ∧
      (walkCost w (p.takeUntil x hx) = walkCost w p → x = b) := by
  have heq := congrArg (walkCost w) (p.take_spec hx)
  rw [cost_append] at heq
  refine ⟨?_, ?_⟩
  · linarith [cost_nonneg hw (p.dropUntil x hx)]
  · intro h
    by_contra hne
    linarith [cost_pos hw (p.dropUntil x hx) hne]

private theorem between_vertices {n : ℕ} {w : EdgeWeights n} (hw : PositiveWeights w)
    {a b : Fin n} (p : CompleteWalk a b) {x y : Fin n}
    (hx : x ∈ p.support) (hy : y ∈ p.support) :
    ∃ q : CompleteWalk x y, walkCost w q ≤ walkCost w p ∧
      (walkCost w q = walkCost w p → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  induction p with
  | @nil a =>
    have hxa : x = a := by simpa using hx
    have hya : y = a := by simpa using hy
    subst x
    subst y
    exact ⟨Walk.nil, le_rfl, fun _ => Or.inl ⟨rfl, rfl⟩⟩
  | @cons a b c hab p ih =>
    by_cases hxa : x = a
    · subst x
      exact ⟨_, (prefix_cost hw (p.cons hab) hy).1,
        fun h => Or.inl ⟨rfl, (prefix_cost hw (p.cons hab) hy).2 h⟩⟩
    by_cases hya : y = a
    · subst y
      refine ⟨(Walk.takeUntil (p.cons hab) x hx).reverse, ?_, ?_⟩
      · rw [cost_reverse]
        exact (prefix_cost hw (p.cons hab) hx).1
      · rw [cost_reverse]
        exact fun h => Or.inr ⟨(prefix_cost hw (p.cons hab) hx).2 h, rfl⟩
    have hx' : x ∈ p.support := by simpa [Walk.support_cons, hxa] using hx
    have hy' : y ∈ p.support := by simpa [Walk.support_cons, hya] using hy
    obtain ⟨q, hq, _⟩ := ih hx' hy'
    have hs : walkCost w p < walkCost w (p.cons hab) := by
      rw [cost_cons]
      linarith [hw _ _ hab.ne]
    exact ⟨q, (hq.trans_lt hs).le, fun h => ((hq.trans_lt hs).ne h).elim⟩

private theorem endpoints_of_cost_le {n : ℕ} {w : EdgeWeights n} (hw : PositiveWeights w)
    {a b x y : Fin n} (p : CompleteWalk a b) (q : CompleteWalk x y)
    (hab : a < b) (hxy : x < y) (hx : x ∈ p.support) (hy : y ∈ p.support)
    (hq : IsShortest w q) (hle : walkCost w p ≤ walkCost w q) :
    x = a ∧ y = b := by
  obtain ⟨r, hr, heq⟩ := between_vertices hw p hx hy
  rcases heq (le_antisymm hr (hle.trans (hq r))) with h | ⟨rfl, rfl⟩
  · exact h
  · exact (hxy.asymm hab).elim

private theorem first_edge_strict {n : ℕ} {w : EdgeWeights n} (hw : PositiveWeights w)
    {a b c x : Fin n} (h : (completeGraph (Fin n)).Adj a b) (p : CompleteWalk b c)
    (hp : IsShortest w (p.cons h)) (hx : x ∈ p.support) (hxb : x ≠ b) (hxa : x ≠ a) :
    w s(a, b) < w s(a, x) := by
  let r := p.takeUntil x hx
  let s := p.dropUntil x hx
  have hsplit : (r.cons h).append s = p.cons h := by
    change (r.append s).cons h = p.cons h
    rw [p.take_spec hx]
  have hshort := shortest_left (r.cons h) s (hsplit ▸ hp)
  let edge : CompleteWalk a x := Walk.cons ((top_adj _ _).mpr hxa.symm) Walk.nil
  have hle := hshort edge
  change w s(a, b) + walkCost w r ≤ w s(a, x) + 0 at hle
  linarith [cost_pos hw r hxb.symm]

private theorem unique_order {n : ℕ} {w : EdgeWeights n} (hw : PositiveWeights w)
    {a b : Fin n} (p q : CompleteWalk a b) (hp : p.IsPath) (hq : q.IsPath)
    (hps : IsShortest w p) (hqs : IsShortest w q)
    (hmem : ∀ x : Fin n, x ∈ p.support ↔ x ∈ q.support) : p = q := by
  induction p with
  | nil =>
    exact (Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hq)).symm
  | @cons a c b hac p ih =>
    cases q with
    | nil =>
      have hnil := Walk.isPath_iff_nil.mp hp
      simp at hnil
    | @cons _ d _ had q =>
      have hcd : c = d := by
        by_contra hne
        have hc : c ∈ q.support := by
          have hc' := (hmem c).mp (by simp [Walk.support_cons, p.start_mem_support])
          simpa [Walk.support_cons, hac.ne.symm] using hc'
        have hd : d ∈ p.support := by
          have hd' := (hmem d).mpr (by simp [Walk.support_cons, q.start_mem_support])
          simpa [Walk.support_cons, had.ne.symm] using hd'
        exact (first_edge_strict hw hac p hps hd (Ne.symm hne) had.ne.symm).asymm
          (first_edge_strict hw had q hqs hc hne hac.ne.symm)
      subst d
      have hnp : a ∉ p.support := (List.nodup_cons.mp hp.support_nodup).1
      have hnq : a ∉ q.support := (List.nodup_cons.mp hq.support_nodup).1
      have hs (x : Fin n) : x ∈ p.support ↔ x ∈ q.support := by
        by_cases hxa : x = a
        · subst x
          simp [hnp, hnq]
        · simpa [Walk.support_cons, hxa] using hmem x
      have hsp : IsShortest w p := shortest_right (Walk.cons hac Walk.nil) p hps
      have hsq : IsShortest w q := shortest_right (Walk.cons had Walk.nil) q hqs
      rw [ih q hp.of_cons hq.of_cons hsp hsq hs]

private def vertices {n : ℕ} {w : EdgeWeights n} (p : ShortestPaths n w) : Finset (Fin n) :=
  p.val.2.2.support.toFinset

private theorem vertices_injective {n : ℕ} {w : EdgeWeights n} (hw : PositiveWeights w) :
    Function.Injective (vertices (w := w)) := by
  rintro ⟨⟨a, b, p⟩, hab, hp, hps⟩ ⟨⟨x, y, q⟩, hxy, hq, hqs⟩ heq
  have hmem (v : Fin n) : v ∈ p.support ↔ v ∈ q.support := by
    change p.support.toFinset = q.support.toFinset at heq
    simpa using Iff.of_eq (congrArg (fun t : Finset (Fin n) => v ∈ t) heq)
  have he : x = a ∧ y = b := by
    rcases le_total (walkCost w p) (walkCost w q) with h | h
    · exact endpoints_of_cost_le hw p q hab hxy ((hmem x).mpr q.start_mem_support)
        ((hmem y).mpr q.end_mem_support) hqs h
    · obtain ⟨h₁, h₂⟩ := endpoints_of_cost_le hw q p hxy hab
        ((hmem a).mp p.start_mem_support) ((hmem b).mp p.end_mem_support) hps h
      exact ⟨h₁.symm, h₂.symm⟩
  obtain ⟨rfl, rfl⟩ := he
  obtain rfl := unique_order hw p q hp hq hps hqs hmem
  rfl

private theorem line_weight_eq {n : ℕ} (a b : Fin n) :
    lineWeights n s(a, b) = |(a.val : ℝ) - b.val| := rfl

private theorem line_cost_ge {n : ℕ} {a b : Fin n} (p : CompleteWalk a b) :
    (b.val : ℝ) - a.val ≤ walkCost (lineWeights n) p := by
  induction p with
  | nil => simp [cost_nil]
  | @cons a b c hab p ih =>
    rw [cost_cons, line_weight_eq]
    linarith [neg_le_abs ((a.val : ℝ) - b.val)]

private theorem line_cost_eq {n : ℕ} {a b : Fin n} (p : CompleteWalk a b)
    (h : p.support.Pairwise (· < ·)) :
    walkCost (lineWeights n) p = (b.val : ℝ) - a.val := by
  induction p with
  | nil => simp [cost_nil]
  | @cons a b c hab p ih =>
    rw [Walk.support_cons, List.pairwise_cons] at h
    have hab' : a.val ≤ b.val := (h.1 _ p.start_mem_support).le
    rw [cost_cons, line_weight_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab')), ih h.2]
    ring

private theorem head_lt_last {n : ℕ} {l : List (Fin n)} (hne : l ≠ [])
    (hs : l.Pairwise (· < ·)) (hlen : 2 ≤ l.length) : l.head hne < l.getLast hne := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hlen
  · simp at hlen
  · exact (List.pairwise_cons.mp hs).1 _ (List.getLast_mem _)

private theorem two_le_vertices {n : ℕ} {w : EdgeWeights n} (p : ShortestPaths n w) :
    2 ≤ (vertices p).card := by
  rcases p with ⟨⟨a, b, p⟩, hab, -, -⟩
  change a < b at hab
  change 2 ≤ p.support.toFinset.card
  have hsub : ({a, b} : Finset (Fin n)) ⊆ p.support.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact List.mem_toFinset.mpr p.start_mem_support
    · exact List.mem_toFinset.mpr p.end_mem_support
  simpa [hab.ne] using Finset.card_le_card hsub

private def sortPath {n : ℕ} {w : EdgeWeights n} (p : ShortestPaths n w) :
    {q : ShortestPaths n (lineWeights n) // vertices q = vertices p} := by
  let l := (vertices p).sort
  have hlen : 2 ≤ l.length := by simpa [l] using two_le_vertices p
  have hne : l ≠ [] := by
    intro h
    simp [h] at hlen
  have hs : l.Pairwise (· < ·) := (vertices p).sortedLT_sort.pairwise
  have hchain : l.IsChain (completeGraph (Fin n)).Adj :=
    hs.isChain.imp (fun a b h => (top_adj a b).mpr h.ne)
  let q := Walk.ofSupport l hne hchain
  have hsupp : q.support = l := Walk.support_ofSupport hne hchain
  have hpath : q.IsPath := by
    apply Walk.IsPath.mk'
    rw [hsupp]
    exact (vertices p).sort_nodup _
  have hshort : IsShortest (lineWeights n) q := by
    intro r
    have hsorted : q.support.Pairwise (· < ·) := by simpa only [hsupp] using hs
    rw [line_cost_eq q hsorted]
    exact line_cost_ge r
  refine ⟨⟨⟨_, _, q⟩, head_lt_last hne hs hlen, hpath, hshort⟩, ?_⟩
  change q.support.toFinset = vertices p
  rw [hsupp]
  exact (vertices p).sort_toFinset _

theorem line_optimal (n : ℕ) (w : EdgeWeights n) (hw : PositiveWeights w) :
    Cardinal.mk (ShortestPaths n w) ≤ Cardinal.mk (ShortestPaths n (lineWeights n)) := by
  apply Cardinal.mk_le_of_injective (f := fun p => (sortPath p).val)
  intro p q h
  apply vertices_injective hw
  calc
    vertices p = vertices (sortPath p).val := (sortPath p).property.symm
    _ = vertices (sortPath q).val := congrArg vertices h
    _ = vertices q := (sortPath q).property

theorem line_positive (n : ℕ) : PositiveWeights (lineWeights n) := by
  intro a b hne
  rw [line_weight_eq, abs_pos]
  intro h
  have hab : a.val = b.val := by exact_mod_cast sub_eq_zero.mp h
  exact hne (Fin.ext hab)

end OMA.P_mo_349264

theorem OMA.solution : type_of% @OMA.S_mo_349264.main := by
  intro n
  exact ⟨OMA.P_mo_349264.line_positive n, OMA.P_mo_349264.line_optimal n⟩
