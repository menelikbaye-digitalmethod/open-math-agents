import OMAReductions.R_Erdos713_erdos_713_parts_i_R3_H3_R1
import Mathlib

open scoped Classical

namespace SimpleGraph

private theorem Walk.exists_walk_without_edge_of_subwalk {V : Type*} {G H : SimpleGraph V}
    {u v x : V} {p : G.Walk x x} (hp : p.IsTrail) {h : G.Adj u v}
    (hedge : h.toWalk.IsSubwalk p)
    (hother : ∀ e ∈ G.edgeSet, e ≠ s(u, v) → e ∈ H.edgeSet) :
    ∃ w : H.Walk v u, w.length + 1 = p.length := by
  obtain ⟨left, right, rfl⟩ := hedge
  have hn := hp.edges_nodup
  simp only [Walk.edges_append, Adj.toWalk, Walk.edges_cons, Walk.edges_nil,
    List.append_assoc, List.singleton_append] at hn
  have hleft : s(u, v) ∉ left.edges :=
    fun hmem ↦ List.disjoint_of_nodup_append hn hmem (by simp)
  have hright : s(u, v) ∉ right.edges :=
    (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  let walk := right.append left
  have htransfer : ∀ e ∈ walk.edges, e ∈ H.edgeSet := by
    intro e he
    refine hother e (walk.edges_subset_edgeSet he) ?_
    rintro rfl
    simp only [walk, Walk.edges_append] at he
    exact (List.mem_append.mp he).elim hright hleft
  refine ⟨walk.transfer H htransfer, ?_⟩
  simp [walk, Adj.toWalk]
  omega

theorem no_short_cycles_sup_edge {V : Type*} {H : SimpleGraph V} {q : ℕ} {u v : V}
    (hH : ∀ x (p : H.Walk x x), p.IsCycle → q < p.length)
    (hpath : ∀ p : H.Walk u v, q < p.length + 1) :
    ∀ x (p : (H ⊔ edge u v).Walk x x), p.IsCycle → q < p.length := by
  intro x p hp
  have hother : ∀ e ∈ (H ⊔ edge u v).edgeSet, e ≠ s(u, v) → e ∈ H.edgeSet := by
    intro e he hne
    rw [edgeSet_sup] at he
    rcases he with he | he
    · exact he
    · exact (hne (Set.mem_singleton_iff.mp (edgeSet_edge_subset he))).elim
  by_cases he : s(u, v) ∈ p.edges
  · have huv := p.adj_of_mem_edges he
    rcases (Walk.isSubwalk_toWalk_iff_mem_edges huv).mpr he with h | h
    · obtain ⟨w, hw⟩ := Walk.exists_walk_without_edge_of_subwalk hp.isTrail h hother
      simpa [hw] using hpath w.reverse
    · obtain ⟨w, hw⟩ := Walk.exists_walk_without_edge_of_subwalk hp.isTrail h
        (fun e he hne ↦ hother e he (by simpa only [Sym2.eq_swap] using hne))
      simpa [hw] using hpath w
  · have htransfer : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
      intro e hpedge
      exact hother e (p.edges_subset_edgeSet hpedge) (fun eq ↦ he (eq ▸ hpedge))
    simpa using hH x (p.transfer H htransfer) (hp.transfer htransfer)

end SimpleGraph

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Endpoints of walks of length at most `q` starting at `u`. -/
def shortWalkBall : ℕ → V → Finset V
  | 0, u => {u}
  | q + 1, u => insert u ((G.neighborFinset u).biUnion (shortWalkBall q))

theorem mem_shortWalkBall_iff {q : ℕ} {u v : V} :
    v ∈ G.shortWalkBall q u ↔ ∃ p : G.Walk u v, p.length ≤ q := by
  induction q generalizing u with
  | zero =>
    simp only [shortWalkBall, mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      exact ⟨.nil, rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons h p => simp at hp
  | succ q ih =>
    simp only [shortWalkBall, mem_insert, mem_biUnion, G.mem_neighborFinset, ih]
    constructor
    · rintro (rfl | ⟨w, huw, p, hp⟩)
      · exact ⟨.nil, Nat.zero_le _⟩
      · exact ⟨.cons huw p, Nat.succ_le_succ hp⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | cons h p => exact Or.inr ⟨_, h, p, Nat.le_of_succ_le_succ hp⟩

theorem card_shortWalkBall_le {d : ℕ} (hd : ∀ v, G.degree v ≤ d) (q : ℕ) (u : V) :
    (G.shortWalkBall q u).card ≤ ∑ i ∈ range (q + 1), d ^ i := by
  induction q generalizing u with
  | zero => simp [shortWalkBall]
  | succ q ih =>
    rw [shortWalkBall, sum_range_succ', pow_zero]
    simp only [pow_succ', ← mul_sum]
    calc
      _ ≤ ((G.neighborFinset u).biUnion (G.shortWalkBall q)).card + 1 :=
        card_insert_le _ _
      _ ≤ (G.neighborFinset u).card * (∑ i ∈ range (q + 1), d ^ i) + 1 :=
        Nat.add_le_add_right (card_biUnion_le_card_mul _ _ _ (fun v _ ↦ ih v)) _
      _ ≤ d * (∑ i ∈ range (q + 1), d ^ i) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _
          (by simpa only [G.card_neighborFinset_eq_degree] using hd u)) _

theorem exists_mem_of_card_gt_shortWalkBall_bound {d q : ℕ} (hd : ∀ v, G.degree v ≤ d)
    {s : Finset V} (hs : (∑ i ∈ range (q + 1), d ^ i) < s.card) (u : V) :
    ∃ v ∈ s, v ≠ u ∧ ∀ p : G.Walk u v, q < p.length := by
  obtain ⟨v, hv, hball⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (G.card_shortWalkBall_le hd q u) hs)
  have hlong (p : G.Walk u v) : q < p.length :=
    Nat.lt_of_not_ge (fun hp ↦ hball (G.mem_shortWalkBall_iff.mpr ⟨p, hp⟩))
  refine ⟨v, hv, ?_, hlong⟩
  rintro rfl
  exact (Nat.not_lt_zero q) (hlong .nil)

/-- A large enough vertex set contains a pair joined by no short walk. -/
theorem exists_pair_of_card_gt_shortWalkBall_bound {d q : ℕ} (hd : ∀ v, G.degree v ≤ d)
    {s : Finset V} (hs : (∑ i ∈ range (q + 1), d ^ i) < s.card) :
    ∃ u ∈ s, ∃ v ∈ s, v ≠ u ∧ ∀ p : G.Walk u v, q < p.length := by
  obtain ⟨u, hu⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hs)
  exact ⟨u, hu, G.exists_mem_of_card_gt_shortWalkBall_bound hd hs u⟩

end SimpleGraph

open Filter
open scoped BigOperators

namespace Erdos713

/-- Few vertices of degree below the threshold give a linear edge lower bound. -/
theorem four_mul_card_edgeFinset_ge_of_degree_defect
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d K : ℕ}
    (hdefect : (Finset.univ.filter fun v => G.degree v < d).card ≤ K)
    (hsize : 2 * K ≤ Fintype.card V) :
    d * Fintype.card V ≤ 4 * G.edgeFinset.card := by
  let good := Finset.univ.filter fun v => ¬ G.degree v < d
  have hpartition : (Finset.univ.filter fun v => G.degree v < d).card + good.card =
      Fintype.card V := by
    simpa only [good, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun v => G.degree v < d))
  have hgood : Fintype.card V ≤ 2 * good.card := by omega
  have hsum : d * good.card ≤ ∑ v ∈ good, G.degree v := by
    calc
      d * good.card = ∑ _v ∈ good, d := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ good, G.degree v := Finset.sum_le_sum fun v hv =>
        Nat.le_of_not_gt (Finset.mem_filter.mp hv).2
  have hs : (∑ v ∈ good, G.degree v) ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc
    d * Fintype.card V ≤ d * (2 * good.card) := Nat.mul_le_mul_left _ hgood
    _ = 2 * (d * good.card) := by ac_rfl
    _ ≤ 2 * (∑ v : V, G.degree v) := Nat.mul_le_mul_left _ (hsum.trans hs)
    _ = 4 * G.edgeFinset.card := by rw [G.sum_degrees_eq_twice_card_edges]; omega

/-- Eventual linear lower bounds with arbitrarily large slopes force divergence
after linear normalization. -/
theorem tendsto_div_natCast_atTop_of_mul_le_four_mul {ex : ℕ → ℕ}
    (hlower : ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, d * n ≤ 4 * ex n) :
    Tendsto (fun n : ℕ => (ex n : ℝ) / (n : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨d, hd⟩ := exists_nat_ge (4 * b)
  obtain ⟨N, hN⟩ := hlower d
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop N] with n hn hNn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hreal : (d : ℝ) * n ≤ 4 * (ex n : ℝ) := by exact_mod_cast hN n hNn
  apply (le_div_iff₀ hnpos).2
  have hmul := mul_le_mul_of_nonneg_right hd hnpos.le
  nlinarith only [hreal, hmul]

end Erdos713


open scoped SimpleGraph

namespace SimpleGraph

/-- An edge can be added between two vertices with spare degree capacity. -/
theorem degree_sup_edge_le_of_degree_lt {n d : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] {u v : Fin n} (hH : ∀ x, H.degree x ≤ d)
    (hu : H.degree u < d) (hv : H.degree v < d) (x : Fin n) :
    (H ⊔ edge u v).degree x ≤ d := by
  have bound_insert (y : Fin n)
      (h : (H ⊔ edge u v).neighborFinset x ⊆ insert y (H.neighborFinset x))
      (hx : H.degree x < d) : (H ⊔ edge u v).degree x ≤ d :=
    (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans hx)
  by_cases hxu : x = u
  · apply bound_insert v _ (hxu ▸ hu)
    intro y hy
    simp only [Finset.mem_insert, mem_neighborFinset] at hy ⊢
    rcases hy with h | h
    · exact Or.inr h
    · rcases ((edge_adj ..).mp h).1 with h' | h'
      · exact Or.inl h'.2
      · exact Or.inl (h'.2.trans (hxu.symm.trans h'.1))
  by_cases hxv : x = v
  · apply bound_insert u _ (hxv ▸ hv)
    intro y hy
    simp only [Finset.mem_insert, mem_neighborFinset] at hy ⊢
    rcases hy with h | h
    · exact Or.inr h
    · rcases ((edge_adj ..).mp h).1 with h' | h'
      · exact False.elim (hxu h'.1)
      · exact Or.inl h'.2
  apply (Finset.card_le_card ?_).trans (hH x)
  intro y hy
  simp only [mem_neighborFinset] at hy ⊢
  rcases hy with h | h
  · exact h
  · rcases ((edge_adj ..).mp h).1 with h' | h'
    · exact False.elim (hxu h'.1)
    · exact False.elim (hxv h'.1)

/-- A copy of a cyclic graph on `q` vertices gives a cycle of length at most `q`. -/
theorem not_isContained_of_no_short_cycles {n q : ℕ} {H : SimpleGraph (Fin n)}
    {G : SimpleGraph (Fin q)}
    (hH : ∀ (x : Fin n) (p : H.Walk x x), p.IsCycle → q < p.length)
    (hG : ¬ G.IsAcyclic) : ¬ G ⊑ H := by
  rintro ⟨f⟩
  apply hG
  intro x p hp
  have hpSize := hp.isPath_tail.length_lt
  rw [Fintype.card_fin, Walk.length_tail] at hpSize
  have hmap := hp.map (f := f.toHom) f.injective
  have hlong := hH (f x) (p.map f.toHom) hmap
  rw [Walk.length_map] at hlong
  omega

end SimpleGraph

namespace Erdos713
open SimpleGraph Finset Filter

/-- A degree-capped maximal graph of girth greater than q has at most one
bounded-size ball of vertices with spare degree. -/
theorem exists_many_edges_no_short_cycles (q d n : ℕ) :
    ∃ H : SimpleGraph (Fin n),
      (∀ x (p : H.Walk x x), p.IsCycle → q < p.length) ∧
      (2 * (∑ i ∈ range (q+2), d^i) ≤ n → d*n ≤ 4*H.edgeFinset.card) := by
  classical
  let pool := univ.filter fun H : SimpleGraph (Fin n) =>
    (∀ x, H.degree x ≤ d) ∧ (∀ x (p : H.Walk x x), p.IsCycle → q < p.length)
  have empty_mem : (⊥ : SimpleGraph (Fin n)) ∈ pool := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · intro x
      simp
    · intro x p hp
      exact (isAcyclic_bot p hp).elim
  obtain ⟨H, hH, hmax⟩ := pool.exists_max_image (fun H => H.edgeFinset.card) ⟨⊥, empty_mem⟩
  have criteria : (∀ x, H.degree x ≤ d) ∧
      (∀ x (p : H.Walk x x), p.IsCycle → q < p.length) := (mem_filter.mp hH).2
  refine ⟨H, criteria.2, fun hsize => ?_⟩
  suffices hbad : (univ.filter fun x => H.degree x < d).card ≤ ∑ i ∈ range (q+2), d^i by
    simpa only [Fintype.card_fin] using four_mul_card_edgeFinset_ge_of_degree_defect H hbad (by simpa using hsize)
  by_contra! too_many
  obtain ⟨u, hu, v, hv, hne, hfar⟩ :=
    H.exists_pair_of_card_gt_shortWalkBall_bound (q := q+1) criteria.1 too_many
  have hadj : ¬ H.Adj u v := by
    intro huv
    have h := hfar huv.toWalk
    have h1 : huv.toWalk.length = 1 := rfl
    omega
  have hjoin : H ⊔ edge u v ∈ pool := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, no_short_cycles_sup_edge criteria.2 (fun p => by have := hfar p; omega)⟩
    intro x
    convert! degree_sup_edge_le_of_degree_lt H criteria.1 (mem_filter.mp hu).2 (mem_filter.mp hv).2 x using 1
    congr!
  have bound := hmax _ hjoin
  have strict : H.edgeFinset.card < (H ⊔ edge u v).edgeFinset.card := by
    rw [H.card_edgeFinset_sup_edge hadj hne.symm]
    omega
  apply (not_le.mpr strict)
  convert! bound using 1
  congr!

/-- The extremal numbers of every finite cyclic forbidden graph grow faster
than any fixed multiple of n. The host graphs come from the preceding
maximal construction, so the assertion does not need bipartiteness. -/
theorem tendsto_extremal_div_of_cyclic {q : ℕ} (G : SimpleGraph (Fin q))
    (hg : ¬ G.IsAcyclic) :
    Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop atTop := by
  classical
  apply tendsto_div_natCast_atTop_of_mul_le_four_mul
  intro d
  refine ⟨2 * (∑ i ∈ range (q+2), d^i), fun n hn => ?_⟩
  obtain ⟨H, hlong, hcount⟩ := exists_many_edges_no_short_cycles q d n
  have hfree : G.Free H := not_isContained_of_no_short_cycles hlong hg
  have hex : H.edgeFinset.card ≤ extremalNumber n G := by
    simpa using card_edgeFinset_le_extremalNumber hfree
  exact (hcount hn).trans (Nat.mul_le_mul_left 4 hex)

end Erdos713



theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R3_H3_R1.H1 := by
  intro q G _ _ hcyc
  exact Erdos713.tendsto_extremal_div_of_cyclic G hcyc
