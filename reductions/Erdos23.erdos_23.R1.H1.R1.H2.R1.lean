import OMAReductions.R_Erdos23_erdos_23_R1_H1_R1
import Mathlib.Algebra.Order.Chebyshev

/-!
# Rooting neighborhood-cut obstructions at pentagons

Source: https://www.erdosproblems.com/23
Credit: @William7743

The parent excludes graphs admitting a homomorphism to the pentagon. In a
maximal triangle-free graph every nonedge has a common neighbor, so a failed
neighborhood cut yields a pentagon. A vertex can see at most two vertices of
this pentagon. If every vertex sees two, its neighbor pair defines a
pentagon coloring, contrary to the parent hypothesis. Incidence counting
then gives a vertex of degree less than two fifths of the order on the cycle.

The neighborhood-cut second-moment argument of Erdős, Faudree, Pach and
Spencer (How to make a graph bipartite, 1988) further restricts the density.
The two remaining cases distinguish a dominating pentagon with a vertex
seeing just one cycle vertex, and graphs in which every pentagon misses a vertex.
-/

namespace OMA.R_Erdos23_erdos_23_R1_H1_R1_H2_R1

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_R1 (same_mk)
open scoped Classical


private lemma neighborhood_count {V : Type} [Fintype V] (K : SimpleGraph V)
    (ht : K.CliqueFree 3) (v : V) :
    (K.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ K.neighborFinset v ↔ y ∈ K.neighborFinset v))).card +
      (∑ u ∈ K.neighborFinset v, K.degree u) = K.edgeFinset.card := by
  classical
  let S := K.neighborFinset v
  have no_adj {x y : V} (hx : x ∈ S) (hy : y ∈ S) : ¬ K.Adj x y := by
    intro h
    exact (K.isIndepSet_neighborSet_of_triangleFree ht v)
      (by simpa [S] using hx) (by simpa [S] using hy) h.ne h
  have incidence_disjoint : (S : Set V).PairwiseDisjoint (fun u => K.incidenceFinset u) := by
    intro x hx y hy hxy
    refine Finset.disjoint_left.mpr ?_
    intro e hx' hy'
    induction e using Sym2.ind with
    | h a b =>
      simp only [K.incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
        Sym2.mem_iff] at hx' hy'
      rcases hx'.2 with rfl | rfl <;> rcases hy'.2 with rfl | rfl
      · exact hxy rfl
      · exact no_adj hx hy hx'.1
      · exact no_adj hy hx hx'.1
      · exact hxy rfl
  have crossing_eq :
      K.edgeFinset.filter (fun e => ¬ ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) =
        S.biUnion (fun u => K.incidenceFinset u) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [Finset.mem_filter, same_mk]
      simp only [Finset.mem_biUnion, K.incidenceFinset_eq_filter, Finset.mem_filter,
        mem_edgeFinset, mem_edgeSet, Sym2.mem_iff]
      constructor
      · rintro ⟨hab, h⟩
        by_cases ha : a ∈ S
        · exact ⟨a, ha, hab, Or.inl rfl⟩
        · exact ⟨b, by tauto, hab, Or.inr rfl⟩
      · rintro ⟨u, hu, hab, rfl | rfl⟩
        · exact ⟨hab, fun h => no_adj hu (h.mp hu) hab⟩
        · exact ⟨hab, fun h => no_adj (h.mpr hu) hu hab⟩
  have crossing_count := Finset.card_biUnion incidence_disjoint
  simp only [K.card_incidenceFinset_eq_degree] at crossing_count
  change (K.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card +
      (∑ u ∈ S, K.degree u) = K.edgeFinset.card
  rw [← crossing_count, ← crossing_eq, Finset.card_filter_add_card_filter_not]

private theorem sum_neighbor_degrees {V : Type} [Fintype V] (K : SimpleGraph V) :
    (∑ v : V, ∑ u ∈ K.neighborFinset v, K.degree u) = ∑ u : V, K.degree u ^ 2 := by
  classical
  have hfilter (v : V) :
      K.neighborFinset v = univ.filter (fun u => K.Adj v u) := by
    ext u
    simp
  simp_rw [hfilter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [show ∀ v, K.Adj v u = K.Adj u v from fun v => propext ⟨K.adj_symm, K.adj_symm⟩]
  rw [← Finset.sum_filter, ← hfilter, Finset.sum_const, nsmul_eq_mul,
    K.card_neighborFinset_eq_degree, Nat.cast_id, pow_two]

private theorem card_mul_lt_of_neighbor_deg_bound {V : Type} [Fintype V] (K : SimpleGraph V)
    (n : ℕ) (hn : 0 < n) (hc : Fintype.card V = 5*n)
    (h : ∀ v : V, (∑ u ∈ K.neighborFinset v, K.degree u) + n^2 < K.edgeFinset.card) :
    (∑ u : V, K.degree u ^ 2) + (5*n)*n^2 < (5*n)*K.edgeFinset.card := by
  classical
  have hne : (univ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, hc]
    omega
  have hsum := Finset.sum_lt_sum_of_nonempty hne (fun v _ => h v)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id, Finset.card_univ, hc, sum_neighbor_degrees K] using hsum

private theorem dense_vertex {V : Type} [Fintype V] (K : SimpleGraph V)
    (n : ℕ) (hn : 0 < n) (hc : Fintype.card V = 5*n)
    (hd : 5*n^2 ≤ K.edgeFinset.card) :
    ∃ v : V, K.edgeFinset.card ≤ (∑ u ∈ K.neighborFinset v, K.degree u) + n^2 := by
  classical
  let m := K.edgeFinset.card
  let S := ∑ u : V, K.degree u ^ 2
  have hcs : (2*m)^2 ≤ (5*n)*S := by
    simpa only [K.sum_degrees_eq_twice_card_edges, Nat.cast_id, Finset.card_univ, hc, m, S] using
      (sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun u => K.degree u))
  by_contra! h
  have hbound : S + (5*n)*n^2 < (5*n)*m := card_mul_lt_of_neighbor_deg_bound K n hn hc h
  have hcsZ : (2*(m : ℤ))^2 ≤ (5*(n : ℤ))*(S : ℤ) := by exact_mod_cast hcs
  have hboundZ : (S : ℤ) + (5*(n : ℤ))*(n : ℤ)^2 < (5*(n : ℤ))*(m : ℤ) := by
    exact_mod_cast hbound
  have hpos : 0 < 5 * (n : ℤ) := by exact_mod_cast (show 0 < 5*n by omega)
  have hdZ : 5*(n : ℤ)^2 ≤ (m : ℤ) := by exact_mod_cast hd
  have hnSq : 0 ≤ (n : ℤ)^2 := sq_nonneg _
  have hprod := mul_nonneg (sub_nonneg.mpr hdZ)
    (show 0 ≤ 4*(m : ℤ) - 5*(n : ℤ)^2 by linarith)
  have hstrict := mul_lt_mul_of_pos_left hboundZ hpos
  nlinarith only [hprod, hstrict, hcsZ]

private theorem cycle_low_degree {V : Type} [Fintype V] (K : SimpleGraph V) (n : ℕ)
    (hc : Fintype.card V = 5 * n) (c : Fin 5 → V)
    (upper : ∀ v, (univ.filter (fun i : Fin 5 => K.Adj v (c i))).card ≤ 2)
    (defect : ∃ v, (univ.filter (fun i : Fin 5 => K.Adj v (c i))).card < 2) :
    ∃ i, K.degree (c i) < 2 * n := by
  classical
  let profile (v : V) := (univ.filter (fun i : Fin 5 => K.Adj v (c i))).card
  have count : (∑ i, K.degree (c i)) = ∑ v, profile v := by
    calc
      (∑ i, K.degree (c i)) = ∑ i, ∑ v, (if K.Adj v (c i) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        simp [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, K.adj_comm]
      _ = ∑ v, ∑ i, (if K.Adj v (c i) then 1 else 0) := Finset.sum_comm
      _ = ∑ v, profile v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter]
        simp [profile]
  obtain ⟨v, hv⟩ := defect
  have strict : (∑ v, profile v) < ∑ _v : V, (2 : ℕ) :=
    Finset.sum_lt_sum (fun w _ => upper w) ⟨v, mem_univ v, hv⟩
  by_contra! all_large
  have lower : (∑ _i : Fin 5, 2 * n) ≤ ∑ i, K.degree (c i) :=
    Finset.sum_le_sum fun i _ => all_large i
  simp [hc] at strict lower
  omega

private theorem common_neighbor {V : Type} (K : SimpleGraph V) (ht : K.CliqueFree 3)
    (sat : ∀ L : SimpleGraph V, K ≤ L → L.CliqueFree 3 → L = K)
    {x y : V} (hne : x ≠ y) (hn : ¬ K.Adj x y) :
    ∃ z, K.Adj x z ∧ K.Adj y z := by
  have hm : Maximal (fun L : SimpleGraph V => L.CliqueFree (2+1)) K :=
    ⟨ht, fun L hL h => (sat L h hL).le⟩
  obtain ⟨s, hx, hy, cx, cy⟩ := exists_of_maximal_cliqueFree_not_adj hm hne hn
  have h₁ := cx.card_eq
  rw [card_insert_of_notMem hx] at h₁
  obtain ⟨z, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
  have xz : x ≠ z := by simpa using hx
  have yz : y ≠ z := by simpa using hy
  exact ⟨z, cx.1 (by simp) (by simp) xz, cy.1 (by simp) (by simp) yz⟩

private theorem pentagon_of_failed_cut {V : Type} [Fintype V] (K : SimpleGraph V)
    (ht : K.CliqueFree 3) (sat : ∀ L : SimpleGraph V, K ≤ L → L.CliqueFree 3 → L = K)
    (v : V) (bad : 0 < (K.edgeFinset.filter (fun e =>
      ∀ x ∈ e, ∀ y ∈ e, (x ∈ K.neighborFinset v ↔ y ∈ K.neighborFinset v))).card) :
    ∃ c : Fin 5 → V, c 0 = v ∧ ∀ i, K.Adj (c i) (c (i+1)) := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp bad
  induction e using Sym2.ind with
  | h x y =>
    obtain ⟨adj, side⟩ := Finset.mem_filter.mp he
    have xy : K.Adj x y := by simpa using adj
    have same := (OMA.R_Erdos23_erdos_23_R1.same_mk _ x y).mp side
    simp only [mem_neighborFinset] at same
    have nx : ¬ K.Adj v x := fun h =>
      ht _ (is3Clique_triple_iff.mpr ⟨h, same.mp h, xy⟩)
    have ny := mt same.mpr nx
    obtain ⟨a, va, xa⟩ := common_neighbor K ht sat (show v ≠ x by
      rintro rfl; exact ny xy) nx
    obtain ⟨b, vb, yb⟩ := common_neighbor K ht sat (show v ≠ y by
      rintro rfl; exact nx xy.symm) ny
    refine ⟨![v,a,x,y,b], rfl, ?_⟩
    intro i
    fin_cases i
    · exact va
    · exact xa.symm
    · exact xy
    · exact yb
    · exact vb.symm

private theorem pentagon_coloring {V : Type} (K : SimpleGraph V) (ht : K.CliqueFree 3)
    (c : Fin 5 → V) (cycle : ∀ i, K.Adj (c i) (c (i+1)))
    (two : ∀ v, 2 ≤ (univ.filter (fun i : Fin 5 => K.Adj v (c i))).card) :
    ∃ col : V → Fin 5, ∀ {u v}, K.Adj u v → col u = col v + 1 ∨ col v = col u + 1 := by
  let P (v : V) := univ.filter (fun i : Fin 5 => K.Adj v (c i))
  have independent (v : V) (i : Fin 5) (hi : i ∈ P v) : i+1 ∉ P v := by
    intro hj
    exact ht _ (is3Clique_triple_iff.mpr
      ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2, cycle i⟩)
  have patterns : ∀ s : Finset (Fin 5), 2 ≤ s.card → (∀ i ∈ s, i+1 ∉ s) →
      ∃ j : Fin 5, s = {j-1, j+1} := by decide
  choose col hc using fun v => patterns (P v) (two v) (independent v)
  refine ⟨col, ?_⟩
  intro u v uv
  have dis : Disjoint (P u) (P v) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact ht _ (is3Clique_triple_iff.mpr ⟨uv, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩)
  rw [hc u, hc v] at dis
  have choices : ∀ i j : Fin 5, Disjoint ({i-1, i+1} : Finset _) {j-1, j+1} →
      i = j+1 ∨ j = i+1 := by decide
  exact choices _ _ dis



private theorem pentagon_injective {V : Type} (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (c : Fin 5 → V) (cycle : ∀ i, G.Adj (c i) (c (i+1))) : Function.Injective c := by
  have far (i : Fin 5) : c i ≠ c (i+2) := by
    intro eq
    have a := cycle (i+2)
    have b := cycle (i+3)
    have d := cycle (i+4)
    have calc₅ : ∀ i : Fin 5, (i+2)+1 = i+3 ∧ (i+3)+1 = i+4 ∧ (i+4)+1 = i := by decide
    rw [(calc₅ i).1, ← eq] at a
    rw [(calc₅ i).2.1] at b
    rw [(calc₅ i).2.2] at d
    exact ht _ (is3Clique_triple_iff.mpr ⟨a,d.symm,b⟩)
  have offsets : ∀ i j : Fin 5, i=j ∨ j=i+1 ∨ j=i+2 ∨ i=j+1 ∨ i=j+2 := by decide
  intro i j eq
  rcases offsets i j with h | rfl | rfl | rfl | rfl
  · exact h
  · exact ((cycle i).ne eq).elim
  · exact (far i eq).elim
  · exact ((cycle j).ne eq.symm).elim
  · exact (far j eq.symm).elim

private theorem profile_bound {V : Type} (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (c : Fin 5 → V) (cycle : ∀ i, G.Adj (c i) (c (i+1))) (v : V) :
    (univ.filter (fun i => G.Adj v (c i))).card ≤ 2 := by
  have finite_bound : ∀ s : Finset (Fin 5), (∀ i ∈ s, i+1 ∉ s) → s.card ≤ 2 := by decide
  apply finite_bound
  intro i hi hj
  exact ht _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2, cycle i⟩)


/-- A dominating pentagon with a one-neighbor attachment. -/
def H1 : Prop := ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5*n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    3*n^2 + 3 ≤ G.edgeFinset.card → G.edgeFinset.card < 5*n^2 →
    (∑ u : V, G.degree u ^ 2) + (5*n)*n^2 < (5*n)*G.edgeFinset.card →
    ∀ c : Fin 5 ↪ V, (∀ i, G.Adj (c i) (c (i+1))) →
    (∀ v, ∃ i, G.Adj v (c i)) →
    (∃ v, (univ.filter (fun i => G.Adj v (c i))).card = 1) →
    (∃ i, G.degree (c i) < 2*n) →
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n^2

/-- Every pentagon misses a vertex, and each root lies on a pentagon with a low-degree vertex. -/
def H2 : Prop := ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5*n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    3*n^2 + 3 ≤ G.edgeFinset.card → G.edgeFinset.card < 5*n^2 →
    (∑ u : V, G.degree u ^ 2) + (5*n)*n^2 < (5*n)*G.edgeFinset.card →
    (∀ c : Fin 5 ↪ V, (∀ i, G.Adj (c i) (c (i+1))) → ∃ v, ∀ i, ¬ G.Adj v (c i)) →
    (∀ v, ∃ c : Fin 5 ↪ V, c 0 = v ∧ (∀ i, G.Adj (c i) (c (i+1))) ∧
      ∃ i, G.degree (c i) < 2*n) →
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R1_H1_R1.H2 := by
  intro dom miss n V _ hc G ht sat lower noncol
  classical
  by_contra! bad
  have : Nonempty V := by
    by_contra! h
    exact noncol ⟨fun _ => 0, fun u => isEmptyElim u⟩
  have hn : 0 < n := by have hp := Fintype.card_pos (α := V); omega
  have local_bound (v : V) : (∑ u ∈ G.neighborFinset v, G.degree u) + n^2 < G.edgeFinset.card := by
    have h := bad (G.neighborFinset v)
    have eq := neighborhood_count G ht v
    omega
  have moment := card_mul_lt_of_neighbor_deg_bound G n hn hc local_bound
  have mid : G.edgeFinset.card < 5*n^2 := by
    by_contra! hd
    obtain ⟨v,h⟩ := dense_vertex G n hn hc hd
    exact (not_le_of_gt (local_bound v)) h
  have defect (c : Fin 5 ↪ V) (cycle : ∀ i, G.Adj (c i) (c (i+1))) :
      ∃ v, (univ.filter (fun i => G.Adj v (c i))).card < 2 := by
    by_contra! all_two
    obtain ⟨col, edges⟩ := pentagon_coloring G ht c cycle all_two
    exact noncol ⟨col, fun x y h => (edges h).elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)⟩
  have low (c : Fin 5 ↪ V) (cycle : ∀ i, G.Adj (c i) (c (i+1))) :=
    cycle_low_degree G n hc c (profile_bound G ht c cycle) (defect c cycle)
  by_cases exists_dom : ∃ c : Fin 5 ↪ V, (∀ i, G.Adj (c i) (c (i+1))) ∧ ∀ v, ∃ i, G.Adj v (c i)
  · obtain ⟨c, cycle, covers⟩ := exists_dom
    obtain ⟨v,hv⟩ := defect c cycle
    obtain ⟨i, hi⟩ := covers v
    have nonzero : 0 < (univ.filter (fun j => G.Adj v (c j))).card :=
      Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨S,hS⟩ := dom n V hc G ht sat noncol lower mid moment c cycle covers
      ⟨v, by omega⟩ (low c cycle)
    exact (not_le_of_gt (bad S)) hS
  · push Not at exists_dom
    have rooted (v : V) : ∃ c : Fin 5 ↪ V, c 0 = v ∧ (∀ i, G.Adj (c i) (c (i+1))) ∧
        ∃ i, G.degree (c i) < 2*n := by
      obtain ⟨c, hv, cycle⟩ := pentagon_of_failed_cut G ht sat v (Nat.zero_lt_of_lt (bad _))
      let emb : Fin 5 ↪ V := ⟨c, pentagon_injective G ht c cycle⟩
      exact ⟨emb,hv,cycle,low emb cycle⟩
    obtain ⟨S,hS⟩ := miss n V hc G ht sat noncol lower mid moment exists_dom rooted
    exact (not_le_of_gt (bad S)) hS

end OMA.R_Erdos23_erdos_23_R1_H1_R1_H2_R1
