import FormalConjectures.ErdosProblems.«64»
import Mathlib

/-!
# Structural reduction for Erdős Problem 64

The degree count formalizes Ducoffe and Dumitru, arXiv:2609.28594,
Lemma 3.5 and Theorem 3.7. The cubic bipartite case uses parity of
neighborhood counts, length doubling, and completion by a bridge.
The quotient coloring gives an expansion inequality for independent sets.
Chevalley–Warning supplies the cut inequality for arbitrary vertex sets.
The local criticality and cycle helpers also draw on project PRs 466, 28718,
and 37036.
-/

/-
# The high-vertex contraction for Erdős Problem 64

The contraction and degree count follow Ducoffe and Dumitru, arXiv:2609.28594,
Lemma 3.5 and Theorem 3.7. Cycle lifting generalizes the equality-case construction
in the merged reduction Erdos64.erdos_64.R4.H1.R1.
-/

namespace Erdos64HighVertices

open SimpleGraph Finset
open scoped Classical

/-- A finite ring of distinct vertices gives a copy of the corresponding cycle. -/
theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

/-- Four cyclically adjacent vertices with distinct opposite pairs form a square. -/
theorem square_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  have cut := cycle_of_ring G [a,b,c,d] (by simp)
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
    (by simp [ab,bc,cd]) (by simpa using da)
  exact cut

/-- The contraction joins two high vertices with a common cubic neighbor. -/
theorem exists_high_graph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ Q : SimpleGraph {v : V // 3 < G.degree v}, ∀ x y,
      Q.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val := by
  let Q : SimpleGraph {v : V // 3 < G.degree v} := {
    Adj := fun x y => x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val
    symm := ⟨fun _ _ ⟨ne, u, deg, ux, uy⟩ => ⟨ne.symm, u, deg, uy, ux⟩⟩
    loopless := ⟨fun _ ⟨ne, _⟩ => ne rfl⟩
  }
  exact ⟨Q, fun _ _ => Iff.rfl⟩

/-- A cubic vertex with a cubic neighbor can meet at most two high vertices. -/
theorem highNeighbors_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (nbr : ∀ u, G.degree u = 3 → ∃ v, G.Adj u v ∧ G.degree v = 3)
    (u : V) (hu : G.degree u = 3) : ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card ≤ 2 := by
  obtain ⟨v, huv, hv⟩ := nbr u hu
  have hsub : ((G.neighborFinset u).filter (fun x => 3 < G.degree x)) ⊆ (G.neighborFinset u).erase v := by
    intro x hx
    obtain ⟨hux, hx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨fun e => by rw [e, hv] at hx; omega, hux⟩
  have h := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
    G.card_neighborFinset_eq_degree, hu] at h

/-- Every cycle in the high-vertex graph lifts to a cycle of twice its length. -/
theorem lift_high_cycle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (htwo : ∀ u, G.degree u = 3 → ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card ≤ 2)
    (Q : SimpleGraph {v : V // 3 < G.degree v})
    (hQ : ∀ x y, Q.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val)
    {m : ℕ} (hm : 3 ≤ m) (hc : cycleGraph m ⊑ Q) : cycleGraph (2 * m) ⊑ G := by
  let H := Finset.univ.filter (fun v : V => 3 < G.degree v)
  have htwo' (u : V) (hu : G.degree u = 3) :
      (G.neighborFinset u ∩ H).card ≤ 2 := by
    have heq : G.neighborFinset u ∩ H = ((G.neighborFinset u).filter (fun x => 3 < G.degree x)) := by
      ext v
      simp [H]
    simpa only [heq] using htwo u hu
  obtain ⟨c⟩ := hc
  let : NeZero m := ⟨by omega⟩
  have hstep : ∀ i : Fin m, Q.Adj (c i) (c (i + 1)) := by
    intro i
    apply c.toHom.map_rel'
    apply cycleGraph_adj'.mpr
    right
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hmid_ex : ∀ i : Fin m, ∃ u : V, G.degree u = 3 ∧ G.Adj u (c i).1 ∧ G.Adj u (c (i + 1)).1 :=
    fun i => ((hQ _ _).mp (hstep i)).2
  let mid : Fin m → V := fun i => Classical.choose (hmid_ex i)
  have hmid_spec : ∀ i : Fin m, G.degree (mid i) = 3 ∧ G.Adj (mid i) (c i).1 ∧ G.Adj (mid i) (c (i + 1)).1 :=
    fun i => Classical.choose_spec (hmid_ex i)
  have hmid_inj : Function.Injective mid := by
    intro i j hij
    have hci_ne : (c i).1 ≠ (c (i + 1)).1 := fun h => (hstep i).ne (Subtype.ext h)
    have hsub : ({(c i).1, (c (i + 1)).1} : Finset V) ⊆ G.neighborFinset (mid i) ∩ H := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h <;> rw [h]
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec i).2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c i).2⟩⟩
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec i).2.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c (i + 1)).2⟩⟩
    have heq_set : ({(c i).1, (c (i + 1)).1} : Finset V) = G.neighborFinset (mid i) ∩ H :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hci_ne]
        exact htwo' (mid i) (hmid_spec i).1)
    have hcj_mem : (c j).1 ∈ ({(c i).1, (c (i + 1)).1} : Finset V) := by
      rw [heq_set, hij]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec j).2.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c j).2⟩⟩
    have hcj1_mem : (c (j + 1)).1 ∈ ({(c i).1, (c (i + 1)).1} : Finset V) := by
      rw [heq_set, hij]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hmid_spec j).2.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c (j + 1)).2⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcj_mem hcj1_mem
    rcases hcj_mem with h1 | h1
    · exact (c.injective (Subtype.ext h1)).symm
    · have hj1 : j = i + 1 := c.injective (Subtype.ext h1)
      rcases hcj1_mem with h2 | h2
      · have hj2 : j + 1 = i := c.injective (Subtype.ext h2)
        have h20 : (1 : Fin m) + 1 = 0 := by
          have hadd : i + (1 + 1) = i + 0 := by rw [← add_assoc, ← hj1, hj2, add_zero]
          exact add_left_cancel hadd
        have hv : ((1 : Fin m) + 1).val = 0 := congrArg Fin.val h20
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 1 + 1 < m by omega)] at hv
        omega
      · have hj2 : j + 1 = i + 1 := c.injective (Subtype.ext h2)
        have h10 : (1 : Fin m) = 0 := by
          have : j + 1 = j + 0 := by rw [hj2, ← hj1, add_zero]
          exact add_left_cancel this
        have hv : (1 : Fin m).val = 0 := congrArg Fin.val h10
        rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)] at hv
        omega
  let seq : ℕ → V := fun j =>
    let idx : Fin m := ⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩
    if j % 2 = 0 then (c idx).1 else mid idx
  let L : List V := (List.range (2 * m)).map seq
  have hL_len : L.length = 2 * m := by simp [L]
  have hL_nodup : L.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simp only [seq] at hab
    split_ifs at hab with h1 h2
    · have hidx := c.injective (Subtype.ext hab)
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
    · have hdeg_a := (c ⟨(a / 2) % m, Nat.mod_lt _ (by omega)⟩).2
      have hdeg_b := (hmid_spec ⟨(b / 2) % m, Nat.mod_lt _ (by omega)⟩).1
      rw [hab] at hdeg_a; omega
    · have hdeg_a := (hmid_spec ⟨(a / 2) % m, Nat.mod_lt _ (by omega)⟩).1
      have hdeg_b := (c ⟨(b / 2) % m, Nat.mod_lt _ (by omega)⟩).2
      rw [hab] at hdeg_a; omega
    · have hidx := hmid_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
  have hL_chain : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hj' : j + 1 < 2 * m := by simpa [L] using hj
    simp only [L, List.getElem_map, List.getElem_range]
    by_cases heven : j % 2 = 0
    · have hodd : (j + 1) % 2 ≠ 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 := by omega
      simp only [seq, heven, ↓reduceIte, hodd, hdiv]
      exact (hmid_spec _).2.1.symm
    · have hnext : (j + 1) % 2 = 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
      have hlt1 : j / 2 < m := by omega
      have hlt2 : j / 2 + 1 < m := by omega
      have hidx_eq : (⟨(j / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          (⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
          Nat.mod_eq_of_lt (show 1 < m by omega)]
      simp only [seq, heven, ↓reduceIte, hnext, hdiv, hidx_eq]
      exact (hmid_spec _).2.2
  have hL_close : ∀ h : L ≠ [], G.Adj (L.getLast h) (L.head h) := by
    intro h
    have hlast : L.getLast h = seq (2 * m - 1) := by rw [List.getLast_eq_getElem]; simp [L]
    have hhead : L.head h = seq 0 := by rw [List.head_eq_getElem]; simp [L]
    rw [hlast, hhead]
    have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
    have hidx0 : (⟨0, by omega⟩ : Fin m) =
        (⟨(m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show m - 1 < m by omega),
        Nat.mod_eq_of_lt (show 1 < m by omega), show m - 1 + 1 = m by omega, Nat.mod_self]
    simp only [seq, hodd, ↓reduceIte, hdiv, Nat.zero_div, Nat.zero_mod]
    rw [hidx0]
    exact (hmid_spec _).2.2
  have hcyc := cycle_of_ring G L (by omega) hL_nodup hL_chain hL_close
  exact hL_len ▸ hcyc

/-- If all smaller graphs of minimum degree three have a dyadic cycle, the
high-vertex graph of a counterexample has no subgraph of minimum degree three. -/
theorem high_subgraph_has_low_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (cubic : ∃ u, G.degree u = 3)
    (htwo : ∀ u, G.degree u = 3 → ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card ≤ 2)
    (noCycle : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q)
    (R : SimpleGraph {v : V // 3 < G.degree v})
    (hR : ∀ x y, R.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val)
    {W : Type} [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj]
    (subgraph : Q ⊑ R) : Q.minDegree ≤ 2 := by
  obtain ⟨u, hu⟩ := cubic
  have high_lt : Fintype.card {v : V // 3 < G.degree v} < Fintype.card V :=
    Fintype.card_subtype_lt (x := u) (by omega)
  have small : Fintype.card W < Fintype.card V := by
    obtain ⟨f⟩ := subgraph
    exact (Fintype.card_le_of_injective f f.injective).trans_lt high_lt
  by_contra! hmin
  obtain ⟨k, hk, hcycle⟩ := smaller W Q small (by omega)
  have hpow : 3 ≤ 2 ^ k := by
    exact (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  have hlift := lift_high_cycle G htwo R hR hpow (hcycle.trans subgraph)
  apply noCycle (k + 1) (by omega)
  rwa [pow_succ, Nat.mul_comm]

/-- A graph with no subgraph of minimum degree three has at most 2n−3 edges
when it has at least two vertices. -/
theorem edge_bound_of_low_degree :
    ∀ (n : ℕ) (V : Type) [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj],
      Fintype.card V = n → 2 ≤ n →
      (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
        K ⊑ Q → K.minDegree ≤ 2) → Q.edgeFinset.card ≤ 2 * n - 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V fin Q dec hcard hn low
    classical
    by_cases hsmall : n = 2
    · rw [hsmall] at hcard ⊢
      have h := Q.card_edgeFinset_le_card_choose_two
      rw [hcard] at h
      exact h
    let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv⟩ := Q.exists_minimal_degree_vertex
    have hd : Q.degree v ≤ 2 := hv.ge.trans (low V Q IsContained.rfl)
    let S : Set V := {v}ᶜ
    let R := Q.induce S
    have cardS : Fintype.card S = n - 1 := by
      rw [Fintype.card_of_finset' (p := S) (univ.erase v) (by simp [S]),
        card_erase_of_mem (mem_univ v), card_univ, hcard]
    have eR : R ⊑ Q := ⟨(SimpleGraph.Embedding.induce S).toCopy⟩
    have hR := ih (n - 1) (by omega) S R cardS (by omega)
      (fun W _ K _ eK => low W K (eK.trans eR))
    have reduced : R.edgeFinset.card = Q.edgeFinset.card - Q.degree v := by
      change (Q.induce ({v} : Set V)ᶜ).edgeFinset.card = _
      rw [Q.card_edgeFinset_induce_compl_singleton, Q.card_edgeFinset_deleteIncidenceSet]
    omega

/-- Each cubic vertex with two high neighbors supplies a different edge of
the contraction whenever the original graph has no square. -/
theorem two_high_count_le_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (no4 : ¬ cycleGraph 4 ⊑ G)
    (Q : SimpleGraph {v : V // 3 < G.degree v}) [DecidableRel Q.Adj]
    (hQ : ∀ x y, Q.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val) :
    ((univ.filter (fun u : V => G.degree u = 3)).filter
      (fun u => ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card = 2)).card ≤ Q.edgeFinset.card := by
  classical
  let L₂ := (univ.filter (fun u : V => G.degree u = 3)).filter
    (fun u => ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card = 2)
  let H := {v : V // 3 < G.degree v}
  have neighbors (u : L₂) : ∃ a b : H, a ≠ b ∧ G.Adj u.val a.val ∧ G.Adj u.val b.val := by
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp u.property).2
    have ha : a ∈ ((G.neighborFinset u.val).filter (fun x => 3 < G.degree x)) := by rw [heq]; simp
    have hb : b ∈ ((G.neighborFinset u.val).filter (fun x => 3 < G.degree x)) := by rw [heq]; simp
    obtain ⟨haG, haH⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbG, hbH⟩ := Finset.mem_filter.mp hb
    exact ⟨⟨a, haH⟩, ⟨b, hbH⟩, fun h => hab (congrArg Subtype.val h),
      (G.mem_neighborFinset ..).mp haG, (G.mem_neighborFinset ..).mp hbG⟩
  choose a b hab ha hb using neighbors
  let f : L₂ → Q.edgeFinset := fun u =>
    ⟨s(a u, b u), mem_edgeFinset.mpr (Q.mem_edgeSet.mpr ((hQ _ _).mpr
      ⟨hab u, u.val, (Finset.mem_filter.mp (Finset.mem_filter.mp u.property).1).2, ha u, hb u⟩))⟩
  change L₂.card ≤ Q.edgeFinset.card
  apply Finset.card_le_card_of_injective (f := f)
  intro u v huv
  have hedge : s(a u, b u) = s(a v, b v) := congrArg Subtype.val huv
  by_contra! hne
  have hneVal : u.val ≠ v.val := fun h => hne (Subtype.ext h)
  have neAB : (a u).val ≠ (b u).val := fun h => hab u (Subtype.ext h)
  have ha' : G.Adj v.val (a u).val := by
    rcases Sym2.eq_iff.mp hedge with ⟨h, _⟩ | ⟨h, _⟩
    · simpa only [h] using ha v
    · simpa only [h] using hb v
  have hb' : G.Adj v.val (b u).val := by
    rcases Sym2.eq_iff.mp hedge with ⟨_, h⟩ | ⟨_, h⟩
    · simpa only [h] using hb v
    · simpa only [h] using ha v
  exact no4 (square_of_four (ha u).symm (hb u) hb'.symm ha' neAB hneVal)

/-- A square-free graph of minimum degree three with a vertex of degree at
least four has at least six vertices. -/
theorem six_le_card_of_high_vertex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmin : 3 ≤ G.minDegree) (no4 : ¬ cycleGraph 4 ⊑ G)
    (v : V) (hdv : 3 < G.degree v) : 6 ≤ Fintype.card V := by
  classical
  have neighbor_subset (x : V) : G.neighborFinset x ⊆ univ.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset ..).mp hy).ne.symm, mem_univ y⟩
  have hle := card_le_card (neighbor_subset v)
  rw [G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ v), card_univ] at hle
  by_contra! small
  have hv : G.neighborFinset v = univ.erase v := by
    apply eq_of_subset_of_card_le (neighbor_subset v)
    rw [G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ v), card_univ]
    omega
  have allAdj (w : V) (hw : w ≠ v) : G.Adj v w := by
    apply (G.mem_neighborFinset ..).mp
    rw [hv]
    exact mem_erase.mpr ⟨hw, mem_univ w⟩
  have hnonempty : (G.neighborFinset v).Nonempty :=
    card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega)
  obtain ⟨a, ha⟩ := hnonempty
  have va := (G.mem_neighborFinset ..).mp ha
  have hga (x : V) : 2 < (G.neighborFinset x).card := by
    rw [G.card_neighborFinset_eq_degree]
    have h := hmin.trans (G.minDegree_le_degree x)
    omega
  obtain ⟨b, hb, hbv⟩ := Finset.exists_mem_ne (show 1 < (G.neighborFinset a).card by
    have := hga a; omega) v
  have ab := (G.mem_neighborFinset ..).mp hb
  have five : 1 < ((G.neighborFinset b).erase v).card := by
    rw [card_erase_of_mem ((G.mem_neighborFinset ..).mpr (allAdj b hbv).symm)]
    have := hga b
    omega
  obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne five a
  obtain ⟨hcv, hcG⟩ := mem_erase.mp hc
  exact no4 (square_of_four va ab ((G.mem_neighborFinset ..).mp hcG) (allAdj c hcv).symm
    hbv.symm hca.symm)

/-- The sharper degree count of Ducoffe and Dumitru. If a nonempty finite
graph is edge-minimal at minimum degree three and is a vertex-minimal
counterexample, at least two-thirds of its vertices plus one are cubic. -/
theorem cubic_count_of_minimal_counterexample {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ u, G.degree u = 3 → ∃ v, G.Adj u v ∧ G.degree v = 3)
    (noCycle : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q) :
    2 * Fintype.card V + 3 ≤ 3 * (univ.filter (fun x => G.degree x = 3)).card := by
  classical
  let L := univ.filter fun x => G.degree x = 3
  let H := univ.filter fun x => 3 < G.degree x
  let L₂ := L.filter fun x => ((G.neighborFinset x).filter (fun x => 3 < G.degree x)).card = 2
  change 2 * Fintype.card V + 3 ≤ 3 * L.card
  have notThree (x : V) : G.degree x ≠ 3 ↔ 3 < G.degree x := by
    have h := hmin.trans (G.minDegree_le_degree x)
    omega
  have split : L.card + H.card = Fintype.card V := by
    simpa only [L, H, notThree, card_univ] using
      (univ : Finset V).card_filter_add_card_filter_not (fun x => G.degree x = 3)
  have hn : 0 < Fintype.card V := by
    by_contra! no
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    have zero : G.minDegree = 0 := by simp
    omega
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨v⟩ := ‹Nonempty V›
  have positiveDegree : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact zero_lt_three.trans_le (hmin.trans (G.minDegree_le_degree v))
  obtain ⟨w, hw⟩ := card_pos.mp positiveDegree
  have cubic : ∃ u, G.degree u = 3 := by
    rcases edge ((G.mem_neighborFinset ..).mp hw) with h | h
    · exact ⟨v, h⟩
    · exact ⟨w, h⟩
  have htwo := highNeighbors_le_two G nbr
  have no4 : ¬ cycleGraph 4 ⊑ G := noCycle 2 (by decide)
  have sums : (∑ x ∈ H, G.degree x) = ∑ y ∈ L, ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card := by
    calc
      _ = ∑ x ∈ H, ∑ y ∈ L, if G.Adj x y then 1 else 0 := by
        apply sum_congr rfl
        intro x hx
        have hx' : G.degree x ≠ 3 := (notThree x).mpr (mem_filter.mp hx).2
        have eqN : L.filter (G.Adj x) = G.neighborFinset x := by
          ext y
          simp only [L, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨And.right, fun h => ⟨(edge h).resolve_left hx', h⟩⟩
        rw [Finset.sum_boole, eqN, G.card_neighborFinset_eq_degree, Nat.cast_id]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        have eqN : H.filter (fun x => G.Adj x y) = ((G.neighborFinset y).filter (fun x => 3 < G.degree x)) := by
          ext x
          simp [H, G.adj_comm, and_comm]
        rw [Finset.sum_boole, eqN, Nat.cast_id]
  have lower : 4 * H.card ≤ ∑ x ∈ H, G.degree x := by
    calc
      _ = ∑ _x ∈ H, 4 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
  have upper : ∑ y ∈ L, ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card ≤ L.card + L₂.card := by
    calc
      _ ≤ ∑ y ∈ L, (1 + if ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card = 2 then 1 else 0) := by
        apply sum_le_sum
        intro y hy
        have h := htwo y (mem_filter.mp hy).2
        split <;> omega
      _ = _ := by rw [sum_add_distrib, Finset.sum_boole]; simp [L₂]
  obtain ⟨Q, hQ⟩ := exists_high_graph G
  have cardQ : Fintype.card {x : V // 3 < G.degree x} = H.card :=
    Fintype.card_ofFinset (p := {x | 3 < G.degree x}) H (by simp [H])
  by_cases hlarge : 2 ≤ H.card
  · have hEdges : Q.edgeFinset.card ≤ 2 * H.card - 3 :=
      edge_bound_of_low_degree H.card _ Q cardQ hlarge
        (fun W _ K _ sub => high_subgraph_has_low_degree G cubic htwo noCycle smaller Q hQ K sub)
    have hL₂ : L₂.card ≤ Q.edgeFinset.card := two_high_count_le_edges G no4 Q hQ
    omega
  · have hL₂ : L₂.card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have a : ((G.neighborFinset x).filter (fun x => 3 < G.degree x)).card = 2 := (mem_filter.mp hx).2
      have b : ((G.neighborFinset x).filter (fun x => 3 < G.degree x)) ⊆ H := by
        intro w hw
        exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2⟩
      have := card_le_card b
      omega
    by_cases hnone : H.card = 0
    · have h := hmin.trans (G.minDegree_le_degree v)
      have hle := card_le_card (subset_univ (G.neighborFinset v))
      rw [card_univ, G.card_neighborFinset_eq_degree] at hle
      omega
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < H.card by omega)
      have h := six_le_card_of_high_vertex G hmin no4 x (mem_filter.mp hx).2
      omega

-- The finitary relabeling and critical-graph choice follow the merged R2 reduction.
private theorem same_minimum {W : Type*} (J : SimpleGraph W) (f g : Fintype W)
    (d e : DecidableRel J.Adj) :
    @SimpleGraph.minDegree W J f d = @SimpleGraph.minDegree W J g e := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim d e
  rfl

private theorem classical_minimum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [d : DecidableRel G.Adj] (h : 3 ≤ G.minDegree) :
    (letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _; 3 ≤ G.minDegree) := by
  have hd : d = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  cases hd
  exact h

private theorem numbered {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : 3 ≤ G.minDegree)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) :
    ∃ H : SimpleGraph (Fin (Fintype.card V)), 3 ≤ H.minDegree ∧
      ¬ ∃ (k : ℕ) (v : Fin (Fintype.card V)) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let iso : H ≃g G := SimpleGraph.Iso.comap e G
  refine ⟨H,?_,?_⟩
  · exact classical_minimum H (minimum.trans iso.minDegree_eq.ge)
  · rintro ⟨k,v,c,hk,hc,hl⟩
    exact bad ⟨k,iso v,c.map iso.toHom,hk,hc.map iso.injective,by simpa using hl⟩

private theorem delete_high_edge {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (minimum : 3 ≤ G.minDegree) (adj : G.Adj a b)
    (ha : 4 ≤ G.degree a) (hb : 4 ≤ G.degree b) :
    3 ≤ (G.deleteEdges {s(a,b)}).minDegree := by
  let H := G.deleteEdges {s(a,b)}
  have : Nonempty (Fin n) := ⟨a⟩
  apply H.le_minDegree_of_forall_le_degree
  intro v
  have changeRow : H.neighborFinset v =
      if v = a then (G.neighborFinset v).erase b else
      if v = b then (G.neighborFinset v).erase a else G.neighborFinset v := by
    ext z
    split_ifs <;> simp only [H,mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff,
      Sym2.eq_iff,mem_erase] <;> grind
  change 3 ≤ (H.neighborFinset v).card
  rw [changeRow]
  split_ifs with va vb
  · subst v
    rw [card_erase_of_mem ((G.mem_neighborFinset a b).mpr adj),card_neighborFinset_eq_degree]
    omega
  · subst v
    rw [card_erase_of_mem ((G.mem_neighborFinset b a).mpr adj.symm),card_neighborFinset_eq_degree]
    omega
  · exact minimum.trans (G.minDegree_le_degree v)

/-- A counterexample yields a graph on `Fin n` of no greater order, chosen by
minimizing order and then edge count. It has the usual local criticality
properties and at least two-thirds of its vertices plus one of degree three. -/
theorem exists_small_counterexample_with_cubic_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : 3 ≤ G.minDegree)
    (bad : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) :
    ∃ n ≤ Fintype.card V, ∃ H : SimpleGraph (Fin n), 3 ≤ H.minDegree ∧
      (¬ ∃ (k : ℕ) (v : Fin n) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) ∧
      (∀ S : Set (Fin n), S.Nonempty → S ≠ Set.univ → (H.induce S).minDegree < 3) ∧
      (∀ ⦃a b⦄, H.Adj a b → H.degree a = 3 ∨ H.degree b = 3) ∧
      (∀ a, ∃ b, H.Adj a b ∧ H.degree b = 3) ∧
      (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
        Fintype.card W < n → 3 ≤ K.minDegree →
        ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K) ∧
      2 * n + 3 ≤ 3 * (univ.filter (fun x => H.degree x = 3)).card := by
  let P {n : ℕ} (H : SimpleGraph (Fin n)) := 3 ≤ H.minDegree ∧
    ¬ ∃ (k : ℕ) (v : Fin n) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k
  have someOrder : ∃ n, ∃ H : SimpleGraph (Fin n), P H :=
    ⟨Fintype.card V,numbered G minimum bad⟩
  let n := Nat.find someOrder
  obtain ⟨J,hJ⟩ : ∃ J : SimpleGraph (Fin n), P J := Nat.find_spec someOrder
  have someSize : ∃ m, ∃ H : SimpleGraph (Fin n), P H ∧ H.edgeFinset.card = m :=
    ⟨_,J,hJ,rfl⟩
  obtain ⟨H,⟨hmin,noCycle⟩,edgeCount⟩ := Nat.find_spec someSize
  have proper (S : Set (Fin n)) (_ : S.Nonempty) (hne : S ≠ Set.univ) :
      (H.induce S).minDegree < 3 := by
    by_contra! h
    obtain ⟨v,hv⟩ := (Set.ne_univ_iff_exists_notMem S).mp hne
    have less : Fintype.card S < n := by
      simpa using Fintype.card_lt_of_injective_of_notMem (fun y : S => y.val) Subtype.val_injective
        (b := v) (fun ⟨y,eq⟩ => hv (eq ▸ y.property))
    have badS : ¬ ∃ (k : ℕ) (v : S) (c : (H.induce S).Walk v v),
        2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
      rintro ⟨k,u,c,hk,hc,hl⟩
      let lift : H.induce S →g H := ⟨Subtype.val,fun hh => hh⟩
      exact noCycle ⟨k,u.val,c.map lift,hk,hc.map Subtype.val_injective,by simpa using hl⟩
    exact Nat.find_min someOrder less (numbered (H.induce S) h badS)
  have edge (a b : Fin n) (adj : H.Adj a b) : H.degree a = 3 ∨ H.degree b = 3 := by
    by_contra! h
    have ha := hmin.trans (H.minDegree_le_degree a)
    have hb := hmin.trans (H.minDegree_le_degree b)
    let K := H.deleteEdges {s(a,b)}
    have small : K.edgeFinset.card < Nat.find someSize := by
      have erased : K.edgeFinset = H.edgeFinset.erase s(a,b) := by
        ext e
        simp [K,edgeSet_deleteEdges,and_comm]
      rw [erased,← edgeCount]
      exact card_erase_lt_of_mem (H.mem_edgeFinset.mpr adj)
    have ma : 4 ≤ H.degree a := by omega
    have mb : 4 ≤ H.degree b := by omega
    have minK := classical_minimum K (delete_high_edge H hmin adj ma mb)
    apply Nat.find_min someSize small
    refine ⟨K,⟨minK,?_⟩,?_⟩
    · rintro ⟨k,v,c,hk,hc,hl⟩
      have leH : K ≤ H := H.deleteEdges_le _
      exact noCycle ⟨k,v,c.mapLe leH,hk,hc.mapLe leH,by simpa using hl⟩
    · apply congrArg Finset.card
      ext e
      simp only [SimpleGraph.mem_edgeFinset]
  have nbr (a : Fin n) : ∃ b, H.Adj a b ∧ H.degree b = 3 := by
    let S : Set (Fin n) := {v | v ≠ a}
    have lower := hmin.trans (H.minDegree_le_degree a)
    obtain ⟨b,hb⟩ := (H.degree_pos_iff_exists_adj a).mp (by omega)
    have sn : S.Nonempty := ⟨b,hb.ne.symm⟩
    have : Nonempty S := sn.to_subtype
    have small := proper S sn (by
      intro heq
      have ha : a ∈ S := heq ▸ Set.mem_univ a
      exact ha rfl)
    obtain ⟨v,hv⟩ := (H.induce S).exists_minimal_degree_vertex
    have smallDegree : (H.induce S).degree v < 3 :=
      lt_of_eq_of_lt (hv.symm.trans (same_minimum _ _ _ _ _)) small
    have changed : ((H.induce S).neighborFinset v).map (.subtype (· ∈ S)) =
        (H.neighborFinset v.val).erase a := by
      rw [SimpleGraph.map_neighborFinset_induce]
      ext z
      simp [S,and_comm]
    have count := congrArg Finset.card changed
    rw [card_map,card_neighborFinset_eq_degree] at count
    have general := hmin.trans (H.minDegree_le_degree v.val)
    by_cases ha : a ∈ H.neighborFinset v.val
    · rw [card_erase_of_mem ha,card_neighborFinset_eq_degree] at count
      exact ⟨v.val,((H.mem_neighborFinset v.val a).mp ha).symm,by omega⟩
    · rw [erase_eq_of_notMem ha,card_neighborFinset_eq_degree] at count
      omega

  have noCopy (k : ℕ) (hk : 2 ≤ k) : ¬ cycleGraph (2 ^ k) ⊑ H := by
    intro h
    have hpow : 3 ≤ 2 ^ k :=
      (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨v, c, hcycle, length⟩ := (cycleGraph_isContained_iff hpow).mp h
    exact noCycle ⟨k, v, c, hk, hcycle, length⟩
  have smaller (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj]
      (size : Fintype.card W < Fintype.card (Fin n)) (minimum : 3 ≤ K.minDegree) :
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K := by
    have size' : Fintype.card W < n := by simpa using size
    by_contra! no
    have badK : ¬ ∃ (k : ℕ) (v : W) (c : K.Walk v v),
        2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
      rintro ⟨k, v, c, hk, hc, hl⟩
      have hpow : 3 ≤ 2 ^ k := hl ▸ hc.three_le_length
      exact (no k hk).false ((cycleGraph_isContained_iff hpow).mpr ⟨v, c, hc, hl⟩).some
    exact Nat.find_min someOrder size' (numbered K minimum badK)
  have count := cubic_count_of_minimal_counterexample H hmin (fun {a b} adj => edge a b adj)
    (fun a _ => nbr a) noCopy smaller
  refine ⟨n, Nat.find_min' someOrder (numbered G minimum bad), H, hmin, noCycle, proper,
    fun {a b} adj => edge a b adj, nbr, ?_, ?_⟩
  · intro W _ K _ size hK
    exact smaller W K (by simpa using size) hK
  · simpa using count

end Erdos64HighVertices

/-
# Parity obstruction for cubic bipartite Erdős–Gyárfás counterexamples

A nonempty set of left vertices with even incidence at each right vertex
yields a once-subdivided cubic multigraph. A parallel pair gives a square.
In the simple case the contraction is a smaller cubic counterexample.
This applies the same length doubling as Ducoffe and Dumitru, arXiv:2609.28594,
Theorem 3.8, preserving cubic regularity.
-/

namespace Erdos64Parity

open SimpleGraph Finset
open scoped Classical

universe u v w

open Erdos64HighVertices (cycle_of_ring square_of_four)

/-- Interleave two disjoint injective cyclic vertex sequences to lift a cycle. -/
theorem interleave_cycle {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    [NeZero m] (front back : Fin m → V)
    (front_inj : Function.Injective front) (back_inj : Function.Injective back)
    (apart : ∀ i j, front i ≠ back j)
    (first : ∀ i, G.Adj (front i) (back i))
    (second : ∀ i, G.Adj (back i) (front (i + 1))) : cycleGraph (2 * m) ⊑ G := by
  let seq : ℕ → V := fun j =>
    let idx : Fin m := ⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩
    if j % 2 = 0 then front idx else back idx
  let L : List V := (List.range (2 * m)).map seq
  have hL_len : L.length = 2 * m := by simp [L]
  have hL_nodup : L.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simp only [seq] at hab
    split_ifs at hab with h1 h2
    · have hidx := front_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
    · exact (apart _ _ hab).elim
    · exact (apart _ _ hab.symm).elim
    · have hidx := back_inj hab
      have hval := congrArg Fin.val hidx
      simp only [Nat.mod_eq_of_lt (show a / 2 < m by omega),
        Nat.mod_eq_of_lt (show b / 2 < m by omega)] at hval
      omega
  have hL_chain : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hj' : j + 1 < 2 * m := by simpa [L] using hj
    simp only [L, List.getElem_map, List.getElem_range]
    by_cases heven : j % 2 = 0
    · have hodd : (j + 1) % 2 ≠ 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 := by omega
      simp only [seq, heven, ↓reduceIte, hodd, hdiv]
      exact first _
    · have hnext : (j + 1) % 2 = 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
      have hlt1 : j / 2 < m := by omega
      have hlt2 : j / 2 + 1 < m := by omega
      have hidx_eq : (⟨(j / 2 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          (⟨(j / 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
          Nat.mod_eq_of_lt (show 1 < m by omega)]
      simp only [seq, heven, ↓reduceIte, hnext, hdiv, hidx_eq]
      exact second _
  have hL_close : ∀ h : L ≠ [], G.Adj (L.getLast h) (L.head h) := by
    intro h
    have hlast : L.getLast h = seq (2 * m - 1) := by rw [List.getLast_eq_getElem]; simp [L]
    have hhead : L.head h = seq 0 := by rw [List.head_eq_getElem]; simp [L]
    rw [hlast, hhead]
    have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m - 1) / 2 = m - 1 := by omega
    have hidx0 : (⟨0, by omega⟩ : Fin m) =
        (⟨(m - 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show m - 1 < m by omega),
        Nat.mod_eq_of_lt (show 1 < m by omega), show m - 1 + 1 = m by omega, Nat.mod_self]
    simp only [seq, hodd, ↓reduceIte, hdiv, Nat.zero_div, Nat.zero_mod]
    rw [hidx0]
    exact second _
  have hcyc := cycle_of_ring G L (by omega) hL_nodup hL_chain hL_close
  exact hL_len ▸ hcyc

/-- Contract the right vertices assigned a pair of selected left neighbors.
Distinct right vertices cannot supply a parallel pair in a square-free graph. -/
theorem contract_pairs {L : Type u} {R : Type v} {V : Type w} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r)
    (inc : ∀ l r, rel l r → G.Adj (front l) (back r))
    (no4 : ¬ cycleGraph 4 ⊑ G)
    (S : Finset L) (pairs : R → Finset L)
    (included : ∀ r, pairs r ⊆ S.filter (fun l => rel l r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2) :
    ∃ Q : SimpleGraph S,
      (∀ a : S, Q.degree a = (univ.filter (fun r => a.val ∈ pairs r)).card) ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ G) := by
  classical
  have unique_pair {a b : L} {r t : R} (hab : a ≠ b) (ar : a ∈ pairs r) (br : b ∈ pairs r)
      (at' : a ∈ pairs t) (bt : b ∈ pairs t) : r = t := by
    by_contra! ne
    exact no4 (square_of_four
      (inc a r (mem_filter.mp (included r ar)).2)
      (inc b r (mem_filter.mp (included r br)).2).symm
      (inc b t (mem_filter.mp (included t bt)).2)
      (inc a t (mem_filter.mp (included t at')).2).symm
      (fun e => hab (front.injective e)) (fun e => ne (back.injective e)))
  let Q : SimpleGraph S := {
    Adj := fun a b => a ≠ b ∧ ∃ r, a.val ∈ pairs r ∧ b.val ∈ pairs r
    symm := ⟨fun _ _ ⟨h, r, ha, hb⟩ => ⟨h.symm, r, hb, ha⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  let : DecidableRel Q.Adj := fun _ _ => Classical.propDecidable _
  have other (a : S) (r : R) (ar : a.val ∈ pairs r) :
      ∃! b : S, b ≠ a ∧ b.val ∈ pairs r := by
    have cardRest : ((pairs r).erase a.val).card = 1 := by
      rw [card_erase_of_mem ar, pairSize r ⟨a.val, ar⟩]
    obtain ⟨b, hb⟩ := card_eq_one.mp cardRest
    have bmem : b ∈ (pairs r).erase a.val := by rw [hb]; simp
    obtain ⟨bne, br⟩ := mem_erase.mp bmem
    have bS := (mem_filter.mp (included r br)).1
    refine ⟨⟨b, bS⟩, ⟨fun h => bne (congrArg Subtype.val h), br⟩, ?_⟩
    intro c ⟨cne, cr⟩
    have cMem : c.val ∈ (pairs r).erase a.val :=
      mem_erase.mpr ⟨fun h => cne (Subtype.ext h), cr⟩
    exact Subtype.ext (by simpa only [hb, mem_singleton] using cMem)
  have degree (a : S) : Q.degree a = (univ.filter (fun r => a.val ∈ pairs r)).card := by
    rw [← Q.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij
      (fun r hr => (other a r (mem_filter.mp hr).2).choose) ?_ ?_ ?_
    · intro r hr
      have spec := (other a r (mem_filter.mp hr).2).choose_spec.1
      exact (Q.mem_neighborFinset ..).mpr ⟨spec.1.symm, r, (mem_filter.mp hr).2, spec.2⟩
    · intro r hr t ht same
      have h1 := (other a r (mem_filter.mp hr).2).choose_spec.1
      have h2 := (other a t (mem_filter.mp ht).2).choose_spec.1
      exact unique_pair (fun h => h1.1 (Subtype.ext h.symm))
        (mem_filter.mp hr).2 h1.2 (mem_filter.mp ht).2 (same ▸ h2.2)
    · intro b hb
      obtain ⟨ne, r, ar, br⟩ := (Q.mem_neighborFinset ..).mp hb
      let hr : r ∈ univ.filter (fun t => a.val ∈ pairs t) := mem_filter.mpr ⟨mem_univ _, ar⟩
      exact ⟨r, hr, (other a r ar).unique (other a r ar).choose_spec.1 ⟨ne.symm, br⟩⟩
  refine ⟨Q, degree, ?_⟩
  intro m hm hc
  obtain ⟨c⟩ := hc
  let : NeZero m := ⟨by omega⟩
  have step (i : Fin m) : Q.Adj (c i) (c (i + 1)) := by
    apply c.toHom.map_rel'
    apply cycleGraph_adj'.mpr
    right
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
  choose mid hfirst hsecond using fun i => (step i).2
  have midInj : Function.Injective mid := by
    intro i j e
    have ar : (c i).val ∈ pairs (mid j) := e ▸ hfirst i
    have br : (c (i+1)).val ∈ pairs (mid j) := e ▸ hsecond i
    have contains (x : S) (hx : x.val ∈ pairs (mid j)) :
        x = c i ∨ x = c (i+1) := by
      by_cases eq : x = c i
      · exact Or.inl eq
      · exact Or.inr ((other (c i) (mid j) ar).unique ⟨eq, hx⟩ ⟨(step i).ne.symm, br⟩)
    rcases contains (c j) (hfirst j) with e1 | e1
    · exact (c.injective e1).symm
    · have jnext : j = i + 1 := c.injective e1
      rcases contains (c (j+1)) (hsecond j) with e2 | e2
      · have e3 : j + 1 = i := c.injective e2
        have twozero : (1 : Fin m) + 1 = 0 := add_left_cancel
          (show i + (1 + 1) = i + 0 by rw [← add_assoc, ← jnext, e3, add_zero])
        have val : ((1 : Fin m) + 1).val = 0 := congrArg Fin.val twozero
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 1 + 1 < m by omega)] at val
        omega
      · have e3 : j + 1 = i + 1 := c.injective e2
        exact (add_right_cancel e3).symm
  exact interleave_cycle G hm (fun i => front (c i).val) (fun i => back (mid i))
    (fun _ _ eq => c.injective (Subtype.ext (front.injective eq)))
    (fun _ _ eq => midInj (back.injective eq))
    (fun i j => apart (c i).val (mid j))
    (fun i => inc _ _ (mem_filter.mp (included (mid i) (hfirst i))).2)
    (fun i => (inc _ _ (mem_filter.mp (included (mid i) (hsecond i))).2).symm)

/-- A nonempty set of at most three elements and even cardinality has cardinality two. -/
theorem card_two_of_even {L : Type*} (S : Finset L) (ne : S.Nonempty) (le : S.card ≤ 3)
    (even : Even S.card) : S.card = 2 := by
  have pos := card_pos.mpr ne
  obtain ⟨d, hd⟩ := even
  omega

/-- A minimum-order cubic counterexample cannot contain a nonempty even
incidence set on one side of a cubic bipartite representation. -/
theorem even_incidence_eq_empty {L : Type u} {R : Type v} {V : Type w} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r)
    (inc : ∀ l r, rel l r → G.Adj (front l) (back r))
    (left : ∀ l, (univ.filter (rel l)).card = 3)
    (right : ∀ r, (univ.filter (fun l => rel l r)).card = 3)
    (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card (L ⊕ R) → Nonempty W → (∀ v, Q.degree v = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ Q)
    (S : Finset L) (even : ∀ r, Even ((S.filter (fun l => rel l r)).card)) : S = ∅ := by
  classical
  by_contra! nonemptyS
  let hits (r : R) := S.filter (fun l => rel l r)
  have two (r : R) (h : (hits r).Nonempty) : (hits r).card = 2 := by
    have bound : (hits r).card ≤ 3 := (card_le_card (filter_subset_filter _ (subset_univ S))).trans
      (right r).le
    exact card_two_of_even _ h bound (even r)
  obtain ⟨Q, count, lift⟩ :=
    contract_pairs rel G front back apart inc (bad 2 (by decide)) S hits (fun _ => Subset.rfl) two
  have degree (a : S) : Q.degree a = 3 := by
    rw [count, ← left a.val]
    congr 1
    ext r
    simp [hits, a.property]
  have size : Fintype.card S < Fintype.card (L ⊕ R) := by
    obtain ⟨u, hu⟩ := nonemptyS
    have oneR : Nonempty R := by
      obtain ⟨r, _⟩ := card_pos.mp (show 0 < (univ.filter (rel u)).card by rw [left]; decide)
      exact ⟨r⟩
    have bound := Fintype.card_le_of_injective (fun x : S => x.val) Subtype.val_injective
    rw [Fintype.card_sum]
    have pos := Fintype.card_pos_iff.mpr oneR
    omega
  obtain ⟨k, hk, c⟩ := smaller S Q size ⟨⟨nonemptyS.choose, nonemptyS.choose_spec⟩⟩ degree
  have hm : 3 ≤ 2 ^ k := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  apply bad (k + 1) (by omega)
  rw [pow_succ, Nat.mul_comm]
  exact lift _ hm c

/-- A singleton odd syndrome contracts to a graph with exactly one degree-two
vertex. The exceptional right vertex loses one incident edge before contraction. -/
theorem contract_singleton_syndrome {L : Type u} {R : Type v} {V : Type w} [Fintype L] [Fintype R] (rel : L → R → Prop)
    [DecidableRel rel] (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r)
    (inc : ∀ l r, rel l r → G.Adj (front l) (back r))
    (left : ∀ l, (univ.filter (rel l)).card = 3)
    (right : ∀ r, (univ.filter (fun l => rel l r)).card = 3)
    (no4 : ¬ cycleGraph 4 ⊑ G)
    (S : Finset L) (r₀ : R) (odd : Odd ((S.filter (fun l => rel l r₀)).card))
    (even : ∀ r ≠ r₀, Even ((S.filter (fun l => rel l r)).card)) :
    ∃ (z : S) (Q : SimpleGraph S),
      Q.degree z = 2 ∧ (∀ x, x ≠ z → Q.degree x = 3) ∧
      (∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ G) := by
  classical
  let hits (r : R) := S.filter (fun l => rel l r)
  have bound (r : R) : (hits r).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (right r).le
  have oddSize : 0 < (hits r₀).card ∧ ((hits r₀).card = 1 ∨ (hits r₀).card = 3) := by
    obtain ⟨k, hk⟩ := odd
    change (hits r₀).card = 2 * k + 1 at hk
    have h := bound r₀
    omega
  obtain ⟨w, hw⟩ := card_pos.mp oddSize.1
  let z : S := ⟨w, (mem_filter.mp hw).1⟩
  let pairs (r : R) := if r = r₀ then (hits r).erase w else hits r
  have included (r : R) : pairs r ⊆ hits r := by
    by_cases h : r = r₀
    · simpa only [pairs, if_pos h] using (erase_subset w (hits r))
    · simp [pairs, h]
  have pairSize (r : R) (hn : (pairs r).Nonempty) : (pairs r).card = 2 := by
    by_cases h : r = r₀
    · subst r
      have hp := card_pos.mpr hn
      simp only [pairs, if_pos rfl, card_erase_of_mem hw] at hp ⊢
      have h := oddSize.2
      omega
    · have ne : (hits r).Nonempty := by simpa only [pairs, if_neg h] using hn
      simpa only [pairs, if_neg h] using card_two_of_even _ ne (bound r) (even r h)
  obtain ⟨Q, count, lift⟩ :=
    contract_pairs rel G front back apart inc no4 S pairs included pairSize
  have pair_mem (x : S) (r : R) :
      x.val ∈ pairs r ↔ rel x.val r ∧ (r ≠ r₀ ∨ x.val ≠ w) := by
    by_cases h : r = r₀ <;> simp [pairs, hits, h, x.property, and_comm]
  have countedRoot : univ.filter (fun r => z.val ∈ pairs r) =
      (univ.filter (rel w)).erase r₀ := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_erase, pair_mem]
    simp [z, and_comm]
  refine ⟨z, Q, ?_, ?_, lift⟩
  · rw [count, countedRoot, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩), left]
  · intro x hx
    have ne : x.val ≠ w := fun h => hx (Subtype.ext h)
    have counted : univ.filter (fun r => x.val ∈ pairs r) = univ.filter (rel x.val) := by
      ext r
      simp [pair_mem, ne]
    rw [count, counted, left]

end Erdos64Parity

namespace Erdos64Syndrome

open Finset
open scoped symmDiff

variable {L R : Type*}

private theorem filter_symmDiff [DecidableEq L] (p : L → Prop) [DecidablePred p] (S T : Finset L) :
    (S ∆ T).filter p = (S.filter p) ∆ (T.filter p) := by
  ext l
  simp only [mem_filter, mem_symmDiff]
  tauto

private theorem card_symmDiff_add_twice_inter [DecidableEq L] (S T : Finset L) :
    (S ∆ T).card + 2 * (S ∩ T).card = S.card + T.card := by
  have h := Finset.card_union_add_card_inter S T
  have hd : (S ∆ T).card + (S ∩ T).card = (S ∪ T).card := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left.trans Finset.subset_union_left)
  omega

/-- Symmetric difference on the left gives symmetric difference of the parity syndromes. -/
theorem syndrome_symmDiff [Fintype R] [DecidableEq L] [DecidableEq R]
    (a : L → R → Prop) [DecidableRel a] (S T : Finset L) :
    let syndrome (U : Finset L) : Finset R :=
      univ.filter (fun r => Odd ((U.filter (fun l => a l r)).card))
    syndrome (S ∆ T) = syndrome S ∆ syndrome T := by
  intro syndrome
  ext r
  have h := card_symmDiff_add_twice_inter (S.filter (fun l => a l r)) (T.filter (fun l => a l r))
  simp only [syndrome, mem_filter, mem_univ, true_and, mem_symmDiff, filter_symmDiff, Nat.odd_iff]
  omega

/-- For a finite balanced incidence relation of right degree three, some nonempty proper
selection of left vertices has at most one odd right neighborhood. -/
theorem exists_subset_odd_card_le_one {L R : Type*} [Fintype L] [Fintype R] [Nonempty R]
    (a : L → R → Prop) [DecidableRel a] (hcard : Fintype.card L = Fintype.card R)
    (hright : ∀ r, ((univ : Finset L).filter (fun l => a l r)).card = 3) :
    ∃ S : Finset L, S.Nonempty ∧ S ≠ univ ∧
      ((univ : Finset R).filter (fun r => Odd ((S.filter (fun l => a l r)).card))).card ≤ 1 := by
  classical
  let syndrome (U : Finset L) : Finset R :=
      univ.filter (fun r => Odd ((U.filter (fun l => a l r)).card))
  have hzero : syndrome ∅ = ∅ := by simp [syndrome]
  have hall : syndrome univ = univ := by
    have hodd : Odd (3 : ℕ) := by decide
    simp [syndrome, hright, hodd]
  obtain ⟨r⟩ := ‹Nonempty R›
  have hsize : 3 ≤ Fintype.card R := by
    simpa only [hright, card_univ, hcard] using
      (Finset.card_filter_le (univ : Finset L) (fun l => a l r))
  by_cases hinj : Function.Injective (syndrome)
  · have hcards : Fintype.card (Finset L) = Fintype.card (Finset R) := by
      simp only [Fintype.card_finset, hcard]
    have hsurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcards⟩).2
    obtain ⟨S, hS⟩ := hsurj {r}
    have hScard : (syndrome S).card = 1 := by simp [hS]
    refine ⟨S, Finset.nonempty_iff_ne_empty.mpr ?_, ?_, hScard.le⟩
    · intro hs
      rw [hs, hzero, card_empty] at hScard
      omega
    · intro hs
      rw [hs, hall, card_univ] at hScard
      omega
  · obtain ⟨S, T, he, hne⟩ := Function.not_injective_iff.mp hinj
    have hST : syndrome (S ∆ T) = ∅ := by
      have hadd := syndrome_symmDiff a S T
      change syndrome (S ∆ T) = syndrome S ∆ syndrome T at hadd
      rw [hadd, he, Finset.symmDiff_eq_empty]
    have hSTcard : (syndrome (S ∆ T)).card = 0 := by simp [hST]
    refine ⟨S ∆ T, Finset.symmDiff_nonempty.mpr hne, ?_, hSTcard.le.trans (by decide)⟩
    intro hs
    rw [hs, hall, card_univ] at hSTcard
    omega

end Erdos64Syndrome

/- Join two copies of a cubic graph with one degree-two vertex across a bridge.
The projection of cycles follows the bridge-doubling argument in the merged
Erdos64.erdos_64.R3.H2.R1.H1.R2.H1.R1 reduction. -/
namespace Erdos64Double
open SimpleGraph Finset

open Classical in
theorem complete_defect {V : Type*} [Fintype V] (G' : SimpleGraph V)
    [DecidableRel G'.Adj] (a : V) (da : G'.degree a=2)
    (other : ∀ v, v ≠ a → G'.degree v=3) :
    ∃ H : SimpleGraph (V ⊕ V), (∀ x, H.degree x=3) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ G' := by
  classical
  let H : SimpleGraph (V ⊕ V) :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => G'.Adj u v
        | Sum.inr u, Sum.inr v => G'.Adj u v
        | Sum.inl u, Sum.inr v => u = a ∧ v = a
        | Sum.inr u, Sum.inl v => u = a ∧ v = a
      symm := ⟨by
        intro x y h
        cases x <;> cases y <;> simp_all [G'.adj_comm]⟩
      loopless := ⟨by
        intro x
        cases x <;> exact G'.loopless.irrefl _⟩ }

  refine ⟨H, ?_, ?_⟩
  · intro x
    have side (u : V) : H.neighborFinset (Sum.inl u) =
        (G'.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (if u=a then {Sum.inr a} else ∅) := by
      ext y
      cases y with
      | inl v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H]
      | inr v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H, eq_comm]
    have side' (u : V) : H.neighborFinset (Sum.inr u) =
        (G'.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ ∪
          (if u=a then {Sum.inl a} else ∅) := by
      ext y
      cases y with
      | inr v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H]
      | inl v =>
        by_cases h : u=a <;> simp [h, mem_neighborFinset, H, eq_comm]
    rw [←card_neighborFinset_eq_degree]
    cases x with
    | inl u =>
      rw [side]
      by_cases h : u=a
      · subst u; simp [da]
      · simp [h,other u h]
    | inr u =>
      rw [side']
      by_cases h : u=a
      · subst u; simp [da]
      · simp [h,other u h]
  intro m hm found
  obtain ⟨x,c,hc,hlen⟩ := (cycleGraph_isContained_iff hm).mp found
  apply (cycleGraph_isContained_iff hm).mpr
  have hside : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges → y.isLeft = z.isLeft := by
    intro y z w
    induction w with
    | nil => intro _; rfl
    | @cons y1 y2 y3 h12 q ih =>
      intro hno
      have hne : s(y1, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      have hstep : y1.isLeft = y2.isLeft := by
        cases y1 with
        | inl u1 =>
          cases y2 with
          | inl u2 => rfl
          | inr u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne rfl).elim
        | inr u1 =>
          cases y2 with
          | inl u2 =>
            obtain ⟨rfl, rfl⟩ := h12
            exact (hne Sym2.eq_swap).elim
          | inr u2 => rfl
      exact hstep.trans (ih hnoq)

  have hb : H.IsBridge s(Sum.inl a,Sum.inr a) := by
    apply isBridge_iff_forall_walk_mem_edges.mpr
    intro w
    by_contra nh
    have eq := hside w nh
    simp at eq
  have hno_bridge := hb.notMem_edges_of_isCycle hc
  have hliftL : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inl u → z = Sum.inl v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inl = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inl_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inl u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
      | inr u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne rfl).elim
  have hliftR : ∀ {y z : V ⊕ V} (w : H.Walk y z),
      s(Sum.inl a, Sum.inr a) ∉ w.edges →
      ∀ u v : V, y = Sum.inr u → z = Sum.inr v →
        ∃ d : G'.Walk u v, d.length = w.length ∧ d.support.map Sum.inr = w.support := by
    intro y z w
    induction w with
    | nil =>
      intro _ u v hu hv
      have huv : u = v := Sum.inr_injective (hu.symm.trans hv)
      subst huv
      exact ⟨.nil, rfl, by simp [hu]⟩
    | @cons y1 y2 y3 h12 q ih =>
      intro hno u v hu hv
      subst hu
      have hne : s(Sum.inr u, y2) ≠ s(Sum.inl a, Sum.inr a) := fun h => hno (by simp [h])
      have hnoq : s(Sum.inl a, Sum.inr a) ∉ q.edges := fun h => hno (by simp [h])
      cases y2 with
      | inl u2 =>
        obtain ⟨rfl, rfl⟩ := h12
        exact (hne Sym2.eq_swap).elim
      | inr u2 =>
        obtain ⟨d, dlen, dsupp⟩ := ih hnoq u2 v rfl hv
        exact ⟨.cons h12 d, by simp [dlen], by simp [dsupp]⟩
  have hcyc_of_map : ∀ {u : V} (f : V → V ⊕ V) (d : G'.Walk u u),
      d.length = c.length → d.support.map f = c.support → d.IsCycle := by
    intro u f d dlen dsupp
    have h3 : 3 ≤ d.length := dlen ▸ hc.three_le_length
    have hnodup : d.support.tail.Nodup := by
      have htail : d.support.tail.map f = c.support.tail := by
        rw [List.map_tail, dsupp]
      exact List.Nodup.of_map f (htail ▸ hc.support_nodup)
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, h3⟩
    cases d with
    | nil => simp at h3
    | cons _ p =>
      rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr ((Walk.isPath_def (p := p)).mpr (by simpa [Walk.support_cons] using hnodup))
  cases x with
  | inl u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftL c hno_bridge u u rfl rfl
    exact ⟨u, d, hcyc_of_map Sum.inl d dlen dsupp, dlen.trans hlen⟩
  | inr u =>
    obtain ⟨d, dlen, dsupp⟩ := hliftR c hno_bridge u u rfl rfl
    exact ⟨u, d, hcyc_of_map Sum.inr d dlen dsupp, dlen.trans hlen⟩


end Erdos64Double

namespace Erdos64Bipartition

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

private theorem card_filter_eq_degree [Fintype V] [DecidableRel G.Adj] (v : V)
    (p : V → Prop) [DecidablePred p] (h : ∀ w, G.Adj v w → p w) :
    ((univ : Finset {w : V // p w}).filter (fun w => G.Adj v w.val)).card = G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · intro w hw
    exact (G.mem_neighborFinset v _).mpr (Finset.mem_filter.mp hw).2
  · intro w hw
    have hw' := (G.mem_neighborFinset v _).mp hw
    exact ⟨⟨w, h w hw'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩, rfl⟩

/-- The two color classes of a finite nonempty cubic bipartite graph have the same size,
and each vertex has exactly three neighbors in the opposite class. -/
theorem exists_cubic_color_classes [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hb : G.IsBipartite) (hc : G.IsRegularOfDegree 3) :
    ∃ C : G.Coloring Bool,
      let L := {v : V // C v = false}
      let R := {v : V // C v ≠ false}
      Nonempty R ∧ Fintype.card L = Fintype.card R ∧ Fintype.card V = 2 * Fintype.card L ∧
      (∀ l : L, ((univ : Finset R).filter (fun r => G.Adj l.val r.val)).card = 3) ∧
      (∀ r : R, ((univ : Finset L).filter (fun l => G.Adj l.val r.val)).card = 3) := by
  let C : G.Coloring Bool := hb.toColoring (by simp)
  let L := {v : V // C v = false}
  let R := {v : V // C v ≠ false}
  have hleft (l : L) : ((univ : Finset R).filter (fun r => G.Adj l.val r.val)).card = 3 := by
    refine (card_filter_eq_degree l.val (fun w => C w ≠ false) ?_).trans (hc l.val)
    intro w hw he
    exact C.valid hw (l.prop.trans he.symm)
  have hright (r : R) : ((univ : Finset L).filter (fun l => G.Adj l.val r.val)).card = 3 := by
    have heq : (univ : Finset L).filter (fun l => G.Adj l.val r.val) =
        univ.filter (fun l => G.Adj r.val l.val) := by
      ext l
      simp only [mem_filter, mem_univ, true_and]
      exact G.adj_comm l.val r.val
    rw [heq]
    refine (card_filter_eq_degree r.val (fun w => C w = false) ?_).trans (hc r.val)
    intro w hw
    by_contra he
    exact C.valid hw ((Bool.eq_true_of_not_eq_false r.prop).trans (Bool.eq_true_of_not_eq_false he).symm)
  have hcard := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (l : L) (r : R) => G.Adj l.val r.val) (s := (univ : Finset L)) (t := (univ : Finset R))
  have hcard' : Fintype.card L * 3 = Fintype.card R * 3 := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, hleft, hright] using hcard
  have heq : Fintype.card L = Fintype.card R := by omega
  have hv : Fintype.card L + Fintype.card R = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun v : V => C v = false))
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hR : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have ht : Fintype.card V = 2 * Fintype.card L := by omega
  exact ⟨C, hR, heq, ht, hleft, hright⟩

end Erdos64Bipartition

/- A smallest cubic counterexample to Erdős–Gyárfás cannot be bipartite.
Even incidences contract into a cubic graph on the selected side; a single
odd incidence produces one defect, repaired by a bridge between two copies.
Every cycle in the smaller cubic graph gives a dyadic cycle in the original
when its length is dyadic. -/
namespace Erdos64Descent
open Finset SimpleGraph Erdos64Bipartition Erdos64Parity

open Classical in
theorem bipartite_of_smaller {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 3) (bip : G.IsBipartite)
    (smaller : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → Nonempty W → (∀ v, Q.degree v = 3) →
        ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨C, nonemptyR, equalCards, cardVertices, leftDegree, rightDegree⟩ :=
    exists_cubic_color_classes bip regular
  let L := {v : V // C v = false}
  let R := {v : V // C v ≠ false}
  let a : L → R → Prop := fun l r => G.Adj l.val r.val
  let := nonemptyR
  let front : L ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let back : R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have apart (l : L) (r : R) : front l ≠ back r := by
    intro eq
    change l.val = r.val at eq
    exact r.property (eq ▸ l.property)
  have inc (l : L) (r : R) : a l r → G.Adj (front l) (back r) := id
  change Fintype.card L = Fintype.card R at equalCards
  change Fintype.card V = 2 * Fintype.card L at cardVertices
  have card : Fintype.card (L ⊕ R) = Fintype.card V := by
    calc
      _ = Fintype.card L + Fintype.card R := Fintype.card_sum
      _ = 2 * Fintype.card L := by rw [← equalCards, two_mul]
      _ = _ := cardVertices.symm
  by_contra bad
  have noDyadic (k : ℕ) (hk : 2 ≤ k) : ¬ cycleGraph (2 ^ k) ⊑ G :=
    fun h => bad ⟨k, hk, h⟩
  obtain ⟨S,positive,proper,atMost⟩ :=
    Erdos64Syndrome.exists_subset_odd_card_le_one a equalCards rightDegree
  let odds := (univ : Finset R).filter (fun r => Odd ((S.filter (fun l => a l r)).card))
  change odds.card ≤ 1 at atMost
  by_cases empty : odds = ∅
  · have allEven (r : R) : Even ((S.filter (fun l => a l r)).card) := by
      apply Nat.not_odd_iff_even.mp
      intro odd
      have mem : r ∈ odds := Finset.mem_filter.mpr ⟨mem_univ r,odd⟩
      simp [empty] at mem
    have e := even_incidence_eq_empty a G front back apart inc leftDegree rightDegree noDyadic
      (fun W _ Q _ h ne regular => smaller W Q (card ▸ h) ne regular) S allEven
    exact positive.ne_empty e
  obtain ⟨r,hr⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have rest (z : R) (different : z ≠ r) : Even ((S.filter (fun l => a l z)).card) := by
    apply Nat.not_odd_iff_even.mp
    intro odd
    have hz : z ∈ odds := Finset.mem_filter.mpr ⟨mem_univ z,odd⟩
    exact different ((Finset.card_le_one.mp atMost) z hz r hr)
  obtain ⟨z,Q,degree,other,carry⟩ := contract_singleton_syndrome a G front back apart inc leftDegree rightDegree
    (noDyadic 2 (by decide)) S r (Finset.mem_filter.mp hr).2 rest
  obtain ⟨H,reg,lift⟩ := Erdos64Double.complete_defect Q z degree other
  have lessS : S.card < Fintype.card L := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr proper)
  have less : Fintype.card (S ⊕ S) < Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_coe, cardVertices]
    omega
  obtain ⟨k,hk,hcycle⟩ := smaller (S ⊕ S) H less ⟨Sum.inl z⟩ reg
  have hk3 : 3 ≤ 2^k := by calc
    3 ≤ 2^2 := by decide
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have bigger := carry (2^k) hk3 (lift (2^k) hk3 hcycle)
  have poweq : 2^(k+1) = 2*2^k := by ring
  exact noDyadic (k+1) (by omega) (poweq ▸ bigger)

end Erdos64Descent

/-
# Selecting pairs by polynomial parity

Each right vertex carrying a triple has two binary variables. The three
incidences use the values x, y, and x + y. A quadratic polynomial at a left
vertex rules out selected degree one or two. Chevalley–Warning gives a
nonzero assignment when the number of constrained left vertices is
less than the number of right triples.
-/

namespace Erdos64Polynomial

open Finset MvPolynomial
open scoped Classical

/-- Select pairs from the right triples, requiring selected degree zero or at
least three at each member of a strictly smaller constrained left set. -/
theorem exists_even_pairs_on {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (T : Finset L) (strict : T.card < Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ∈ T, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let U (l : L) : Finset (R × Fin 3) := univ.filter (fun e => triples e.1 e.2 = l)
  let forms (x y : ZMod 2) (i : Fin 3) : ZMod 2 :=
    if i = 0 then x else if i = 1 then y else x + y
  let edgeValue (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) : ZMod 2 :=
    forms (w (e.1, 0)) (w (e.1, 1)) e.2
  let edgePoly (e : R × Fin 3) : MvPolynomial (R × Fin 2) (ZMod 2) :=
    if e.2 = 0 then X (e.1, 0) else if e.2 = 1 then X (e.1, 1) else X (e.1, 0) + X (e.1, 1)
  let badTest (U : Finset (R × Fin 3)) :
      MvPolynomial (R × Fin 2) (ZMod 2) :=
    (∑ e ∈ U, edgePoly e) + ∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e
  have edge_degree (e : R × Fin 3) : (edgePoly e).totalDegree ≤ 1 := by
    dsimp only [edgePoly]
    split_ifs
    · simp
    · simp
    · exact (totalDegree_add _ _).trans (by simp)
  have eval_edge (w : R × Fin 2 → ZMod 2) (e : R × Fin 3) :
      eval w (edgePoly e) = edgeValue w e := by
    dsimp only [edgePoly, edgeValue, forms]
    split_ifs <;> simp
  have test_degree (U : Finset (R × Fin 3)) : (badTest U).totalDegree ≤ 2 := by
    classical
    have hLinear : (∑ e ∈ U, edgePoly e).totalDegree ≤ 1 :=
      totalDegree_finsetSum_le (fun e _ => edge_degree e)
    have hQuadratic : (∑ T ∈ U.powersetCard 2, ∏ e ∈ T, edgePoly e).totalDegree ≤ 2 := by
      apply totalDegree_finsetSum_le
      intro T hT
      calc
        _ ≤ ∑ e ∈ T, (edgePoly e).totalDegree := totalDegree_finsetProd _ _
        _ ≤ ∑ _e ∈ T, (1 : ℕ) := sum_le_sum (fun e _ => edge_degree e)
        _ = 2 := by simp [(mem_powersetCard.mp hT).2]
    exact (totalDegree_add _ _).trans (max_le (hLinear.trans (by decide)) hQuadratic)
  have eq_one_of_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
    fin_cases x <;> first | contradiction | rfl
  have eval_test (U : Finset (R × Fin 3)) (w : R × Fin 2 → ZMod 2) :
      let S := U.filter (fun e => edgeValue w e ≠ 0)
      eval w (badTest U) = (S.card : ZMod 2) + ((S.card.choose 2 : ℕ) : ZMod 2) := by
    classical
    intro S
    simp only [badTest, map_add, map_sum, map_prod, eval_edge]
    congr 1
    · calc
        _ = ∑ e ∈ U, if edgeValue w e ≠ 0 then (1 : ZMod 2) else 0 := by
          apply sum_congr rfl
          intro e _
          by_cases h : edgeValue w e = 0
          · simp [h]
          · simp [eq_one_of_ne_zero _ h]
        _ = _ := sum_boole _ _
    · have prod_indicator (T : Finset (R × Fin 3)) (hT : T ⊆ U) :
          (∏ e ∈ T, edgeValue w e) = if T ⊆ S then 1 else 0 := by
        by_cases h : T ⊆ S
        · rw [if_pos h]
          exact prod_eq_one (fun e he => eq_one_of_ne_zero _ (mem_filter.mp (h he)).2)
        · rw [if_neg h]
          obtain ⟨e, he, notS⟩ := Finset.not_subset.mp h
          have hz : edgeValue w e = 0 := by
            by_contra! hn
            exact notS (mem_filter.mpr ⟨hT he, hn⟩)
          exact prod_eq_zero he hz
      calc
        _ = ∑ T ∈ U.powersetCard 2, if T ⊆ S then (1 : ZMod 2) else 0 := by
          apply sum_congr rfl
          intro T hT
          exact prod_indicator T (mem_powersetCard.mp hT).1
        _ = (((U.powersetCard 2).filter (fun T => T ⊆ S)).card : ZMod 2) := sum_boole _ _
        _ = _ := by
          have hSet : (U.powersetCard 2).filter (fun T => T ⊆ S) = S.powersetCard 2 := by
            ext T
            simp only [mem_filter, mem_powersetCard]
            exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
          rw [hSet, card_powersetCard]
  have right_support (x y : ZMod 2) :
      ((univ : Finset (Fin 3)).filter fun i => forms x y i ≠ 0).card =
        if x = 0 ∧ y = 0 then 0 else 2 := by
    simp only [forms]
    decide +revert
  have degree_zero_or_at_least_three (d : ℕ)
      (heval : (d : ZMod 2) + ((d.choose 2 : ℕ) : ZMod 2) = 0) : d = 0 ∨ 3 ≤ d := by
    by_contra! bad
    have small : d = 1 ∨ d = 2 := by omega
    rcases small with h | h
    · subst d
      exact (by decide : (↑(1 : ℕ) : ZMod 2) + ↑((1 : ℕ).choose 2) ≠ 0) heval
    · subst d
      exact (by decide : (↑(2 : ℕ) : ZMod 2) + ↑((2 : ℕ).choose 2) ≠ 0) heval
  have assignment : ∃ w : R × Fin 2 → ZMod 2, w ≠ 0 ∧ ∀ l ∈ T,
        eval w (badTest (univ.filter (fun e : R × Fin 3 => triples e.1 e.2 = l))) = 0 := by
    let test (l : L) := badTest (U l)
    have smaller : (∑ l ∈ T, (test l).totalDegree) < Fintype.card (R × Fin 2) := by
      calc
        _ ≤ ∑ _l ∈ T, (2 : ℕ) := sum_le_sum (fun l _ => test_degree (U l))
        _ < _ := by
          rw [sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
          change T.card * 2 < Fintype.card R * 2
          omega
    have even := char_dvd_card_solutions_of_sum_lt (s := T) (f := test) 2 smaller
    let Sol := {w : R × Fin 2 → ZMod 2 // ∀ l ∈ T, eval w (test l) = 0}
    let zero : Sol := ⟨0, by
      intro l _
      have he (e : R × Fin 3) : edgeValue (0 : R × Fin 2 → ZMod 2) e = 0 := by
        dsimp only [edgeValue, forms]
        split_ifs <;> simp
      simpa [test, he] using (eval_test (U l) (0 : R × Fin 2 → ZMod 2))⟩
    have many : 1 < Fintype.card Sol := by
      have pos : 0 < Fintype.card Sol := Fintype.card_pos_iff.mpr ⟨zero⟩
      obtain ⟨k, hk⟩ := even
      simp only [← Nat.card_eq_fintype_card] at hk pos ⊢
      change Nat.card Sol = 2 * k at hk
      omega
    let : Nontrivial Sol := Fintype.one_lt_card_iff_nontrivial.mp many
    obtain ⟨s, different⟩ := exists_ne zero
    exact ⟨s.val, fun h => different (Subtype.ext h),
      fun l hl => s.property l hl⟩
  obtain ⟨w, wne, roots⟩ := assignment
  let active (r : R) : Finset (Fin 3) := univ.filter (fun i => edgeValue w (r, i) ≠ 0)
  let pairs (r : R) := (active r).image (triples r)
  have size (r : R) : (pairs r).card = if w (r, 0) = 0 ∧ w (r, 1) = 0 then 0 else 2 := by
    rw [show pairs r = (active r).image (triples r) from rfl, card_image_of_injective _ (triples r).injective]
    exact right_support _ _
  have somePair : ∃ r, (pairs r).Nonempty := by
    by_contra! no
    apply wne
    funext x
    obtain ⟨r, i⟩ := x
    have count : (pairs r).card = 0 := card_eq_zero.mpr (no r)
    rw [size] at count
    split_ifs at count with h
    · fin_cases i <;> first | exact h.1 | exact h.2
  refine ⟨pairs, somePair, ?_, ?_, ?_⟩
  · intro r
    exact image_subset_image (subset_univ _)
  · intro r h
    have positive := card_pos.mpr h
    rw [size] at positive ⊢
    split_ifs at positive ⊢ <;> omega
  · intro l hl
    let S := (U l).filter (fun e => edgeValue w e ≠ 0)
    have rel (r : R) : l ∈ pairs r ↔ ∃ i : Fin 3, edgeValue w (r, i) ≠ 0 ∧ triples r i = l := by
      simp [pairs, active]
    have hCard : S.card = (univ.filter (fun r => l ∈ pairs r)).card := by
      refine card_bij (fun e _ => e.1) ?_ ?_ ?_
      · rintro ⟨r, i⟩ h
        have h' := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_univ _, (rel r).mpr ⟨i, h'.2, (mem_filter.mp h'.1).2⟩⟩
      · rintro ⟨r, i⟩ hi ⟨r', j⟩ hj eq
        change r = r' at eq
        subst r'
        congr 1
        apply (triples r).injective
        exact ((mem_filter.mp (mem_filter.mp hi).1).2).trans ((mem_filter.mp (mem_filter.mp hj).1).2).symm
      · intro r hr
        obtain ⟨i, hv, ht⟩ := (rel r).mp (mem_filter.mp hr).2
        exact ⟨(r, i), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ht⟩, hv⟩, rfl⟩
    have root : eval w (badTest (U l)) = 0 := roots l hl
    have hEval := eval_test (U l) w
    change eval w (badTest (U l)) = (S.card : ZMod 2) + ((S.card.choose 2 : ℕ) : ZMod 2) at hEval
    rw [root, hCard] at hEval
    exact degree_zero_or_at_least_three _ hEval.symm

/-- At equal color-class sizes, at most one left vertex needs exemption. -/
theorem exists_even_pairs_away_from {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (a : L) (balance : Fintype.card L ≤ Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  have smaller : ((univ : Finset L).erase a).card < Fintype.card R := by
    rw [card_erase_of_mem (mem_univ a), card_univ]
    have pos : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  obtain ⟨pairs, nonempty, subset, size, degree⟩ := exists_even_pairs_on triples _ smaller
  exact ⟨pairs, nonempty, subset, size, fun l h => degree l (mem_erase.mpr ⟨h, mem_univ _⟩)⟩

/-- With strictly more right triples, all used left vertices have degree at
least three. -/
theorem exists_even_pairs {L R : Type*} [Fintype L] [Fintype R]
    (triples : R → Fin 3 ↪ L) (strict : Fintype.card L < Fintype.card R) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ univ.image (triples r)) ∧
      (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  obtain ⟨pairs, nonempty, subset, size, degree⟩ :=
    exists_even_pairs_on triples univ (card_univ.trans_lt strict)
  exact ⟨pairs, nonempty, subset, size, fun l => degree l (mem_univ _)⟩

end Erdos64Polynomial

namespace Erdos64BipartiteProjection

open SimpleGraph Finset

universe u

open Classical in
/-- Join two copies across the deficient vertex. The joining edge belongs to no cycle. -/
private theorem double_min_defect {X : Type u} [Fintype X] (Q : SimpleGraph X)
    [DecidableRel Q.Adj] (a : X) (ha : 2 ≤ Q.degree a) (other : ∀ x ≠ a, 3 ≤ Q.degree x) :
    ∃ H : SimpleGraph (X ⊕ X), (∀ x, 3 ≤ H.degree x) ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ Q := by
  classical
  let H : SimpleGraph (X ⊕ X) := {
    Adj := fun x y => match x, y with
      | .inl u, .inl v | .inr u, .inr v => Q.Adj u v
      | .inl u, .inr v | .inr u, .inl v => u = a ∧ v = a
    symm := ⟨by intro x y h; cases x <;> cases y <;> simp_all [Q.adj_comm]⟩
    loopless := ⟨by intro x; cases x <;> exact Q.loopless.irrefl _⟩ }
  refine ⟨H, ?_, ?_⟩
  · have side (u : X) : H.neighborFinset (.inl u) =
        (Q.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (if u = a then {Sum.inr a} else ∅) := by
      ext (v | v) <;> by_cases h : u = a <;> simp [h, mem_neighborFinset, H, eq_comm]
    have side' (u : X) : H.neighborFinset (.inr u) =
        (Q.neighborFinset u).map ⟨Sum.inr, Sum.inr_injective⟩ ∪
          (if u = a then {Sum.inl a} else ∅) := by
      ext (v | v) <;> by_cases h : u = a <;> simp [h, mem_neighborFinset, H, eq_comm]
    intro x
    rw [← card_neighborFinset_eq_degree]
    cases x with
    | inl u =>
      rw [side]
      by_cases hu : u = a
      · subst u; simpa using Nat.succ_le_succ ha
      · simpa [hu] using other u hu
    | inr u =>
      rw [side']
      by_cases hu : u = a
      · subst u; simpa using Nat.succ_le_succ ha
      · simpa [hu] using other u hu
  intro m hm contained
  obtain ⟨start, c, hc, hlen⟩ := (cycleGraph_isContained_iff hm).mp contained
  let bridge : Sym2 (X ⊕ X) := s(Sum.inl a, Sum.inr a)
  have sameSide : ∀ {x y : X ⊕ X} (w : H.Walk x y), bridge ∉ w.edges → x.isLeft = y.isLeft := by
    intro x y w
    induction w with
    | nil => intro _; rfl
    | @cons x y z hxy w ih =>
      intro h
      have h₁ : s(x,y) ≠ bridge := fun e => h (by simp [e])
      have h₂ : bridge ∉ w.edges := fun e => h (by simp [e])
      have hs : x.isLeft = y.isLeft := by
        cases x <;> cases y
        · rfl
        · obtain ⟨rfl,rfl⟩ := hxy; exact (h₁ rfl).elim
        · obtain ⟨rfl,rfl⟩ := hxy; exact (h₁ Sym2.eq_swap).elim
        · rfl
      exact hs.trans (ih h₂)
  have hb : H.IsBridge bridge := by
    apply isBridge_iff_forall_walk_mem_edges.mpr
    intro w
    by_contra nh
    have eq := sameSide w nh
    simp at eq
  have avoided := hb.notMem_edges_of_isCycle hc
  let U : SimpleGraph (X ⊕ X) := Q.sum Q
  have inside (e : Sym2 (X ⊕ X)) (he : e ∈ c.edges) : e ∈ U.edgeSet := by
    have old := c.edges_subset_edgeSet he
    have diff : e ≠ bridge := fun h => avoided (h ▸ he)
    induction e using Sym2.inductionOn with
    | hf x y =>
      cases x <;> cases y
      · exact old
      · obtain ⟨rfl,rfl⟩ := old; exact (diff rfl).elim
      · obtain ⟨rfl,rfl⟩ := old; exact (diff Sym2.eq_swap).elim
      · exact old
  let collapse : X ⊕ X → X := Sum.elim id id
  let fold : U →g Q := ⟨collapse, by
    rintro (x | x) (y | y) h
    · exact h
    · cases h
    · cases h
    · exact h⟩
  let d := (c.transfer U inside).map fold
  have hl : d.length = m := by simpa [d] using hlen
  have hs (x : X ⊕ X) (hx : x ∈ c.support) : start.isLeft = x.isLeft :=
    sameSide (c.takeUntil x hx) (fun e => avoided (c.edges_takeUntil_subset_edges hx e))
  have hn : d.support.tail.Nodup := by
    rw [show d.support = c.support.map collapse by simp [d, fold], ← List.map_tail]
    apply (List.nodup_map_iff_inj_on hc.support_nodup).mpr
    intro x hx y hy he
    have side := (hs x (List.mem_of_mem_tail hx)).symm.trans (hs y (List.mem_of_mem_tail hy))
    cases x <;> cases y <;> simp_all [collapse]
  have hdc : d.IsCycle := by
    have dnil : ¬d.Nil := by
      intro h
      have hz : d.length = 0 := by rw [h.eq_nil]; rfl
      omega
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, hl ▸ hm⟩
    rw [Walk.isPath_def, d.support_tail_of_not_nil dnil]
    exact hn
  exact (cycleGraph_isContained_iff hm).mpr ⟨_, d, hdc, hl⟩

open Classical in
private theorem complete_or_keep {X : Type u} [Fintype X] (Q : SimpleGraph X)
    (a : X) (ha : 2 ≤ Q.degree a) (other : ∀ x ≠ a, 3 ≤ Q.degree x) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      (∀ w, 3 ≤ H.degree w) ∧ Fintype.card W ≤ 2 * Fintype.card X ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ Q := by
  by_cases h : 3 ≤ Q.degree a
  · refine ⟨X, inferInstance, Q, ⟨a⟩, ?_, by omega, fun _ _ h => h⟩
    intro x
    by_cases hx : x = a
    · exact hx.symm ▸ h
    · exact other x hx
  · obtain ⟨H, hd, lift⟩ := double_min_defect Q a ha other
    exact ⟨X ⊕ X, inferInstance, H, ⟨Sum.inl a⟩, hd, by rw [Fintype.card_sum]; omega, lift⟩

open Classical in
private theorem degree_remove_vertex {X : Type u} [Fintype X] (Q : SimpleGraph X)
    [DecidableRel Q.Adj] (a : X) (x : {y : X // y ≠ a}) :
    (Q.induce {y | y ≠ a}).degree x = if Q.Adj x.val a then Q.degree x.val - 1 else Q.degree x.val := by
  classical
  let S : Set X := {y | y ≠ a}
  have h := Q.map_neighborFinset_induce (s := S) x
  have he : Q.neighborFinset x.val ∩ S.toFinset = (Q.neighborFinset x.val).erase a := by
    ext y
    simp [S, and_comm]
  rw [he] at h
  have hc := congrArg Finset.card h
  rw [card_map, card_neighborFinset_eq_degree] at hc
  change (Q.induce S).degree x = _
  rw [hc]
  by_cases ha : Q.Adj x.val a
  · rw [if_pos ha, card_erase_of_mem ((Q.mem_neighborFinset _ _).mpr ha), card_neighborFinset_eq_degree]
  · rw [if_neg ha, erase_eq_of_notMem (by simpa using ha), card_neighborFinset_eq_degree]

open Classical in
private theorem repair_min_defect {X : Type u} [Fintype X] (Q : SimpleGraph X)
    (a : X) (ha : 0 < Q.degree a) (other : ∀ x ≠ a, 3 ≤ Q.degree x) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      (∀ w, 3 ≤ H.degree w) ∧ Fintype.card W ≤ 2 * Fintype.card X ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph m ⊑ Q := by
  classical
  by_cases hd : 2 ≤ Q.degree a
  · exact complete_or_keep Q a hd other
  have one : Q.degree a = 1 := by omega
  obtain ⟨y, adj, unique⟩ := Q.degree_eq_one_iff_existsUnique_adj.mp one
  let S : Set X := {z | z ≠ a}
  let b : S := ⟨y, adj.ne.symm⟩
  let Q' := Q.induce S
  have bdegree : 2 ≤ Q'.degree b := by
    change 2 ≤ (Q.induce {z | z ≠ a}).degree b
    rw [degree_remove_vertex Q a b, if_pos adj.symm]
    have h := other y adj.ne.symm
    change 2 ≤ Q.degree y - 1
    omega
  have hnormal (w : S) (hw : w ≠ b) : 3 ≤ Q'.degree w := by
    have hnot : ¬Q.Adj w.val a := fun h => hw (Subtype.ext (unique _ h.symm))
    change 3 ≤ (Q.induce {z | z ≠ a}).degree w
    rw [degree_remove_vertex Q a w, if_neg hnot]
    exact other w.val w.prop
  obtain ⟨W, inst, H, ne, h, size, lift⟩ := complete_or_keep Q' b bdegree hnormal
  have bound : Fintype.card S ≤ Fintype.card X :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine ⟨W, inst, H, ne, h, ?_, ?_⟩
  · let := inst
    omega
  · exact fun m hm h => (lift m hm h).trans (SimpleGraph.Embedding.induce S).isContained

open Classical in
/-- Nontrivial pairs of selected incidences contract to a smaller graph of minimum degree
at least three, allowing one selected left degree to be less than three. -/
theorem project_pairs {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V) (apart : ∀ l r, front l ≠ back r)
    (balance : Fintype.card L ≤ Fintype.card R) (three : 3 ≤ Fintype.card L)
    (a : L) (pairs : R → Finset L) (somePair : ∃ r, (pairs r).Nonempty)
    (adj : ∀ r l, l ∈ pairs r → G.Adj (front l) (back r))
    (pairSize : ∀ r, (pairs r).Nonempty → (pairs r).card = 2)
    (leftDegrees : ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d)
    (no4 : ¬cycleGraph 4 ⊑ G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      (∀ w, 3 ≤ H.degree w) ∧ Fintype.card W < Fintype.card V ∧
      ∀ m, 3 ≤ m → cycleGraph m ⊑ H → cycleGraph (2*m) ⊑ G := by
  classical
  let rel (l : L) (r : R) := G.Adj (front l) (back r)
  let f : L ⊕ R → V := Sum.elim front back
  have injective : Function.Injective f := by
    rintro (l | r) (l' | r') h
    · exact congrArg Sum.inl (front.injective h)
    · exact (apart l r' h).elim
    · exact (apart l' r h.symm).elim
    · exact congrArg Sum.inr (back.injective h)
  have sides : Fintype.card L + Fintype.card R ≤ Fintype.card V := by
    simpa only [Fintype.card_sum] using Fintype.card_le_of_injective f injective
  let d (l : L) := (univ.filter (fun r => l ∈ pairs r)).card
  let S : Finset L := univ.filter (fun l => 0 < d l)
  have memS {l : L} {r : R} (hl : l ∈ pairs r) : l ∈ S :=
    mem_filter.mpr ⟨mem_univ _, card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hl⟩⟩⟩
  have included (r : R) : pairs r ⊆ S.filter (fun l => rel l r) :=
    fun l hl => mem_filter.mpr ⟨memS hl, adj r l hl⟩
  obtain ⟨Q, count, lift⟩ := Erdos64Parity.contract_pairs rel G front back apart
    (fun _ _ h => h) no4 S pairs included pairSize
  have positive (l : S) : 0 < Q.degree l := (count l).symm ▸ (mem_filter.mp l.prop).2
  have other (l : S) (h : l.val ≠ a) : 3 ≤ Q.degree l := by
    rcases leftDegrees l.val h with hz | h3
    · have hpos := positive l
      rw [count] at hpos
      omega
    · exact (count l).symm ▸ h3
  have subCard : Fintype.card S ≤ Fintype.card L :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hS : Nonempty S := by
    obtain ⟨r, l, hl⟩ := somePair
    exact ⟨⟨l, memS hl⟩⟩
  by_cases ha : a ∈ S
  · let z : S := ⟨a, ha⟩
    have normal (l : S) (h : l ≠ z) : 3 ≤ Q.degree l := other l (fun e => h (Subtype.ext e))
    have total : (∑ l : S, Q.degree l) ≤ 2 * Fintype.card R := by
      have hfilter (r : R) : S.filter (fun l => l ∈ pairs r) = pairs r := by
        ext l
        exact mem_filter.trans ⟨And.right, fun h => ⟨memS h, h⟩⟩
      calc
        _ = ∑ l : S, (univ.filter (fun r => l.val ∈ pairs r)).card := sum_congr rfl (fun l _ => count l)
        _ = ∑ l ∈ S, (univ.filter (fun r => l ∈ pairs r)).card := by rw [← sum_attach S]; rfl
        _ = ∑ r : R, (pairs r).card := by
          simpa only [bipartiteAbove, bipartiteBelow, hfilter] using
            sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun l r => l ∈ pairs r) (s := S) (t := univ)
        _ ≤ ∑ _r : R, 2 := by
          apply sum_le_sum
          intro r _
          by_cases h : (pairs r).Nonempty
          · exact (pairSize r h).le
          · simp [Finset.not_nonempty_iff_eq_empty.mp h]
        _ = _ := by simp [Nat.mul_comm]
    have lower : 3 * (Fintype.card S - 1) + 1 ≤ (∑ l : S, Q.degree l) := by
      have le : (∑ _l ∈ (univ : Finset S).erase z, 3) ≤ ∑ l ∈ (univ : Finset S).erase z, Q.degree l :=
        sum_le_sum (fun l hl => normal l (mem_erase.mp hl).1)
      have hsum : (∑ l ∈ (univ : Finset S).erase z, Q.degree l) + Q.degree z = ∑ l : S, Q.degree l :=
        sum_erase_add _ _ (mem_univ z)
      have hc : (∑ _l ∈ (univ : Finset S).erase z, 3) = 3 * (Fintype.card S - 1) := by
        simp [Nat.mul_comm]
      have hz := positive z
      omega
    have less : 2 * Fintype.card S < Fintype.card V := by
      by_cases eq : Fintype.card L = Fintype.card R
      · omega
      · omega
    obtain ⟨W, fin, H, ne, reg, size, project⟩ := repair_min_defect Q z (positive z) normal
    exact ⟨W, fin, H, ne, reg, size.trans_lt less, fun m hm h => lift m hm (project m hm h)⟩
  · have reg (l : S) : 3 ≤ Q.degree l := other l (fun e => ha (e ▸ l.prop))
    exact ⟨S, inferInstance, Q, hS, reg, by omega, lift⟩

end Erdos64BipartiteProjection


namespace Erdos64Cut
open Finset SimpleGraph
open scoped Classical
universe u

/-- A cut with at least as many triple suppliers as endpoints gives an
original square or a smaller graph with minimum degree three. -/
theorem majority_of_smaller {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r) (size : Fintype.card L ≤ Fintype.card R)
    (three : 3 ≤ Fintype.card L) (triples : R → Fin 3 ↪ L)
    (edges : ∀ r i, G.Adj (front (triples r i)) (back r))
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases square : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,square⟩
  have nonemptyL : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := nonemptyL
  obtain ⟨pairs, used, within, counts, degrees⟩ :=
    Erdos64Polynomial.exists_even_pairs_away_from triples a size
  have adjacent (r : R) (l : L) (h : l ∈ pairs r) : G.Adj (front l) (back r) := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (within r h)
    exact eq ▸ edges r i
  obtain ⟨W,finW,Q,nonemptyW,minimum,less,lift⟩ :=
    Erdos64BipartiteProjection.project_pairs G front back apart size three a pairs used
      adjacent counts degrees square
  obtain ⟨k,hk,copy⟩ := small W Q less (Q.le_minDegree_of_forall_le_degree 3 minimum)
  have lower : 3 ≤ 2^k := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
  refine ⟨k+1,by omega,?_⟩
  rw [pow_succ,Nat.mul_comm (2^k) 2]
  exact lift (2^k) lower copy

/-- The strict cut inequality in any minimum-order counterexample. -/
theorem strict_cut {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) (S : Finset V) (nonempty : S.Nonempty) :
    (univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)).card < S.card := by
  classical
  by_contra! many
  let B := univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)
  change S.card ≤ B.card at many
  have right (r : B) : r.val ∉ S ∧ 3 ≤ (G.neighborFinset r.val ∩ S).card :=
    (mem_filter.mp r.prop).2
  have build (r : B) : ∃ e : Fin 3 ↪ S, ∀ i, G.Adj (e i).val r.val := by
    obtain ⟨T, inside, count⟩ := exists_subset_card_eq (right r).2
    let index := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans count)).symm
    have subset (i : Fin 3) := Finset.mem_inter.mp (inside (index i).prop)
    refine ⟨⟨fun i => ⟨(index i).val,(subset i).2⟩,?_⟩,?_⟩
    · intro i j eq
      exact index.injective (Subtype.ext (congrArg (fun w : S => w.val) eq))
    · intro i
      exact ((G.mem_neighborFinset ..).mp (subset i).1).symm
  choose triples edge using build
  have nonemptyB : B.Nonempty := card_pos.mp ((card_pos.mpr nonempty).trans_le many)
  obtain ⟨v,hv⟩ := nonemptyB
  have order := Fintype.card_le_of_injective _ (triples ⟨v,hv⟩).injective
  apply bad
  exact majority_of_smaller G (Function.Embedding.subtype (fun x => x ∈ S))
    (Function.Embedding.subtype (fun x => x ∈ B))
    (fun l r eq => (right r).1 ((show l.val = r.val from eq) ▸ l.prop))
    (by simpa using many) (by simpa using order)
    triples edge small


end Erdos64Cut

/- Independent sets expand by at least three neighbors in the relevant range
in a minimum-order cubic counterexample to Erdős–Gyárfás. -/
namespace Erdos64Expansion
open SimpleGraph Finset Erdos64Parity
open scoped Classical
universe u

theorem independent_expansion_of_smaller_cubic {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → Nonempty W → (∀ w, Q.degree w = 3) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q)
    (S : Finset V) (indep : G.IsIndepSet (S : Set V)) (two : 2 ≤ S.card)
    (half : 2 * S.card < Fintype.card V) : S.card + 3 ≤ (S.biUnion (fun v => G.neighborFinset v)).card := by
  classical
  let incidenceGraph {L R : Type u} (rel : L → R → Prop) : SimpleGraph (L ⊕ R) := {
    Adj
      | .inl l, .inr r => rel l r
      | .inr r, .inl l => rel l r
      | _, _ => False
    symm := ⟨fun x y => by cases x <;> cases y <;> exact id⟩
    loopless := ⟨fun x => by cases x <;> exact id⟩ }

  let syndrome {L R : Type u} [Fintype R] (a : L → R → Prop) [DecidableRel a] (S : Finset L) : Finset R :=
    univ.filter (fun r => Odd ((S.filter (fun l => a l r)).card))

  let addLeaves {A B D : Type u} (b : A → B → Prop) (owner : D → A)
      (x : A) : B ⊕ D → Prop := Sum.elim (b x) (fun d => x = owner d)

  let CubicWitness (limit : ℕ) : Prop :=
    ∃ (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      Nonempty W ∧ Fintype.card W ≤ limit ∧ (∀ x, Q.degree x = 3) ∧
        (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q)

  -- An injective incidence map which hits no singleton has a two-dimensional quotient.
  have binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
    decide +revert

  have self_add_zero {Q : Type u} [AddCommGroup Q] [Module (ZMod 2) Q] (x : Q) :
      x + x = 0 := by
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

  have triple_injective {R Q : Type u} [AddCommGroup Q] [Module (ZMod 2) Q]
      (N : Finset R) (hN : N.card = 3) (v : R → Q) (hnz : ∀ r, v r ≠ 0)
      (hzero : ∑ r ∈ N, v r = 0) : Set.InjOn v (N : Set R) := by
    classical
    intro r hr s hs eq
    by_contra ne
    have hcard : ((N.erase r).erase s).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, hs⟩), card_erase_of_mem hr, hN]
    obtain ⟨t, ht⟩ := card_eq_one.mp hcard
    have h1 := sum_erase_add N v hr
    have h2 := sum_erase_add (N.erase r) v (mem_erase.mpr ⟨Ne.symm ne, hs⟩)
    rw [ht, sum_singleton] at h2
    rw [← h2, hzero, eq, add_assoc, self_add_zero, add_zero] at h1
    exact hnz t h1

  have small_syndrome_or_rainbow {L R : Type u} [Fintype L] [Fintype R]
      (a : L → R → Prop) [DecidableRel a]
      (hleft : ∀ l, ((univ : Finset R).filter (a l)).card = 3)
      (hsize : 2 ≤ Fintype.card L) (hcard : Fintype.card R ≤ Fintype.card L + 2) :
      (∃ S : Finset L, S.Nonempty ∧
        (syndrome a S = ∅ ∨ ∃ r, syndrome a S = {r})) ∨
      (∃ color : R → Fin 3, Fintype.card R = Fintype.card L + 2 ∧
        ∀ l i, ∃! r, a l r ∧ color r = i) := by
    classical
    by_cases hsmall : ∃ S : Finset L, S.Nonempty ∧
        (syndrome a S = ∅ ∨ ∃ r, syndrome a S = {r})
    · exact Or.inl hsmall
    right
    let B : (L → ZMod 2) →ₗ[ZMod 2] (R → ZMod 2) :=
      { toFun := fun w r => ∑ l ∈ univ.filter (fun l => a l r), w l
        map_add' := by
          intro w z
          ext r
          simp [Finset.sum_add_distrib]
        map_smul' := by
          intro c w
          ext r
          simp [Finset.mul_sum] }
    let selection (w : L → ZMod 2) : Finset L := univ.filter (fun l => w l ≠ 0)
    have coordinate (w : L → ZMod 2) (r : R) :
        B w r = (((selection w).filter (fun l => a l r)).card : ZMod 2) := by
      change (∑ l ∈ univ.filter (fun l => a l r), w l) = _
      rw [← sum_filter_of_ne (p := fun l => w l ≠ 0) (fun _ _ hn => hn)]
      have filters : (univ.filter (fun l => a l r)).filter (fun l => w l ≠ 0) =
          (selection w).filter (fun l => a l r) := by
        ext l
        simp only [selection, mem_filter, mem_univ, true_and]
        exact and_comm
      rw [filters]
      calc
        _ = ∑ _l ∈ (selection w).filter (fun l => a l r), (1 : ZMod 2) := by
          apply sum_congr rfl
          intro l hl
          exact (binary (w l)).resolve_left (mem_filter.mp (mem_filter.mp hl).1).2
        _ = _ := by simp
    have memSyndrome (w : L → ZMod 2) (r : R) :
        r ∈ syndrome a (selection w) ↔ B w r ≠ 0 := by
      simp only [coordinate, ne_eq, ZMod.natCast_eq_zero_iff,
        syndrome, mem_filter, mem_univ, true_and,
        ← even_iff_two_dvd, Nat.not_even_iff_odd]
    have sel_nonempty (w : L → ZMod 2) (hn : w ≠ 0) : (selection w).Nonempty := by
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hn
      exact ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩⟩
    have inj : Function.Injective B := by
      apply (LinearMap.ker_eq_bot).mp
      rw [Submodule.eq_bot_iff]
      intro w hw
      by_contra hn
      apply hsmall
      refine ⟨selection w, sel_nonempty w hn, Or.inl ?_⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact (memSyndrome w r).mp hr
        (congrFun (LinearMap.mem_ker.mp hw) r)
    let E (r : R) : R → ZMod 2 := Pi.single r 1
    let Q := (R → ZMod 2) ⧸ B.range
    let q : (R → ZMod 2) →ₗ[ZMod 2] Q := B.range.mkQ
    let label (r : R) : Q := q (E r)
    have nonzero (r : R) : label r ≠ 0 := by
      intro h
      obtain ⟨w, hw⟩ : E r ∈ B.range := (Submodule.Quotient.mk_eq_zero B.range).mp h
      have hn : w ≠ 0 := by
        intro he
        rw [he, map_zero] at hw
        have hz := congrFun hw r
        simp [E] at hz
      apply hsmall
      refine ⟨selection w, sel_nonempty w hn, Or.inr ⟨r, ?_⟩⟩
      ext s
      rw [memSyndrome, hw, mem_singleton]
      by_cases hs : s = r <;> simp [E, hs]
    let N (l : L) := univ.filter (a l)
    have label_sum (l : L) : ∑ r ∈ N l, label r = 0 := by
      change (∑ r ∈ N l, q (E r)) = 0
      rw [← map_sum]
      have h : ∑ r ∈ N l, E r = B (Pi.single l 1) := by
        ext r
        rw [Finset.sum_apply]
        change (∑ s ∈ N l, E s r) = ∑ j ∈ univ.filter (fun j => a j r), Pi.single l 1 j
        by_cases ha : a l r
        · rw [sum_eq_single r, sum_eq_single l]
          · simp [E]
          · intro j _ hj
            simp [hj]
          · exact fun h => (h (mem_filter.mpr ⟨mem_univ _, ha⟩)).elim
          · intro s _ hs
            simp [E, Ne.symm hs]
          · exact fun h => (h (mem_filter.mpr ⟨mem_univ _, ha⟩)).elim
        · rw [sum_eq_zero, sum_eq_zero]
          · intro j hj
            have ne : j ≠ l := fun he => ha (he ▸ (mem_filter.mp hj).2)
            simp [ne]
          · intro s hs
            have ne : r ≠ s := fun he => ha (he ▸ (mem_filter.mp hs).2)
            simp [E, ne]
      rw [h]
      exact (Submodule.Quotient.mk_eq_zero B.range).mpr ⟨_, rfl⟩
    have injects (l : L) : Set.InjOn label (N l : Set R) :=
      triple_injective (N l) (hleft l) label nonzero (label_sum l)
    let : Finite Q := Finite.of_surjective q B.range.mkQ_surjective
    let : Fintype Q := Fintype.ofFinite Q
    let Qnz := {v : Q // v ≠ 0}
    let colors (l : L) (r : N l) : Qnz := ⟨label r, nonzero r⟩
    have colors_inj (l : L) : Function.Injective (colors l) := by
      intro r s eq
      exact Subtype.ext (injects l r.property s.property (congrArg Subtype.val eq))
    have dimsum := B.range.finrank_quotient_add_finrank
    have dimrange : Module.finrank (ZMod 2) B.range = Fintype.card L := by
      rw [← (LinearEquiv.ofInjective B inj).finrank_eq, Module.finrank_pi]
    rw [dimrange, Module.finrank_pi] at dimsum
    change Module.finrank (ZMod 2) Q + Fintype.card L = Fintype.card R at dimsum
    have dimle : Module.finrank (ZMod 2) Q ≤ 2 := by omega
    have cardQ : Fintype.card Q = 2 ^ Module.finrank (ZMod 2) Q := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Q), ZMod.card 2]
    have cardEq : Fintype.card Qnz = Fintype.card Q - 1 := by
      change Fintype.card {v : Q // ¬ v = 0} = _
      rw [Fintype.card_subtype_compl]
      congr 1
    obtain ⟨l₀⟩ : Nonempty L := Fintype.card_pos_iff.mp (by omega)
    have Ncard (l : L) : (N l).card = 3 := hleft l
    have card3 : 3 ≤ Fintype.card Qnz := by
      simpa only [Fintype.card_coe, Ncard l₀] using
        (Fintype.card_le_of_injective (colors l₀) (colors_inj l₀))
    have card4 : Fintype.card Q ≤ 4 := by
      rw [cardQ]
      exact Nat.pow_le_pow_right (by decide) dimle
    have dim2 : Module.finrank (ZMod 2) Q = 2 := by
      have hlt : Module.finrank (ZMod 2) Q < 2 → Fintype.card Q ≤ 2 := by
        intro hh
        rw [cardQ]
        exact Nat.pow_le_pow_right (by decide) (show Module.finrank (ZMod 2) Q ≤ 1 by omega)
      omega
    have exact3 : Fintype.card Qnz = 3 := by omega
    let c := Fintype.equivFinOfCardEq exact3
    let color (r : R) := c ⟨label r, nonzero r⟩
    refine ⟨color, by omega, ?_⟩
    intro l i
    have surj : Function.Surjective (colors l) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨colors_inj l, by rw [Fintype.card_coe, exact3, Ncard]⟩).2
    obtain ⟨r, hr⟩ := surj (c.symm i)
    refine ⟨r, ⟨(mem_filter.mp r.property).2, ?_⟩, ?_⟩
    · change c (colors l r) = i
      rw [hr, Equiv.apply_symm_apply]
    · intro s hs
      have hcolor : colors l (⟨s, mem_filter.mpr ⟨mem_univ _, hs.1⟩⟩ : N l) = colors l r := by
        apply c.injective
        have hcolor_r : c (colors l r) = i := by rw [hr, Equiv.apply_symm_apply]
        exact hs.2.trans hcolor_r.symm
      exact congrArg Subtype.val (colors_inj l hcolor)

  -- A selection with at most one odd right vertex contracts to a cubic graph,
  -- possibly after doubling across the unique degree defect.
  have cubic_of_small_syndrome {L : Type u} {R : Type u} [Fintype L] [Fintype R] [Nonempty L]
      (rel chosen : L → R → Prop) [DecidableRel rel] [DecidableRel chosen]
      (within : ∀ l r, chosen l r → rel l r)
      (smallSyndrome : ∃ S : Finset L, S.Nonempty ∧ (syndrome chosen S).card ≤ 1)
      (left : ∀ l, (univ.filter (chosen l)).card = 3)
      (right : ∀ r, (univ.filter (fun l => chosen l r)).card ≤ 3)
      (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ incidenceGraph rel) :
      ∃ (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
        Nonempty W ∧ Fintype.card W ≤ 2 * Fintype.card L ∧
        (∀ x, Q.degree x = 3) ∧ (∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ Q) := by
    classical
    obtain ⟨S, someS, atMost⟩ := smallSyndrome
    let hits (r : R) := S.filter (fun l => chosen l r)
    have bound (r : R) : (hits r).card ≤ 3 :=
      (card_le_card (filter_subset_filter _ (subset_univ S))).trans (right r)
    have included (r : R) : hits r ⊆ S.filter (fun l => rel l r) := by
      intro l hl
      exact mem_filter.mpr ⟨(mem_filter.mp hl).1, within l r (mem_filter.mp hl).2⟩
    have no4 : ¬ cycleGraph 4 ⊑ incidenceGraph rel := bad 2 (by decide)
    have cardS : Fintype.card S ≤ Fintype.card L :=
      Fintype.card_le_of_injective (fun s : S => s.val) Subtype.val_injective
    have noDyadic {W : Type u} (Q : SimpleGraph W)
        (lift : ∀ m, 3 ≤ m → cycleGraph m ⊑ Q → cycleGraph (2 * m) ⊑ incidenceGraph rel)
        (k : ℕ) (hk : 2 ≤ k) (hcycle : cycleGraph (2 ^ k) ⊑ Q) : False := by
      have hm : 3 ≤ 2 ^ k := (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
      apply bad (k + 1) (by omega)
      rw [pow_succ, Nat.mul_comm]
      exact lift _ hm hcycle
    by_cases noOdd : syndrome chosen S = ∅
    · have even (r : R) : Even (hits r).card := by
        apply Nat.not_odd_iff_even.mp
        intro odd
        have member : r ∈ syndrome chosen S := mem_filter.mpr ⟨mem_univ _, odd⟩
        rw [noOdd] at member
        exact notMem_empty _ member
      obtain ⟨Q, count, lift⟩ := contract_pairs rel (incidenceGraph rel) ⟨Sum.inl, Sum.inl_injective⟩
        ⟨Sum.inr, Sum.inr_injective⟩ (fun _ _ h => by cases h) (fun _ _ h => h) no4 S hits included
        (fun r h => card_two_of_even _ h (bound r) (even r))
      have degree (x : S) : Q.degree x = 3 := by
        rw [count, ← left x.val]
        congr 1
        ext r
        simp [hits, x.property]
      refine ⟨S, inferInstance, Q, fun _ _ => Classical.propDecidable _, ?_, ?_, degree, noDyadic Q lift⟩
      · exact ⟨⟨someS.choose, someS.choose_spec⟩⟩
      · omega
    · obtain ⟨r₀, hr₀⟩ := nonempty_iff_ne_empty.mpr noOdd
      have odd : Odd (hits r₀).card := (mem_filter.mp hr₀).2
      have even (r : R) (hr : r ≠ r₀) : Even (hits r).card := by
        apply Nat.not_odd_iff_even.mp
        intro h
        have member : r ∈ syndrome chosen S := mem_filter.mpr ⟨mem_univ _, h⟩
        exact hr ((Finset.card_le_one.mp atMost) r member r₀ hr₀)
      have oddSize : 0 < (hits r₀).card ∧ ((hits r₀).card = 1 ∨ (hits r₀).card = 3) := by
        obtain ⟨k, hk⟩ := odd
        have h := bound r₀
        omega
      obtain ⟨w, hw⟩ := card_pos.mp oddSize.1
      let z : S := ⟨w, (mem_filter.mp hw).1⟩
      let pairs (r : R) := if r = r₀ then (hits r).erase w else hits r
      have pairsSubset (r : R) : pairs r ⊆ hits r := by
        by_cases h : r = r₀
        · simpa only [pairs, if_pos h] using (erase_subset w (hits r))
        · simp [pairs, h]
      have pairSize (r : R) (hn : (pairs r).Nonempty) : (pairs r).card = 2 := by
        by_cases h : r = r₀
        · subst r
          have hp := card_pos.mpr hn
          simp only [pairs, if_pos rfl, card_erase_of_mem hw] at hp ⊢
          have h := oddSize.2
          omega
        · have ne : (hits r).Nonempty := by simpa only [pairs, if_neg h] using hn
          simpa only [pairs, if_neg h] using card_two_of_even _ ne (bound r) (even r h)
      obtain ⟨Q, count, lift⟩ := contract_pairs rel (incidenceGraph rel) ⟨Sum.inl, Sum.inl_injective⟩
        ⟨Sum.inr, Sum.inr_injective⟩ (fun _ _ h => by cases h) (fun _ _ h => h) no4 S pairs
        (fun r => (pairsSubset r).trans (included r)) pairSize
      have pair_mem (x : S) (r : R) :
          x.val ∈ pairs r ↔ chosen x.val r ∧ (r ≠ r₀ ∨ x.val ≠ w) := by
        by_cases h : r = r₀ <;> simp [pairs, hits, h, x.property, and_comm]
      have countedRoot : univ.filter (fun r => z.val ∈ pairs r) =
          (univ.filter (chosen w)).erase r₀ := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_erase, pair_mem]
        simp [z, and_comm]
      have rootDegree : Q.degree z = 2 := by
        rw [count, countedRoot, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩),
          left]
      have other (x : S) (hx : x ≠ z) : Q.degree x = 3 := by
        have ne : x.val ≠ w := fun h => hx (Subtype.ext h)
        have counted : univ.filter (fun r => x.val ∈ pairs r) = univ.filter (chosen x.val) := by
          ext r
          simp [pair_mem, ne]
        rw [count, counted, left]
      obtain ⟨H, degree, carry⟩ := Erdos64Double.complete_defect Q z rootDegree other
      refine ⟨S ⊕ S, inferInstance, H, fun _ _ => Classical.propDecidable _, ⟨Sum.inl z⟩, ?_,
        degree, noDyadic H (fun m hm c => lift m hm (carry m hm c))⟩
      rw [Fintype.card_sum]
      omega

  -- Interleave distinct right witnesses to lift every projected cycle.
  have lift_edge_witnesses {X Y Z : Type u} {F : SimpleGraph X} {G : SimpleGraph Z}
      (front : X → Z) (back : Y → Z) (hf : Function.Injective front) (hb : Function.Injective back)
      (apart : ∀ x y, front x ≠ back y) (hit : X → Y → Prop)
      (edge : ∀ {x z}, F.Adj x z → ∃ y, hit x y ∧ hit z y)
      (atMost : ∀ {x z y}, F.Adj x z → hit x y → hit z y → ∀ w, hit w y → w = x ∨ w = z)
      (adj : ∀ x y, hit x y → G.Adj (front x) (back y)) :
      ∀ m, 3 ≤ m → cycleGraph m ⊑ F → cycleGraph (2*m) ⊑ G := by
    intro m hm hc
    obtain ⟨c⟩ := hc
    let : NeZero m := ⟨by omega⟩
    have step (i : Fin m) : F.Adj (c i) (c (i+1)) := by
      apply c.toHom.map_rel'
      apply cycleGraph_adj'.mpr
      right
      simp [Nat.mod_eq_of_lt (show 1 < m by omega)]
    choose mid hfirst hsecond using fun i => edge (step i)
    have midInj : Function.Injective mid := by
      intro i j e
      have contains (x : X) (hx : hit x (mid j)) : x = c i ∨ x = c (i+1) :=
        atMost (step i) (e ▸ hfirst i) (e ▸ hsecond i) x hx
      rcases contains (c j) (hfirst j) with e1 | e1
      · exact (c.injective e1).symm
      · have jnext : j = i+1 := c.injective e1
        rcases contains (c (j+1)) (hsecond j) with e2 | e2
        · have e3 : j+1 = i := c.injective e2
          have twozero : (1 : Fin m)+1 = 0 := add_left_cancel
            (show i+(1+1) = i+0 by rw [← add_assoc, ← jnext, e3, add_zero])
          have bad : (2 : ℕ) = 0 := by
            simpa only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < m by omega),
              Nat.mod_eq_of_lt (show 1+1 < m by omega)] using congrArg Fin.val twozero
          exact (by decide : ¬ (2 : ℕ) = 0) bad |>.elim
        · exact (add_right_cancel (c.injective e2)).symm
    exact interleave_cycle G hm (fun i => front (c i)) (back ∘ mid)
      (hf.comp c.injective) (hb.comp midInj) (fun i j => apart (c i) (mid j))
      (fun i => adj _ _ (hfirst i)) (fun i => (adj _ _ (hsecond i)).symm)

  have strip_leaves {A B D : Type u} (b : A → B → Prop) (owner : D → A)
      {m : ℕ} (hm : 3 ≤ m) (hc : cycleGraph m ⊑ incidenceGraph (addLeaves b owner)) :
      cycleGraph m ⊑ incidenceGraph b := by
    classical
    obtain ⟨c⟩ := hc
    let inc : A ⊕ B → A ⊕ (B ⊕ D) := Sum.map id Sum.inl
    have only (d : D) {z} (h : (incidenceGraph (addLeaves b owner)).Adj
        (Sum.inr (Sum.inr d)) z) : z = Sum.inl (owner d) := by
      cases z with
      | inl x => exact congrArg Sum.inl h
      | inr y => exact h.elim
    have inside (i : Fin m) : ∃ x, inc x = c i := by
      cases h : c i with
      | inl x => exact ⟨Sum.inl x, rfl⟩
      | inr z =>
        cases z with
        | inl y => exact ⟨Sum.inr y, rfl⟩
        | inr d =>
          have two : (cycleGraph m).degree i = 2 := by
            obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hm
            rw [Nat.add_comm] at hn
            subst m
            exact cycleGraph_degree_three_le
          obtain ⟨j, hj, k, hk, diff⟩ := Finset.one_lt_card.mp
            (show 1 < ((cycleGraph m).neighborFinset i).card by rw [card_neighborFinset_eq_degree, two]; decide)
          have hj' := c.toHom.map_rel' (((cycleGraph m).mem_neighborFinset _ _).mp hj)
          have hk' := c.toHom.map_rel' (((cycleGraph m).mem_neighborFinset _ _).mp hk)
          change (incidenceGraph (addLeaves b owner)).Adj (c i) (c j) at hj'
          change (incidenceGraph (addLeaves b owner)).Adj (c i) (c k) at hk'
          rw [h] at hj' hk'
          exact (diff (c.injective ((only d hj').trans (only d hk').symm))).elim
    choose f hf using inside
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro i j h
      have old := c.toHom.map_rel' h
      change (incidenceGraph (addLeaves b owner)).Adj (c i) (c j) at old
      rw [← hf i, ← hf j] at old
      cases hi : f i <;> cases hj : f j <;> rw [hi, hj] at old <;> exact old
    · intro i j h
      exact c.injective ((hf i).symm.trans ((congrArg inc h).trans (hf j)))

  have projection_lifts {L R A B : Type u} (a : L → R → Prop)
      (f : L → A) (g : L → B) (p : A → R) (q : B → R)
      (hp : Function.Injective p) (hq : Function.Injective q)
      (sep : ∀ x y, p x ≠ q y) (hf : ∀ l, a l (p (f l))) (hg : ∀ l, a l (q (g l))) :
      ∀ m, 3 ≤ m → cycleGraph m ⊑ incidenceGraph (fun x y => ∃ l, f l = x ∧ g l = y) →
        cycleGraph (2*m) ⊑ incidenceGraph a := by
    let label : A ⊕ B → R := Sum.elim p q
    have injective : Function.Injective label := by
      rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (hp h)
      · exact (sep _ _ h).elim
      · exact (sep _ _ h.symm).elim
      · exact congrArg Sum.inr (hq h)
    let hit (z : A ⊕ B) (l : L) : Prop := Sum.elim (fun x => f l = x) (fun y => g l = y) z
    apply lift_edge_witnesses (fun z => Sum.inr (label z)) Sum.inl
      (Sum.inr_injective.comp injective) Sum.inl_injective (fun _ _ h => by cases h) hit
    · rintro (x | x) (y | y) h
      · exact h.elim
      · exact h
      · exact h.imp (fun _ h' => h'.symm)
      · exact h.elim
    · rintro (x | x) (y | y) l e hx hy (z | z) hz
      · exact e.elim
      · exact e.elim
      · exact Or.inl (congrArg Sum.inl (hz.symm.trans hx))
      · exact Or.inr (congrArg Sum.inr (hz.symm.trans hy))
      · exact Or.inr (congrArg Sum.inl (hz.symm.trans hy))
      · exact Or.inl (congrArg Sum.inr (hz.symm.trans hx))
      · exact e.elim
      · exact e.elim
    · rintro (x | x) l h
      · exact (show f l = x from h) ▸ hf l
      · exact (show g l = x from h) ▸ hg l

  have projected_degree {L A B : Type u} [Fintype L] [Fintype A] [Fintype B]
      (f : L → A) (g : L → B) (pair : Function.Injective (fun l => (f l, g l))) (x : A) :
      (univ.filter (fun y => ∃ l, f l = x ∧ g l = y)).card =
        (univ.filter (fun l => f l = x)).card := by
    classical
    symm
    apply Finset.card_bij (fun l _ => g l)
    · intro l h
      exact mem_filter.mpr ⟨mem_univ _, l, (mem_filter.mp h).2, rfl⟩
    · intro l hl l' hl' e
      exact pair (Prod.ext ((mem_filter.mp hl).2.trans (mem_filter.mp hl').2.symm) e)
    · intro y hy
      obtain ⟨l, hl, e⟩ := (mem_filter.mp hy).2
      exact ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩, e⟩

  -- Fill the missing left incidences by attaching fresh degree-one right vertices.
  have pad_projection {A B : Type u} [Fintype A] [Fintype B]
      (b : A → B → Prop)
      (left : ∀ x, (univ.filter (b x)).card ≤ 3)
      (right : ∀ y, (univ.filter (fun x => b x y)).card ≤ 3) :
      ∃ (R' : Type u) (_ : Fintype R') (a' : A → R' → Prop) (_ : DecidableRel a'),
        (∀ x, (univ.filter (a' x)).card = 3) ∧
        (∀ y, (univ.filter (fun x => a' x y)).card ≤ 3) ∧
        Fintype.card R' + ∑ x, (univ.filter (b x)).card =
          Fintype.card B + 3 * Fintype.card A ∧
        (∀ m, 3 ≤ m → cycleGraph m ⊑ incidenceGraph a' → cycleGraph m ⊑ incidenceGraph b) := by
    classical
    let d (x : A) := (univ.filter (b x)).card
    let D := (x : A) × Fin (3 - d x)
    let own : D → A := Sigma.fst
    let a' := addLeaves b own
    refine ⟨B ⊕ D, inferInstance, a', fun _ _ => Classical.propDecidable _, ?_, ?_, ?_,
      fun _ hm hc => strip_leaves b own hm hc⟩
    · intro x
      have fiber : Fintype.card {l : D // x = own l} = 3 - d x := by
        let e : {l : D // x = own l} ≃ Fin (3 - d x) := {
          toFun := fun ⟨⟨_, t⟩, h⟩ => h.symm ▸ t
          invFun := fun t => ⟨⟨x, t⟩, rfl⟩
          left_inv := by rintro ⟨⟨y,t⟩, h⟩; change x = y at h; subst y; rfl
          right_inv := fun _ => rfl }
        exact (Fintype.card_congr e).trans (Fintype.card_fin _)
      have count := Fintype.card_congr (Equiv.subtypeSum (p := a' x))
      rw [Fintype.card_sum] at count
      have old : Fintype.card {y : B // a' x (.inl y)} = d x := by
        change Fintype.card {y : B // b x y} = _
        exact Fintype.card_subtype _
      rw [old, show Fintype.card {z : D // a' x (.inr z)} = _ from fiber,
        Fintype.card_subtype] at count
      exact count.trans (Nat.add_sub_of_le (left x))
    · rintro (y | l)
      · exact right y
      · change (univ.filter (fun x => x = own l)).card ≤ 3
        rw [show univ.filter (fun x : A => x = own l) = {own l} by ext; simp]
        simp
    · change Fintype.card (B ⊕ D) + ∑ x, d x = _
      rw [Fintype.card_sum]
      have total : Fintype.card D + ∑ x, d x = 3 * Fintype.card A := by
        change Fintype.card ((x : A) × Fin (3 - d x)) + ∑ x, d x = _
        simp only [Fintype.card_sigma, Fintype.card_fin, ← sum_add_distrib]
        calc
          _ = ∑ _x : A, 3 := sum_congr rfl (fun x _ => Nat.sub_add_cancel (left x))
          _ = _ := by simp [Nat.mul_comm]
      omega

  -- Project onto the smallest color class and one other. After completion by
  -- leaves, the new right part still has at most two excess vertices.
  have rainbow_step {L R : Type u} [Fintype L] [Fintype R] (a : L → R → Prop)
      [DecidableRel a] (right : ∀ r, (univ.filter (fun l => a l r)).card ≤ 3)
      (hsize : 2 ≤ Fintype.card L) (color : R → Fin 3)
      (total : Fintype.card R = Fintype.card L + 2)
      (rainbow : ∀ l i, ∃! r, a l r ∧ color r = i)
      (no4 : ¬cycleGraph 4 ⊑ incidenceGraph a) :
      ∃ (A B : Type u) (_ : Fintype A) (_ : Fintype B) (b : A → B → Prop) (_ : DecidableRel b),
        2 ≤ Fintype.card A ∧ Fintype.card A < Fintype.card L ∧
        Fintype.card B ≤ Fintype.card A + 2 ∧
        (∀ x, (univ.filter (b x)).card = 3) ∧
        (∀ y, (univ.filter (fun x => b x y)).card ≤ 3) ∧
        (∀ m, 3 ≤ m → cycleGraph m ⊑ incidenceGraph b → cycleGraph (2*m) ⊑ incidenceGraph a) := by
    classical
    let V (i : Fin 3) := {r : R // color r = i}
    let v (i : Fin 3) := Fintype.card (V i)
    let e (i : Fin 3) (l : L) : V i := ⟨(rainbow l i).choose, (rainbow l i).choose_spec.1.2⟩
    have adj (i : Fin 3) (l : L) : a l (e i l).val := (rainbow l i).choose_spec.1.1
    have sep {i j : Fin 3} (diff : i ≠ j) (x : V i) (y : V j) : x.val ≠ y.val := by
      intro h
      exact diff (x.prop.symm.trans ((congrArg color h).trans y.prop))
    have pair {i j : Fin 3} (diff : i ≠ j) : Function.Injective (fun l => (e i l, e j l)) := by
      intro l t same
      by_contra distinct
      have hi : (e i l).val = (e i t).val := congrArg Subtype.val (Prod.mk.inj same).1
      have hj : (e j l).val = (e j t).val := congrArg Subtype.val (Prod.mk.inj same).2
      exact no4 (Erdos64HighVertices.square_of_four (G := incidenceGraph a) (a := Sum.inl l) (b := Sum.inr (e i l).val)
        (c := Sum.inl t) (d := Sum.inr (e j l).val) (adj i l) (hi ▸ adj i t)
        (hj ▸ adj j t) (adj j l) (fun h => distinct (Sum.inl.inj h))
        (fun h => sep diff _ _ (Sum.inr.inj h)))
    have fiber (i : Fin 3) (x : V i) : (univ.filter (fun l => e i l = x)).card ≤ 3 := by
      apply le_trans _ (right x.val)
      apply card_le_card
      intro l hl
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2 ▸ adj i l⟩
    obtain ⟨i, _, least⟩ := univ.exists_min_image v univ_nonempty
    let j := i+1
    let k := i+2
    have ij : i ≠ j := by fin_cases i <;> decide
    have ik : i ≠ k := by fin_cases i <;> decide
    have totalV : v i + v j + v k = Fintype.card R := by
      have partition := Fintype.card_congr (Equiv.sigmaFiberEquiv color)
      rw [Fintype.card_sigma] at partition
      change ∑ t : Fin 3, v t = _ at partition
      simp only [Fin.sum_univ_three] at partition
      fin_cases i <;> dsimp [j, k] <;> omega
    have aMin := least j (mem_univ j)
    have aMin' := least k (mem_univ k)
    have smaller : v i < Fintype.card L := by omega
    have two : 2 ≤ v i := by
      by_contra! tiny
      let : Subsingleton (V i) := Fintype.card_le_one_iff_subsingleton.mp (show v i ≤ 1 by omega)
      have inj (t : Fin 3) (it : i ≠ t) : Function.Injective (e t) := by
        intro l l' h
        exact pair it (Prod.ext (Subsingleton.elim _ _) h)
      have mJ := Fintype.card_le_of_injective _ (inj j ij)
      have mK := Fintype.card_le_of_injective _ (inj k ik)
      have lne : Nonempty L := Fintype.card_pos_iff.mp (by omega)
      have pos : 0 < v i := Fintype.card_pos_iff.mpr ⟨e i lne.some⟩
      change Fintype.card L ≤ v j at mJ
      change Fintype.card L ≤ v k at mK
      omega
    let b (x : V i) (y : V j) : Prop := ∃ l, e i l = x ∧ e j l = y
    let : DecidableRel b := fun _ _ => Classical.propDecidable _
    have leftDegree (x : V i) : (univ.filter (b x)).card = (univ.filter (fun l => e i l = x)).card := by
      convert! projected_degree (e i) (e j) (pair ij) x using 2 <;> apply Finset.ext <;> intro z <;> simp only [mem_filter, mem_univ, true_and, b]
    have rightDegree (y : V j) : (univ.filter (fun x => b x y)).card ≤ 3 := by
      have sw : (univ.filter (fun x => b x y)) = univ.filter (fun x => ∃ l, e j l = y ∧ e i l = x) := by
        exact filter_congr (fun _ _ => exists_congr (fun _ => and_comm))
      rw [sw]
      apply le_trans _ (fiber j y)
      apply le_of_eq
      convert! projected_degree (e j) (e i) (pair ij.symm) y using 2 <;> apply Finset.ext <;> intro z <;> simp only [mem_filter, mem_univ, true_and]
    obtain ⟨B, fB, a', da', hl, hr, count, prune⟩ := pad_projection b
      (fun x => (leftDegree x).le.trans (fiber i x)) rightDegree
    have sum : ∑ x : V i, (univ.filter (b x)).card = Fintype.card L := by
      simp only [leftDegree]
      simpa using sum_card_fiberwise_eq_card_filter (univ : Finset L) (univ : Finset (V i)) (e i)
    rw [sum] at count
    change Fintype.card B + Fintype.card L = v j + 3 * v i at count
    refine ⟨V i, B, inferInstance, fB, a', da', two, smaller, (by change _ ≤ v i + 2; omega), hl, hr, ?_⟩
    intro m hm hc
    exact projection_lifts a (e i) (e j) Subtype.val Subtype.val Subtype.val_injective
      Subtype.val_injective (sep ij) (adj i) (adj j) m hm (prune _ hm hc)

  have descend (n : ℕ) : ∀ {L R : Type u} [Fintype L] [Fintype R]
      (a : L → R → Prop) [DecidableRel a],
      Fintype.card L = n → 2 ≤ n → Fintype.card R ≤ n + 2 →
      (∀ l, (univ.filter (a l)).card = 3) →
      (∀ r, (univ.filter (fun l => a l r)).card ≤ 3) →
      (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ incidenceGraph a) → CubicWitness (2*n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro L R fl fr a da hn hn2 hsize left right bad
      classical
      rcases small_syndrome_or_rainbow a left (by omega) (by omega) with
        ⟨S, ne, synd⟩ | ⟨color, size, rainbow⟩
      · have : Nonempty L := ⟨ne.choose⟩
        have atMost : (syndrome a S).card ≤ 1 := by
          rcases synd with h | ⟨r, h⟩ <;> simp [h]
        rw [← hn]
        exact cubic_of_small_syndrome a a (fun _ _ h => h)
          ⟨S, ne, atMost⟩ left right bad
      · obtain ⟨A, B, fa, fb, b, db, htwo, hlt, rows, ldeg, rdeg, lift⟩ :=
          rainbow_step a right (by omega) color size rainbow (bad 2 (by decide))
        have bad' (k : ℕ) (hk : 2 ≤ k) (hc : cycleGraph (2^k) ⊑ incidenceGraph b) : False := by
          apply bad (k+1) (by omega)
          rw [pow_succ, Nat.mul_comm]
          exact lift _ ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) hc
        obtain ⟨W, fw, Q, dq, ne, bound, reg, noCycles⟩ :=
          ih (Fintype.card A) (by omega) b rfl htwo rows ldeg rdeg bad'
        exact ⟨W, fw, Q, dq, ne, by omega, reg, noCycles⟩

  have cubic_of_two_surplus {L R : Type u} [Fintype L] [Fintype R] (a : L → R → Prop)
      [DecidableRel a] (two : 2 ≤ Fintype.card L) (rows : Fintype.card R ≤ Fintype.card L + 2)
      (left : ∀ l, (univ.filter (a l)).card = 3)
      (right : ∀ r, (univ.filter (fun l => a l r)).card ≤ 3)
      (bad : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ incidenceGraph a) :
      CubicWitness (2 * Fintype.card L) :=
    descend _ a rfl two rows left right bad

  by_contra! few
  let N := S.biUnion (fun v => G.neighborFinset v)
  have cross (s : S) (t : N) : s.val ≠ t.val := by
    intro eq
    obtain ⟨v,hv,ht⟩ := Finset.mem_biUnion.mp t.prop
    have adj := (G.mem_neighborFinset ..).mp ht
    have hts : t.val ∈ S := eq ▸ s.prop
    exact indep hv hts adj.ne adj
  let rel (s : S) (t : N) := G.Adj s.val t.val
  have left (s : S) : (univ.filter (rel s)).card = 3 := by
    rw [← cubic s.val, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun t _ => t.val) ?_ (fun _ _ _ _ eq => Subtype.ext eq) ?_
    · intro t ht
      exact (G.mem_neighborFinset ..).mpr (mem_filter.mp ht).2
    · intro v hv
      have hn : v ∈ N := mem_biUnion.mpr ⟨s.val,s.prop,hv⟩
      exact ⟨⟨v,hn⟩,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset ..).mp hv⟩,rfl⟩
  have right (t : N) : (univ.filter (fun s => rel s t)).card ≤ 3 := by
    rw [← cubic t.val, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_injOn (fun s : S => s.val)
    · intro s hs
      exact (G.mem_neighborFinset ..).mpr ((mem_filter.mp hs).2.symm)
    · exact fun _ _ _ _ eq => Subtype.ext eq
  let f : S ⊕ N → V := Sum.elim Subtype.val Subtype.val
  have inj : Function.Injective f := by
    rintro (s | t) (s' | t') eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (cross s t' eq).elim
    · exact (cross s' t eq.symm).elim
    · exact congrArg Sum.inr (Subtype.ext eq)
  let hom : incidenceGraph rel →g G := ⟨f,by
    rintro (s | t) (s' | t') edge
    · exact edge.elim
    · exact edge
    · exact (show G.Adj s'.val t.val from edge).symm
    · exact edge.elim⟩
  have sub : incidenceGraph rel ⊑ G := ⟨hom.toCopy inj⟩
  have rowBound : Fintype.card N ≤ Fintype.card S + 2 := by
    simp only [Fintype.card_coe]
    change N.card < S.card + 3 at few
    omega
  obtain ⟨W,finW,Q,decQ,inhabited,bound,degree,absent⟩ :=
    cubic_of_two_surplus rel (by simpa using two) rowBound left right
      (fun k hk copy => bad ⟨k,hk,copy.trans sub⟩)
  have less : Fintype.card W < Fintype.card V := bound.trans_lt (by simpa using half)
  obtain ⟨k,hk,copy⟩ := small W Q less inhabited degree
  exact absent k hk copy

theorem independent_expansion {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cubic : ∀ v, G.degree v = 3)
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q)
    (S : Finset V) (indep : G.IsIndepSet (S : Set V)) (two : 2 ≤ S.card)
    (half : 2 * S.card < Fintype.card V) : S.card + 3 ≤ (S.biUnion (fun v => G.neighborFinset v)).card :=
  independent_expansion_of_smaller_cubic G cubic bad (fun W _ Q _ less _ deg =>
    small W Q less (Q.le_minDegree_of_forall_le_degree 3 (fun w => (deg w).ge))) S indep two half

end Erdos64Expansion

-- Reduction Erdos64.erdos_64.R5 of Erdős Problem 64
-- Credit: @edjez
namespace Erdos64MixedMarks
open Finset SimpleGraph
open scoped Classical
universe u

/-- A supplier with two neighbors costs one binary variable; an ordinary supplier costs zero
from the full variable budget of twice the number of suppliers. -/
theorem select_weighted_pairs {L R : Type u} [Fintype L] [Fintype R]
    (N : R → Finset L) (D : Finset R) (a : L)
    (two : ∀ r, 2 ≤ (N r).card) (ordinary : ∀ r ∉ D, 3 ≤ (N r).card)
    (budget : 2 * Fintype.card L + D.card < 2 * Fintype.card R + 2) :
    ∃ pairs : R → Finset L, (∃ r, (pairs r).Nonempty) ∧
      (∀ r, pairs r ⊆ N r) ∧ (∀ r, (pairs r).Nonempty → (pairs r).card = 2) ∧
      ∀ l ≠ a, let d := (univ.filter (fun r => l ∈ pairs r)).card; d = 0 ∨ 3 ≤ d := by
  classical
  let A := (Bool × L) ⊕ ↥D
  let : DecidableEq A := Classical.decEq _
  let tag (b : Bool) : L ↪ A := ⟨fun l => Sum.inl (b,l), fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2⟩
  let pad (q : Bool × R) : Finset A := if h : q.2 ∈ D then insert (Sum.inr ⟨q.2,h⟩) ((N q.2).map (tag q.1))
    else (N q.2).map (tag q.1)
  have disjoint (d : D) (q : Bool × R) : Sum.inr d ∉ (N q.2).map (tag q.1) := by simp [tag]
  have cap (q : Bool × R) : 3 ≤ (pad q).card := by
    by_cases h : q.2 ∈ D
    · simp only [pad, dif_pos h, card_insert_of_notMem (disjoint _ _), card_map]
      exact Nat.succ_le_succ (two _)
    · simpa [pad,h] using ordinary _ h
  have choices (q : Bool × R) : ∃ e : Fin 3 ↪ A, ∀ i, e i ∈ pad q := by
    obtain ⟨U, inU, size⟩ := exists_subset_card_eq (cap q)
    let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe U).trans size)).symm
    exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i => inU (e i).prop⟩
  choose triple allowed using choices
  let T := ((univ : Finset A).erase (tag false a)).erase (tag true a)
  have diff : tag true a ≠ tag false a := fun h => Bool.noConfusion (Prod.mk.inj (Sum.inl.inj h)).1
  have enough : T.card < Fintype.card (Bool × R) := by
    have h := Fintype.card_pos_iff.mpr (show Nonempty L from ⟨a⟩)
    change (((univ : Finset A).erase (tag false a)).erase (tag true a)).card < _
    rw [card_erase_of_mem (mem_erase.mpr ⟨diff,mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ]
    change Fintype.card ((Bool × L) ⊕ ↥D) - 1 - 1 < _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    omega
  obtain ⟨P, used, sub, shape, degrees⟩ := Erdos64Polynomial.exists_even_pairs_on triple T enough
  have inside {q : Bool × R} {y : A} (h : y ∈ P q) : y ∈ pad q := by
    obtain ⟨i, _, e⟩ := mem_image.mp (sub q h)
    exact e ▸ allowed q i
  have only {q : Bool × R} (d : D) (h : Sum.inr d ∈ P q) : q.2 = d.val := by
    have hx := inside h
    by_cases hd : q.2 ∈ D
    · rw [show pad q = insert (Sum.inr ⟨q.2,hd⟩) ((N _).map (tag _)) from dif_pos hd] at hx
      exact (congrArg Subtype.val (Sum.inr.inj ((mem_insert.mp hx).resolve_right (disjoint _ _)))).symm
    · rw [show pad q = (N _).map (tag _) from dif_neg hd] at hx
      exact (disjoint _ _ hx).elim
  have noDummy (q : Bool × R) (d : D) : Sum.inr d ∉ P q := by
    intro h
    have hz : Sum.inr d ∈ T := by simp [T,tag]
    have flag := degrees (Sum.inr d) hz
    dsimp only at flag
    have upper : (univ.filter (fun q => Sum.inr d ∈ P q)).card ≤ (univ : Finset Bool).card := by
      apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
      intro p hp q hq eq
      exact Prod.ext eq ((only _ (mem_filter.mp hp).2).trans (only _ (mem_filter.mp hq).2).symm)
    have positive := card_pos.mpr (show (univ.filter (fun q => Sum.inr d ∈ P q)).Nonempty from
      ⟨q, mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    simp only [card_univ, Fintype.card_bool] at upper
    omega
  have real {q : Bool × R} {y : A} (h : y ∈ P q) : y ∈ (N q.2).map (tag q.1) := by
    have hx := inside h
    by_cases hd : q.2 ∈ D
    · rw [show pad q = insert (Sum.inr ⟨q.2,hd⟩) ((N _).map (tag _)) from dif_pos hd] at hx
      exact (mem_insert.mp hx).resolve_left (fun e => noDummy q _ (e ▸ h))
    · simpa [pad,hd] using hx
  obtain ⟨⟨b, r₀⟩, used₀⟩ := used
  let pairs (r : R) := (N r).filter (fun l => tag b l ∈ P (b,r))
  have sz (r : R) : (pairs r).card = (P (b,r)).card := by
    apply Finset.card_bij (fun l _ => tag b l)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ e => (tag b).injective e
    · intro y hy
      obtain ⟨l, hl, e⟩ := mem_map.mp (real hy)
      exact ⟨l, mem_filter.mpr ⟨hl,e ▸ hy⟩,e⟩
  refine ⟨pairs, ⟨r₀,card_pos.mp ((sz r₀).symm ▸ card_pos.mpr used₀)⟩,
    (fun r => filter_subset _ _), ?_, ?_⟩
  · intro r hr
    rw [sz]
    exact shape _ (card_pos.mp (sz r ▸ card_pos.mpr hr))
  · intro l ne
    have keep : tag b l ∈ T := mem_erase.mpr
      ⟨fun h => ne (Prod.mk.inj (Sum.inl.inj h)).2,
       mem_erase.mpr ⟨fun h => ne (Prod.mk.inj (Sum.inl.inj h)).2, mem_univ _⟩⟩
    have count : (univ.filter (fun r => l ∈ pairs r)).card = (univ.filter (fun q => tag b l ∈ P q)).card := by
      refine Finset.card_bij (fun r _ => (b,r)) ?_ (fun _ _ _ _ e => (Prod.mk.inj e).2) ?_
      · exact fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hr).2).2⟩
      · rintro ⟨b',r⟩ h
        have hp := (mem_filter.mp h).2
        obtain ⟨l',hl',eq⟩ := mem_map.mp (real hp)
        have e' : (b',l') = (b,l) := Sum.inl.inj eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e'
        exact ⟨r,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hl',hp⟩⟩,rfl⟩
    rw [count]
    exact degrees _ keep


end Erdos64MixedMarks

namespace Erdos64WeightedCut
open Finset SimpleGraph
open scoped Classical
universe u

/-- Each ordinary supplier carries weight two and each marked supplier carries
weight one. A total weight of at least twice the receiver count minus one
suffices, regardless of the number of suppliers. -/
theorem weighted_of_smaller {V L R : Type u} [Fintype V] [Fintype L] [Fintype R]
    (G : SimpleGraph V) (front : L ↪ V) (back : R ↪ V)
    (apart : ∀ l r, front l ≠ back r) (N : R → Finset L) (D : Finset R) (a : L)
    (two : ∀ r, 2 ≤ (N r).card) (ordinary : ∀ r ∉ D, 3 ≤ (N r).card)
    (edges : ∀ r l, l ∈ N r → G.Adj (front l) (back r))
    (budget : 2 * Fintype.card L + D.card < 2 * Fintype.card R + 2)
    (small : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  by_cases square : cycleGraph 4 ⊑ G
  · exact ⟨2, le_rfl, square⟩
  have balance : Fintype.card L ≤ Fintype.card R := by omega
  have three : 3 ≤ Fintype.card L := by
    by_contra! few
    have leftPos := Fintype.card_pos_iff.mpr (show Nonempty L from ⟨a⟩)
    obtain ⟨r₀⟩ : Nonempty R := Fintype.card_pos_iff.mp (by omega)
    have leftTwo := (two r₀).trans (N r₀).card_le_univ
    obtain ⟨x,y,xy⟩ := Fintype.exists_pair_of_one_lt_card (α := L) (by omega)
    obtain ⟨p,q,pq⟩ := Fintype.exists_pair_of_one_lt_card (α := R) (by omega)
    have allEdges (r : R) (l : L) : G.Adj (front l) (back r) := by
      apply edges
      have eq := (N r).eq_univ_of_card (by have := two r; have := (N r).card_le_univ; omega)
      simp [eq]
    exact square (Erdos64HighVertices.square_of_four (allEdges p x) (allEdges p y).symm
      (allEdges q y) (allEdges q x).symm (front.injective.ne xy) (back.injective.ne pq))
  obtain ⟨pairs, used, within, shape, degrees⟩ :=
    Erdos64MixedMarks.select_weighted_pairs N D a two ordinary budget
  obtain ⟨W, fw, H, _, minimum, less, lift⟩ := Erdos64BipartiteProjection.project_pairs
    G front back apart balance three a pairs used (fun r l h => edges r l (within r h))
    shape degrees square
  obtain ⟨k,hk,cycle⟩ := small W H less (H.le_minDegree_of_forall_le_degree 3 minimum)
  refine ⟨k+1, by omega, ?_⟩
  rw [pow_succ, Nat.mul_comm]
  exact lift (2^k) ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)) cycle

end Erdos64WeightedCut

namespace Erdos64WeightedNeighbors
open Finset SimpleGraph
open scoped Classical
universe u

/-- Each outside vertex with two neighbors in S counts once and each with
three or more counts twice. A minimum-order counterexample has total at most
twice the size of S minus two. -/
theorem cut {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (bad : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)
    (small : ∀ (W : Type u) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ Q.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ Q) (S : Finset V) (nonempty : S.Nonempty) :
    2 * (univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)).card +
      (univ.filter (fun v => v ∉ S ∧ (G.neighborFinset v ∩ S).card = 2)).card + 2 ≤
      2 * S.card := by
  classical
  let A := univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)
  let D := univ.filter (fun v => v ∉ S ∧ (G.neighborFinset v ∩ S).card = 2)
  let T := A ∪ D
  let N (r : T) : Finset S := univ.filter (fun l => G.Adj r.val l.val)
  let weak : Finset T := univ.filter (fun r => r.val ∈ D)
  have high {v} (h : v ∈ A) : v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card :=
    (mem_filter.mp h).2
  have low {v} (h : v ∈ D) : v ∉ S ∧ (G.neighborFinset v ∩ S).card = 2 :=
    (mem_filter.mp h).2
  have sep : Disjoint A D := Finset.disjoint_left.mpr (fun v ha hd => by
    have := (high ha).2
    have := (low hd).2
    omega)
  have sizeT : Fintype.card T = A.card + D.card :=
    (Fintype.card_coe T).trans (card_union_of_disjoint sep)
  have sizeW : weak.card = D.card := by
    apply card_bij (fun r _ => r.val)
    · exact fun _ hr => (mem_filter.mp hr).2
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro v hv
      exact ⟨⟨v,mem_union_right _ hv⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  have count (r : T) : (N r).card = (G.neighborFinset r.val ∩ S).card := by
    apply card_bij (fun l _ => l.val)
    · exact fun l hl => mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((mem_filter.mp hl).2),l.prop⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro v hv
      obtain ⟨adj,inside⟩ := mem_inter.mp hv
      exact ⟨⟨v,inside⟩,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset ..).mp adj⟩,rfl⟩
  have disjoint (l : S) (r : T) : l.val ≠ r.val := by
    intro eq
    have outside : r.val ∉ S :=
      (mem_union.mp r.prop).elim (fun h => (high h).1) (fun h => (low h).1)
    exact outside (eq ▸ l.prop)
  have two (r : T) : 2 ≤ (N r).card := by
    rw [count]
    exact (mem_union.mp r.prop).elim (fun h => (by decide : 2 ≤ 3).trans (high h).2)
      (fun h => (low h).2.ge)
  have ordinary (r : T) (outside : r ∉ weak) : 3 ≤ (N r).card := by
    rw [count]
    exact (high ((mem_union.mp r.prop).resolve_right (fun h => outside (mem_filter.mpr ⟨mem_univ _,h⟩)))).2
  change 2*A.card+D.card+2 ≤ 2*S.card
  by_contra! enough
  obtain ⟨a,ha⟩ := nonempty
  apply bad
  exact Erdos64WeightedCut.weighted_of_smaller G (Function.Embedding.subtype _)
    (Function.Embedding.subtype _) disjoint N weak ⟨a,ha⟩ two ordinary
    (fun _ _ h => ((mem_filter.mp h).2).symm)
    (by rw [Fintype.card_coe,sizeT,sizeW]; omega) small

end Erdos64WeightedNeighbors


namespace OMA.R_Erdos64_erdos_64_R5

open SimpleGraph Finset
open scoped Classical

/-- In the nonbipartite cubic case each independent set of size at least two
and less than half the order has at least three excess neighbors. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ v, G.degree v = 3) → ¬ G.IsBipartite →
    (∀ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) → 2 ≤ S.card → 2*S.card < n →
      S.card + 3 ≤ (S.biUnion (fun v => G.neighborFinset v)).card) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- In the mixed-degree case every proper nonempty induced subgraph has a
vertex of degree below three. The cubic vertices cover every edge, give every
vertex a cubic neighbor, and satisfy the Ducoffe–Dumitru lower bound. For each
nonempty set S, counting an outside vertex once for two neighbors in S
and twice for three or more gives at most 2|S| minus two. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ G.minDegree → (∃ v, 3 < G.degree v) →
    (∀ S : Set (Fin n), S.Nonempty → S ≠ Set.univ → (G.induce S).minDegree < 3) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    2 * n + 3 ≤ 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ S : Finset (Fin n), S.Nonempty →
      2 * (univ.filter (fun v => v ∉ S ∧ 3 ≤ (G.neighborFinset v ∩ S).card)).card +
        (univ.filter (fun v => v ∉ S ∧ (G.neighborFinset v ∩ S).card = 2)).card + 2 ≤
        2 * S.card) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → type_of% @Erdos64.erdos_64 := by
  intro nonbipartite mixed V G finite dec minimum
  classical
  by_contra bad
  obtain ⟨n, _, H, hmin, absent, induced, edge, neighbor, smaller, count⟩ :=
    Erdos64HighVertices.exists_small_counterexample_with_cubic_bound G minimum bad
  have noCopy : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H := by
    rintro ⟨k,hk,copy⟩
    have length : 3 ≤ 2^k :=
      (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨w,c,cycle,size⟩ := (cycleGraph_isContained_iff length).mp copy
    exact absent ⟨k,w,c,hk,cycle,size⟩
  have found : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H := by
    by_cases regular : ∀ v, H.degree v = 3
    · by_cases bip : H.IsBipartite
      · cases isEmpty_or_nonempty (Fin n) with
        | inl empty => simp at hmin
        | inr inhabited =>
          apply Erdos64Descent.bipartite_of_smaller H regular bip
          intro W finiteW Q decQ size inhabitedW cubic
          exact smaller W Q (by simpa using size)
            (Q.le_minDegree_of_forall_le_degree 3 (fun v => (cubic v).ge))
      · apply nonbipartite n H regular bip
        intro S indep two less
        apply Erdos64Expansion.independent_expansion H regular noCopy _ S indep two
          (by simpa using less)
        intro W _ K _ size
        exact smaller W K (by simpa using size)
    · obtain ⟨v,hv⟩ := Classical.not_forall.mp regular
      have low := hmin.trans (H.minDegree_le_degree v)
      apply mixed n H hmin ⟨v,by omega⟩ induced edge neighbor count
      apply Erdos64WeightedNeighbors.cut H noCopy
      intro W _ K _ size
      exact smaller W K (by simpa using size)
  exact noCopy found

end OMA.R_Erdos64_erdos_64_R5
