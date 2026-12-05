import OMAStatements.S_arxiv_2610_21210

/-!
# Reduction of arxiv-2610.21210 (the smallest planar hypohamiltonian graph has order 34)

`IsLeast S 34` splits into an upper bound and a lower bound.

* `H1`: a planar hypohamiltonian graph of order 34 exists (Tsai, arXiv:2403.18384).
* `H2`: no planar hypohamiltonian graph of order below 34 exists. The hypothesis only
  has to exclude graphs that satisfy two extra conditions, both proved here for every
  hypohamiltonian graph: every vertex has at least three neighbours
  (`three_le_ncard_neighborSet`), and deleting any two vertices leaves a connected
  graph (`connected_delete_two`), so the graph is 3-connected.

The best lower bound in the literature is 23 (Goedgebeur and Zamfirescu, 2017).
-/

namespace OMA.R_arxiv_2610_21210_R1

open OMA.S_arxiv_2610_21210
open SimpleGraph

/-- Upper bound: there is a planar hypohamiltonian graph on 34 vertices. -/
def H1 : Prop :=
  ∃ G : SimpleGraph (Fin 34), IsPlanar G ∧ IsHypohamiltonian G

/-- Lower bound: no planar hypohamiltonian graph on fewer than 34 vertices has minimum
degree at least 3 and stays connected after the deletion of any two vertices. -/
def H2 : Prop :=
  ∀ n : ℕ, n < 34 → ¬ ∃ G : SimpleGraph (Fin n), IsPlanar G ∧ IsHypohamiltonian G ∧
    (∀ v : Fin n, 3 ≤ (G.neighborSet v).ncard) ∧
    (∀ u w : Fin n, (G.induce {x | x ≠ u ∧ x ≠ w}).Connected)

/-- With at least four vertices, some vertex differs from two given ones. -/
lemma exists_ne_ne {n : ℕ} (h4 : 4 ≤ n) (v w : Fin n) : ∃ x : Fin n, x ≠ v ∧ x ≠ w := by
  by_contra hcon
  have key : ∀ x : Fin n, x = v ∨ x = w := fun x => by
    by_contra hx
    exact hcon ⟨x, fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
  have h0 := key ⟨0, by omega⟩
  have h1 := key ⟨1, by omega⟩
  have h2 := key ⟨2, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2
  omega

/-- In a hypohamiltonian graph, a vertex `v` has two different neighbours other than any
given vertex `w ≠ v`: the two neighbours of `v` on a Hamiltonian cycle of `G - w`. -/
lemma two_neighbours {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsHypohamiltonian G)
    (v w : Fin n) (hvw : v ≠ w) :
    ∃ a b : Fin n, a ≠ b ∧ a ≠ w ∧ b ≠ w ∧ G.Adj v a ∧ G.Adj v b := by
  obtain ⟨h4, -, hdel⟩ := h
  obtain ⟨x, hxv, hxw⟩ := exists_ne_ne h4 v w
  have : Nontrivial ↥{y : Fin n | y ≠ w} :=
    ⟨⟨⟨v, hvw⟩, ⟨x, hxw⟩, fun h => hxv (congrArg Subtype.val h).symm⟩⟩
  obtain ⟨c, hc⟩ := (hdel w).exists_isHamiltonianCycle (⟨v, hvw⟩ : ↥{y : Fin n | y ≠ w})
  have hnil := hc.isCycle.not_nil
  refine ⟨c.snd.1, c.penultimate.1,
    fun h => hc.isCycle.snd_ne_penultimate (Subtype.ext h), c.snd.2, c.penultimate.2, ?_, ?_⟩
  · exact induce_adj.1 (c.adj_snd hnil)
  · exact (induce_adj.1 (c.adj_penultimate hnil)).symm

/-- Every vertex of a hypohamiltonian graph has at least three neighbours. -/
lemma three_le_ncard_neighborSet {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : IsHypohamiltonian G) (v : Fin n) : 3 ≤ (G.neighborSet v).ncard := by
  obtain ⟨x, hxv, -⟩ := exists_ne_ne h.1 v v
  obtain ⟨a, -, -, -, -, hva, -⟩ := two_neighbours h v x (Ne.symm hxv)
  obtain ⟨b, c, hbc, hba, hca, hvb, hvc⟩ := two_neighbours h v a (G.ne_of_adj hva)
  have hsub : ({a, b, c} : Set (Fin n)) ⊆ G.neighborSet v := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rw [SimpleGraph.mem_neighborSet]
    rcases hy with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Set (Fin n)).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨a, b, c, Ne.symm hba, Ne.symm hca, hbc, rfl⟩
  calc 3 = ({a, b, c} : Set (Fin n)).ncard := hcard.symm
    _ ≤ (G.neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- A hypohamiltonian graph stays connected when any two vertices are deleted: remove
`u` from a Hamiltonian cycle of `G - w`, and a spanning path of `G - u - w` is left. -/
lemma connected_delete_two {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsHypohamiltonian G)
    (u w : Fin n) : (G.induce {x | x ≠ u ∧ x ≠ w}).Connected := by
  obtain ⟨h4, -, hdel⟩ := h
  by_cases huw : u = w
  · subst huw
    have hset : {x : Fin n | x ≠ u ∧ x ≠ u} = {x | x ≠ u} := by
      ext x
      exact and_self_iff
    rw [hset]
    exact (hdel u).connected
  · obtain ⟨x, hxu, hxw⟩ := exists_ne_ne h4 u w
    have : Nontrivial ↥{y : Fin n | y ≠ w} :=
      ⟨⟨⟨u, huw⟩, ⟨x, hxw⟩, fun h => hxu (congrArg Subtype.val h).symm⟩⟩
    obtain ⟨c, hc⟩ := (hdel w).exists_isHamiltonianCycle (⟨u, huw⟩ : ↥{y : Fin n | y ≠ w})
    have h3 := hc.isCycle.three_le_length
    have hinj := hc.isCycle.getVert_injOn'
    -- the inner vertices of the cycle are different from `u`
    have hint : ∀ i, 1 ≤ i → i ≤ c.length - 1 → (c.getVert i).1 ≠ u := by
      intro i hi1 hi2 hiu
      have h0 : c.getVert i = c.getVert 0 := by
        rw [Walk.getVert_zero]
        exact Subtype.ext hiu
      have := hinj (show i ≤ c.length - 1 from hi2)
        (show 0 ≤ c.length - 1 from Nat.zero_le _) h0
      omega
    have hS1 : (c.getVert 1).1 ≠ u ∧ (c.getVert 1).1 ≠ w :=
      ⟨hint 1 le_rfl (by omega), (c.getVert 1).2⟩
    -- every inner vertex is reachable from the first one
    have hreach : ∀ i, 1 ≤ i → i ≤ c.length - 1 →
        ∀ hS : (c.getVert i).1 ≠ u ∧ (c.getVert i).1 ≠ w,
          (G.induce {x | x ≠ u ∧ x ≠ w}).Reachable
            ⟨(c.getVert 1).1, hS1⟩ ⟨(c.getVert i).1, hS⟩ := by
      intro i hi1
      induction i, hi1 using Nat.le_induction with
      | base =>
        intro _ _
        exact Reachable.refl _
      | succ i hi1 ih =>
        intro hi2 hS
        have hSi : (c.getVert i).1 ≠ u ∧ (c.getVert i).1 ≠ w :=
          ⟨hint i hi1 (by omega), (c.getVert i).2⟩
        have hadj : G.Adj (c.getVert i).1 (c.getVert (i + 1)).1 :=
          induce_adj.1 (c.adj_getVert_succ (by omega))
        have hadj' : (G.induce {x | x ≠ u ∧ x ≠ w}).Adj
            ⟨(c.getVert i).1, hSi⟩ ⟨(c.getVert (i + 1)).1, hS⟩ := induce_adj.2 hadj
        exact (ih (by omega) hSi).trans hadj'.reachable
    -- every vertex other than `u` and `w` is an inner vertex
    have hall : ∀ y : ↥{x : Fin n | x ≠ u ∧ x ≠ w},
        (G.induce {x | x ≠ u ∧ x ≠ w}).Reachable ⟨(c.getVert 1).1, hS1⟩ y := by
      intro y
      obtain ⟨m, hm, hmle⟩ := Walk.mem_support_iff_exists_getVert.mp
        (hc.mem_support (⟨y.1, y.2.2⟩ : ↥{z : Fin n | z ≠ w}))
      have hval : (c.getVert m).1 = y.1 := congrArg Subtype.val hm
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [Walk.getVert_zero] at hval
        exact y.2.1 hval.symm
      have hmL : m ≠ c.length := by
        rintro rfl
        rw [Walk.getVert_length] at hval
        exact y.2.1 hval.symm
      have hS : (c.getVert m).1 ≠ u ∧ (c.getVert m).1 ≠ w := by
        rw [hval]
        exact y.2
      have hr := hreach m (by omega) (by omega) hS
      have hy : (⟨(c.getVert m).1, hS⟩ : ↥{x : Fin n | x ≠ u ∧ x ≠ w}) = y := Subtype.ext hval
      rw [hy] at hr
      exact hr
    have : Nonempty ↥{x : Fin n | x ≠ u ∧ x ≠ w} := ⟨⟨(c.getVert 1).1, hS1⟩⟩
    exact ⟨fun y1 y2 => (hall y1).symm.trans (hall y2)⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_21210.main := by
  intro h1 h2
  refine ⟨h1, ?_⟩
  intro n hn
  obtain ⟨G, hpl, hhyp⟩ := hn
  by_contra hlt
  exact h2 n (by omega) ⟨G, hpl, hhyp, three_le_ncard_neighborSet hhyp,
    connected_delete_two hhyp⟩

end OMA.R_arxiv_2610_21210_R1
