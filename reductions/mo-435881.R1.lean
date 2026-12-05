import OMAStatements.S_mo_435881

/-!
# Unimodality of triangle-free graph counts by edge number

For n labelled vertices, let f(n,e) count triangle-free simple graphs with e edges.
This file proves that f(n,e) is nondecreasing while e+2 ≤ n and nonincreasing
once n² ≤ 6e+2. The remaining question is whether a strict fall can precede a
strict rise in the intervening range. The two residuals separate even and odd
numbers of vertices. Together they are equivalent to the original conjecture.

For the sparse range, a graph with e ≤ n−2 is disconnected. The edges across
any cut separating components give at least n−1 distinct triangle-free
extensions. Every graph in the next layer has exactly e+1 parents.

For the dense range, let A be the graph of admissible new edges. For any
neighbor u of v, the old neighbors of u, old neighbors of v, and admissible
new neighbors of v are pairwise disjoint. Average their total size over u.
The sum of the average neighbor degrees is at least the degree sum, by
pairing d(u)/d(v) with d(v)/d(u) on each edge. The degree-sum formula gives
4e + 2|E(A)| ≤ n². Counting the single-edge extensions between consecutive
layers in both directions proves the stated dense-tail inequality.

Source: https://mathoverflow.net/questions/435881 . The catalog statement is
by Sudharsan Rajendiran. The desk reports direct enumeration through n=15.
-/

namespace MO435881
open Finset SimpleGraph

/-- Summing any function over oriented edges is invariant under reversal. -/
theorem reverse_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → Fin n → ℚ) :
    ∑ v, ∑ u ∈ G.neighborFinset v, w v u = ∑ v, ∑ u ∈ G.neighborFinset v, w u v := by
  classical
  simp only [neighborFinset_eq_filter, sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · simp [h, show ¬ G.Adj v u from fun hv => h hv.symm]

/-- The sum of the average neighbor degrees is at least the degree sum. -/
theorem neighbor_average {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v, (G.degree v : ℚ)) ≤ ∑ v, ∑ u ∈ G.neighborFinset v, (G.degree u : ℚ) / G.degree v := by
  classical
  have edgeAM {v u : Fin n} (h : G.Adj v u) :
      (2 : ℚ) ≤ (G.degree u : ℚ) / G.degree v + (G.degree v : ℚ) / G.degree u := by
    have hu : (0 : ℚ) < G.degree u := by exact_mod_cast h.degree_pos_right
    have hv : (0 : ℚ) < G.degree v := by exact_mod_cast h.degree_pos_left
    field_simp
    nlinarith [sq_nonneg ((G.degree u : ℚ) - G.degree v)]
  have hsum : (∑ v, ∑ _u ∈ G.neighborFinset v, (2 : ℚ)) ≤
      ∑ v, ∑ u ∈ G.neighborFinset v,
        ((G.degree u : ℚ) / G.degree v + (G.degree v : ℚ) / G.degree u) := by
    exact sum_le_sum fun v _ => sum_le_sum fun u hu => edgeAM ((G.mem_neighborFinset _ _).1 hu)
  have hre := reverse_sum G (fun v u => (G.degree u : ℚ) / G.degree v)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
    ← sum_mul] at hsum
  rw [← hre] at hsum
  linarith

/-- If A records edges which can be added, the three neighborhoods of a
vertex, a neighbor, and its prospective new neighbors are mutually disjoint. -/
theorem neighborhood_budget {n : ℕ} {G A : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel A.Adj]
    (ht : G.CliqueFree 3) (hdis : ∀ {v w}, A.Adj v w → ¬ G.Adj v w)
    (hfree : ∀ {v w z}, A.Adj v w → G.Adj v z → ¬ G.Adj w z)
    {v u : Fin n} (h : G.Adj v u) : G.degree u + G.degree v + A.degree v ≤ n := by
  classical
  have hd : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    apply Finset.disjoint_left.2
    intro w huw hvw
    have hcl := G.isIndepSet_neighborSet_of_triangleFree ht v
    exact hcl h ((G.mem_neighborFinset _ _).1 hvw) ((G.mem_neighborFinset _ _).1 huw).ne ((G.mem_neighborFinset _ _).1 huw)
  have had : Disjoint (G.neighborFinset u ∪ G.neighborFinset v) (A.neighborFinset v) := by
    apply Finset.disjoint_left.2
    intro w hw haw
    have hA := (A.mem_neighborFinset _ _).1 haw
    rcases mem_union.1 hw with huw | hvw
    · exact hfree hA h ((G.mem_neighborFinset _ _).1 huw).symm
    · exact hdis hA ((G.mem_neighborFinset _ _).1 hvw)
  have cap := card_le_univ (G.neighborFinset u ∪ G.neighborFinset v ∪ A.neighborFinset v)
  simpa only [card_union_of_disjoint had, card_union_of_disjoint hd, card_neighborFinset_eq_degree,
    Fintype.card_fin] using cap

/-- The number of admissible new edges is at most n²/2 minus twice the
number of existing edges. A may be any graph of admissible new edges. -/
theorem edge_budget {n : ℕ} (G A : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel A.Adj]
    (ht : G.CliqueFree 3) (hdis : ∀ {v w}, A.Adj v w → ¬ G.Adj v w)
    (hfree : ∀ {v w z}, A.Adj v w → G.Adj v z → ¬ G.Adj w z) :
    4 * G.edgeFinset.card + 2 * A.edgeFinset.card ≤ n ^ 2 := by
  classical
  have row (v : Fin n) :
      (∑ u ∈ G.neighborFinset v, (G.degree u : ℚ) / G.degree v) + G.degree v + A.degree v ≤ n := by
    by_cases hzero : G.degree v = 0
    · have hem : G.neighborFinset v = ∅ := card_eq_zero.1 (by simpa using hzero)
      have cap := card_le_univ (A.neighborFinset v)
      simpa [hem, hzero] using (show (A.degree v : ℚ) ≤ n by exact_mod_cast (by simpa using cap : A.degree v ≤ n))
    have hpos : (0 : ℚ) < G.degree v := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hm : (∑ u ∈ G.neighborFinset v, (G.degree u : ℚ) / G.degree v) ≤
        ∑ _u ∈ G.neighborFinset v, ((n : ℚ) - G.degree v - A.degree v) / G.degree v := by
      apply sum_le_sum
      intro u hu
      apply div_le_div_of_nonneg_right _ hpos.le
      have hi := neighborhood_budget ht hdis hfree ((G.mem_neighborFinset _ _).1 hu)
      have hreal : (G.degree u : ℚ) + G.degree v + A.degree v ≤ n := by exact_mod_cast hi
      linarith
    simp only [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul] at hm
    have he : (G.degree v : ℚ) * (((n : ℚ) - G.degree v - A.degree v) / G.degree v) =
        (n : ℚ) - G.degree v - A.degree v := by field_simp
    rw [he] at hm
    linarith
  have hs := sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => row v)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have ha := neighbor_average G
  have hg' : (∑ v, (G.degree v : ℚ)) = 2 * G.edgeFinset.card := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have ha' : (∑ v, (A.degree v : ℚ)) = 2 * A.edgeFinset.card := by exact_mod_cast A.sum_degrees_eq_twice_card_edges
  have hfinal : (4 : ℚ) * G.edgeFinset.card + 2 * A.edgeFinset.card ≤ (n : ℚ) ^ 2 := by linarith
  exact_mod_cast hfinal

end MO435881

namespace MO435881
open Finset SimpleGraph Classical
open OMA.S_mo_435881

/-- Every edge deletion gives a distinct neighbor in the preceding layer. -/
theorem deletion_count {n e : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (ht : H.CliqueFree 3) (he : H.edgeFinset.card = e + 1) :
    e + 1 ≤ (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
      G.CliqueFree 3 ∧ G.edgeFinset.card = e ∧ G ≤ H)).card := by
  classical
  rw [← he]
  apply card_le_card_of_injOn (fun z : Sym2 (Fin n) => H.deleteEdges (↑({z} : Finset _) : Set _))
  · intro z hz
    refine mem_filter.2 ⟨mem_univ _, CliqueFree.anti (H.deleteEdges_le _) ht, ?_, H.deleteEdges_le _⟩
    simp only [edgeFinset_deleteEdges, sdiff_singleton_eq_erase, card_erase_of_mem hz, he,
      Nat.add_sub_cancel]
  · intro z hz w hw h
    have eq := congrArg (fun G : SimpleGraph (Fin n) => G.edgeFinset) h
    simp only [edgeFinset_deleteEdges, sdiff_singleton_eq_erase] at eq
    exact (erase_inj _ hz).1 eq

/-- Possible one-edge extensions inject into the graph A of admissible pairs. -/
theorem addition_count {n e : ℕ} (G A : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel A.Adj] (he : G.edgeFinset.card = e)
    (hA : ∀ H : SimpleGraph (Fin n), H.CliqueFree 3 → H.edgeFinset.card = e + 1 → G ≤ H →
      ∀ z ∈ H.edgeFinset, z ∉ G.edgeFinset → z ∈ A.edgeFinset) :
    (Finset.univ.filter (fun H : SimpleGraph (Fin n) =>
      H.CliqueFree 3 ∧ H.edgeFinset.card = e + 1 ∧ G ≤ H)).card ≤ A.edgeFinset.card := by
  classical
  let choices := A.edgeFinset.image fun z => insert z G.edgeFinset
  calc
    _ ≤ choices.card := by
      apply card_le_card_of_injOn (fun H : SimpleGraph (Fin n) => H.edgeFinset) _
        (fun _ _ _ _ heq => edgeFinset_inj.1 heq)
      intro H hH
      obtain ⟨_, ht, hc, hle⟩ := mem_filter.1 hH
      have hsub := edgeFinset_mono hle
      have hcard : (H.edgeFinset \ G.edgeFinset).card = 1 := by
        rw [card_sdiff_of_subset hsub, hc, he]; omega
      obtain ⟨z, hz⟩ := card_eq_one.1 hcard
      have hmem : z ∈ H.edgeFinset \ G.edgeFinset := by rw [hz]; simp
      obtain ⟨hzH, hzG⟩ := mem_sdiff.1 hmem
      apply mem_image.2 ⟨z, hA H ht hc hle z hzH hzG, ?_⟩
      have recover := sdiff_union_of_subset hsub
      simpa [hz] using recover
    _ ≤ _ := card_image_le

/-- All supergraphs in the next triangle-free layer can only add one of
at most `(n²−4e)/2` edges. -/
theorem addition_budget {n e : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (he : G.edgeFinset.card = e) :
    4 * e + 2 * (Finset.univ.filter (fun H : SimpleGraph (Fin n) =>
      H.CliqueFree 3 ∧ H.edgeFinset.card = e + 1 ∧ G ≤ H)).card ≤ n ^ 2 := by
  classical
  let A : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun v w =>
    ¬ G.Adj v w ∧ ∀ z, G.Adj v z → ¬ G.Adj w z)
  have hdis {v w : Fin n} (ha : A.Adj v w) : ¬ G.Adj v w := by
    rcases ha.2 with h | h
    · exact h.1
    · exact fun hadj => h.1 hadj.symm
  have hfree {v w z : Fin n} (ha : A.Adj v w) (hvz : G.Adj v z) : ¬ G.Adj w z := by
    rcases ha.2 with h | h
    · exact h.2 z hvz
    · exact fun hwz => h.2 z hwz hvz
  have cap := edge_budget G A ht hdis hfree
  rw [he] at cap
  have hc := addition_count G A he (by
    intro H htH _ hle z hzH hzG
    induction z using Sym2.inductionOn with
    | _ u v =>
      have hadj : H.Adj u v := mem_edgeFinset.1 hzH
      have hnadj : ¬ G.Adj u v := fun huv => hzG (mem_edgeFinset.2 huv)
      apply mem_edgeFinset.2 (show A.Adj u v from ⟨hadj.ne, Or.inl ⟨hnadj, ?_⟩⟩)
      intro w huw hvw
      have hcl := H.isIndepSet_neighborSet_of_triangleFree htH w
      exact hcl (hle huw).symm (hle hvw).symm hadj.ne hadj)
  omega

end MO435881

namespace MO435881
open Finset SimpleGraph Classical

/-- Adding an edge between different connected components cannot create a triangle. -/
theorem bridge_triangle_free {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.CliqueFree 3)
    {a b : Fin n} (h : ¬ G.Reachable a b) : (G ⊔ edge a b).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.1 hs
  have noTri (x y z : Fin n) (hxy : G.Adj x y) (hxz : G.Adj x z) : ¬ G.Adj y z :=
    fun hyz => ht _ (is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩)
  have noComm (z : Fin n) (haz : G.Adj a z) (hbz : G.Adj b z) : False :=
    h (haz.reachable.trans hbz.symm.reachable)
  have sy : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ hadj => hadj.symm
  simp only [sup_adj, edge_adj] at huv huw hvw
  grind

/-- The product of the two sides of a nontrivial bipartition is at least n−1. -/
private theorem cross_card {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) (ht : sᶜ.Nonempty) :
    n ≤ (s ×ˢ sᶜ).card + 1 := by
  rw [card_product]
  have hsum := card_add_card_compl s
  simp only [Fintype.card_fin] at hsum
  have hsp := card_pos.2 hs
  have htp := card_pos.2 ht
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.card ≠ 0)
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : sᶜ.card ≠ 0)
  rw [ha, hb] at hsum ⊢
  nlinarith

/-- A disconnected triangle-free graph admits at least n−1 distinct single-edge extensions. -/
theorem sparse_additions {n e : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (he : G.edgeFinset.card = e) (hs : e + 2 ≤ n) :
    e + 1 ≤ (Finset.univ.filter (fun H : SimpleGraph (Fin n) =>
      H.CliqueFree 3 ∧ H.edgeFinset.card = e + 1 ∧ G ≤ H)).card := by
  classical
  have hnc : ¬ G.Preconnected := by
    intro hpc
    have hnon : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have cap := (show G.Connected from (connected_iff_exists_forall_reachable G).2 ⟨hnon.some, hpc _⟩).card_vert_le_card_edgeSet_add_one
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card, he] at cap
    omega
  change ¬ ∀ x y, G.Reachable x y at hnc
  push Not at hnc
  obtain ⟨a, b, hab⟩ := hnc
  let s := univ.filter (fun x => G.Reachable a x)
  have ha : a ∈ s := mem_filter.2 ⟨mem_univ _, Reachable.refl _⟩
  have hb : b ∈ sᶜ := mem_compl.2 (fun hmem => hab (mem_filter.1 hmem).2)
  have apart {u v : Fin n} (hu : u ∈ s) (hv : v ∈ sᶜ) : ¬ G.Reachable u v := by
    intro hconn
    exact (mem_compl.1 hv) (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.trans hconn⟩)
  have cross := cross_card s ⟨a, ha⟩ ⟨b, hb⟩
  apply le_trans (show e + 1 ≤ (s ×ˢ sᶜ).card by omega)
  apply card_le_card_of_injOn (fun xy : Fin n × Fin n => G ⊔ edge xy.1 xy.2)
  · intro ⟨u,v⟩ hpair
    obtain ⟨hu,hv⟩ := mem_product.1 hpair
    have hn := apart hu hv
    have hne : u ≠ v := by rintro rfl; exact hn (Reachable.refl _)
    have hnadj : ¬ G.Adj u v := fun huv => hn huv.reachable
    refine mem_filter.2 ⟨mem_univ _, bridge_triangle_free ht hn, ?_, le_sup_left⟩
    rw [← he]
    convert! G.card_edgeFinset_sup_edge hnadj hne using 1
    apply congrArg Finset.card
    ext z
    simp only [mem_edgeFinset]
  · intro ⟨u,v⟩ huv ⟨p,q⟩ hpq heq
    obtain ⟨hu,hv⟩ := mem_product.1 huv
    obtain ⟨hp,hq⟩ := mem_product.1 hpq
    have hn := apart hu hv
    have hne : u ≠ v := by rintro rfl; exact hn (Reachable.refl _)
    have hadj : (G ⊔ edge u v).Adj u v := Or.inr ((edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl,rfl⟩,hne⟩)
    change G ⊔ edge u v = G ⊔ edge p q at heq
    rw [heq] at hadj
    rcases hadj with hbad | hx
    · exact False.elim (hn hbad.reachable)
    · rcases ((edge_adj _ _ _ _).1 hx).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact False.elim ((mem_compl.1 hq) hu)

end MO435881

namespace MO435881
open Finset SimpleGraph Classical
open OMA.S_mo_435881

/-- A graph in layer e+1 has at most e+1 parents by deleting an edge. -/
theorem deletion_upper {n e : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (he : H.edgeFinset.card = e + 1) :
    (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
      G.CliqueFree 3 ∧ G.edgeFinset.card = e ∧ G ≤ H)).card ≤ e + 1 := by
  classical
  rw [← he]
  let choices := H.edgeFinset.image H.edgeFinset.erase
  calc
    _ ≤ choices.card := by
      apply card_le_card_of_injOn (fun G : SimpleGraph (Fin n) => G.edgeFinset) _
        (fun _ _ _ _ heq => edgeFinset_inj.1 heq)
      intro G hG
      obtain ⟨_, _, hc, hle⟩ := mem_filter.1 hG
      have hsub := edgeFinset_mono hle
      have hcard : (H.edgeFinset \ G.edgeFinset).card = 1 := by
        rw [card_sdiff_of_subset hsub, hc, he]; omega
      obtain ⟨z, hz⟩ := card_eq_one.1 hcard
      have hmem : z ∈ H.edgeFinset \ G.edgeFinset := by rw [hz]; simp
      obtain ⟨hzH, hzG⟩ := mem_sdiff.1 hmem
      refine mem_image.2 ⟨z, hzH, ?_⟩
      have recover := sdiff_union_of_subset hsub
      have hins : insert z G.edgeFinset = H.edgeFinset := by simpa [hz] using recover
      rw [← hins]
      simp [hzG]
    _ ≤ _ := card_image_le

/-- The dense tail is nonincreasing for every n. -/
theorem dense_tail {n e : ℕ} (he : n ^ 2 ≤ 6 * e + 2) : f n (e + 1) ≤ f n e := by
  classical
  let L (k : ℕ) := univ.filter fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = k
  let rel := fun (H G : SimpleGraph (Fin n)) => G ≤ H
  have hhi (H) (hh : H ∈ L (e+1)) : e+1 ≤ ((L e).bipartiteAbove rel H).card := by
    obtain ⟨_, ht, hc⟩ := mem_filter.1 hh
    simpa [L, rel, bipartiteAbove, Finset.filter_filter, and_assoc] using deletion_count H ht hc
  have hlo (G) (hh : G ∈ L e) : ((L (e+1)).bipartiteBelow rel G).card ≤ e+1 := by
    obtain ⟨_, ht, hc⟩ := mem_filter.1 hh
    have cap := addition_budget G ht hc
    have fin : (univ.filter fun H : SimpleGraph (Fin n) =>
      H.CliqueFree 3 ∧ H.edgeFinset.card = e+1 ∧ G ≤ H).card ≤ e+1 := by omega
    simpa [L, rel, bipartiteBelow, Finset.filter_filter, and_assoc] using fin
  have cnt := Finset.card_mul_le_card_mul rel hhi hlo
  exact Nat.le_of_mul_le_mul_right cnt (by omega)

/-- The sparse tail is nondecreasing for all n and e with e≤n−2. -/
theorem sparse_tail {n e : ℕ} (he : e + 2 ≤ n) : f n e ≤ f n (e + 1) := by
  classical
  let L (k : ℕ) := univ.filter fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = k
  let rel := fun (G H : SimpleGraph (Fin n)) => G ≤ H
  have hlo (G) (hh : G ∈ L e) : e+1 ≤ ((L (e+1)).bipartiteAbove rel G).card := by
    obtain ⟨_, ht, hc⟩ := mem_filter.1 hh
    simpa [L, rel, bipartiteAbove, Finset.filter_filter, and_assoc] using sparse_additions G ht hc he
  have hhi (H) (hh : H ∈ L (e+1)) : ((L e).bipartiteBelow rel H).card ≤ e+1 := by
    obtain ⟨_, _, hc⟩ := mem_filter.1 hh
    simpa [L, rel, bipartiteBelow, Finset.filter_filter, and_assoc] using deletion_upper H hc
  have cnt := Finset.card_mul_le_card_mul rel hlo hhi
  exact Nat.le_of_mul_le_mul_right cnt (by omega)

end MO435881

namespace OMA.R_mo_435881_R1
open OMA.S_mo_435881

/-- For even orders, exclude a strict fall followed by a strict rise inside
the middle range of edge counts. -/
def H1 : Prop := ∀ n i j : ℕ, n % 2 = 0 → n ≤ i+1 → 6*j+2 < n^2 → i < j →
  f n (i+1) < f n i → f n (j+1) ≤ f n j

/-- The corresponding remaining question for odd orders. -/
def H2 : Prop := ∀ n i j : ℕ, n % 2 = 1 → n ≤ i+1 → 6*j+2 < n^2 → i < j →
  f n (i+1) < f n i → f n (j+1) ≤ f n j

/-- Both subclaims follow from the original assertion. -/
theorem necessary (h : type_of% @OMA.S_mo_435881.main) : H1 ∧ H2 := by
  have noRise (n i j : ℕ) (hij : i < j) (hd : f n (i+1) < f n i) : f n (j+1) ≤ f n j := by
    obtain ⟨m, hm⟩ := h n
    by_cases hi : i < m
    · exact False.elim ((hm i).1 hi |>.not_gt hd)
    · exact (hm j).2 (by omega)
  exact ⟨fun n i j _ _ _ => noRise n i j, fun n i j _ _ _ => noRise n i j⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_435881.main := by
  classical
  intro h1 h2 n
  have noRise {i j : ℕ} (hij : i < j) (hd : f n (i+1) < f n i) : f n (j+1) ≤ f n j := by
    by_cases hsmall : i+2 ≤ n
    · exact False.elim ((MO435881.sparse_tail hsmall).not_gt hd)
    by_cases hlarge : n^2 ≤ 6*j+2
    · exact MO435881.dense_tail hlarge
    by_cases hn : n % 2 = 0
    · exact h1 n i j hn (by omega) (by omega) hij hd
    · exact h2 n i j (by omega) (by omega) (by omega) hij hd
  by_cases hasFall : ∃ i, f n (i+1) < f n i
  · refine ⟨Nat.find hasFall, fun i => ⟨?_, ?_⟩⟩
    · intro hi
      exact le_of_not_gt (Nat.find_min hasFall hi)
    · intro hi
      rcases hi.eq_or_lt with rfl | hi
      · exact (Nat.find_spec hasFall).le
      · exact noRise hi (Nat.find_spec hasFall)
  · refine ⟨n^2, fun i => ⟨?_, ?_⟩⟩
    · intro _
      exact le_of_not_gt (fun h => hasFall ⟨i,h⟩)
    · intro hi
      exact MO435881.dense_tail (by omega)

end OMA.R_mo_435881_R1
