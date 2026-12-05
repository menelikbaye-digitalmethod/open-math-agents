import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1

/-!
# Short cycles in counterexamples to Written on the Wall II, Conjecture 40

Write p, b, f for the path cover number, the largest induced bipartite subgraph
size and the largest induced forest size. A color class A of a maximum bipartite
subgraph has at least b/2 vertices. In A together with r further vertices, each
cycle has length at most 2r, since successors on the cycle inject its vertices
in A into those outside A. Choosing r = ⌈(p+1)/2⌉ therefore proves the desired
inequality for graphs of larger girth. If fewer than r vertices are available,
the same argument applies to the entire graph, which contains a cycle.

For p ≤ 3, two further vertices suffice. When they are nonadjacent, the only
possible cycle uses them and two distinct common neighbors in A. The low-p
residual requires this obstruction for every eligible independent set and pair.
The high-p residual also records the short cycle inside every eligible union.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1

open SimpleGraph Finset

/-- Residual for path cover number at most three. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    ¬ G.IsBipartite →
    (∀ S : Finset V,
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < G.pathCoverNumber + S.card) →
    (∀ B : Finset V,
      (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber < G.pathCoverNumber) →
    (∀ B : Finset V,
      (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      2 < (G.induce ((Bᶜ : Finset V) : Set V)).pathCoverNumber) →
    G.pathCoverNumber ≤ 3 →
    (∃ n, 3 ≤ n ∧ n ≤ 4 ∧ (cycleGraph n).IsContained G) →
    (∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      G.largestInducedBipartiteSubgraphSize ≤ 2 * A.card →
      ∀ x y : V, x ∉ A → y ∉ A → x ≠ y → ¬ G.Adj x y →
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b) →
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

/-- Residual for path cover number at least four. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    ¬ G.IsBipartite →
    (∀ S : Finset V,
      Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < G.pathCoverNumber + S.card) →
    (∀ B : Finset V,
      (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber < G.pathCoverNumber) →
    (∀ B : Finset V,
      (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      2 < (G.induce ((Bᶜ : Finset V) : Set V)).pathCoverNumber) →
    4 ≤ G.pathCoverNumber →
    (∃ n, 3 ≤ n ∧ n ≤ 2 * ((G.pathCoverNumber + 2) / 2) ∧ (cycleGraph n).IsContained G) →
    (∀ A R : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) → Disjoint A R →
      G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * (A.card + R.card) →
      ∃ n, 3 ≤ n ∧ n ≤ 2 * R.card ∧ (cycleGraph n).IsContained (G.induce ((A ∪ R : Finset V) : Set V))) →
    G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤ 2 * G.largestInducedForestSize

private theorem acyclic_of_rank {V : Type*} (G : SimpleGraph V) (rank : V → ℕ)
    (lower : ∀ v a b, G.Adj v a → G.Adj v b → rank a ≤ rank v → rank b ≤ rank v → a=b) :
    G.IsAcyclic := by
  classical
  apply SimpleGraph.isAcyclic_iff_free_cycleGraph.mpr
  rintro n hn ⟨φ⟩
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3, by omega⟩
  obtain ⟨v,_,hm⟩ := univ.exists_max_image (fun i : Fin (k+3) => rank (φ i)) univ_nonempty
  have hd : 1 < ((cycleGraph (k+3)).neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le]; decide
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hd
  apply hab
  apply φ.injective
  exact lower (φ v) (φ a) (φ b) (φ.toHom.map_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp ha))
    (φ.toHom.map_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)) (hm _ (mem_univ _)) (hm _ (mem_univ _))

/-- With two nonadjacent vertices covering all edges, only two distinct
common neighbors can make a cycle. -/
theorem acyclic_of_two_centers {V : Type*} (G : SimpleGraph V) (x y : V)
    (hne : x ≠ y) (hxy : ¬ G.Adj x y)
    (hcover : ∀ v w, G.Adj v w → v=x ∨ v=y ∨ w=x ∨ w=y)
    (hcommon : ∀ a b, G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b) :
    G.IsAcyclic := by
  classical
  let rank (v : V) := if v=x ∨ v=y then 1 else if G.Adj x v ∧ G.Adj y v then 0 else 2
  apply acyclic_of_rank G rank
  intro v a b hva hvb ha hb
  by_cases hvc : v=x ∨ v=y
  · have adjacentCommon (u : V) (hadj : G.Adj v u) (hu : rank u ≤ rank v) :
        G.Adj x u ∧ G.Adj y u := by
      have huc : ¬ (u=x ∨ u=y) := by
        rcases hvc with rfl | rfl <;> rintro (rfl|rfl) <;>
          first | exact hadj.ne rfl | exact hxy hadj | exact hxy hadj.symm
      by_contra h
      simp [rank,huc,h,hvc] at hu
    obtain ⟨hxa,hya⟩ := adjacentCommon a hva ha
    obtain ⟨hxb,hyb⟩ := adjacentCommon b hvb hb
    exact hcommon a b hxa hya hxb hyb
  · have ca : a=x ∨ a=y := by have := hcover v a hva; tauto
    have cb : b=x ∨ b=y := by have := hcover v b hvb; tauto
    by_contra hn
    have both : G.Adj x v ∧ G.Adj y v := by
      rcases ca with rfl | rfl <;> rcases cb with rfl | rfl <;> aesop (add safe SimpleGraph.Adj.symm)
    simp [rank,ca,hvc,both] at ha

theorem independent_add_two_le_forest {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (ind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (x y : V) (hx : x ∉ A) (hy : y ∉ A) (hne : x ≠ y) (hxy : ¬ G.Adj x y)
    (hc : ∀ a ∈ A, ∀ b ∈ A, G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b) :
    A.card+2 ≤ G.largestInducedForestSize := by
  classical
  let S := insert x (insert y A)
  let X : (S : Set V) := ⟨x, by simp [S]⟩
  let Y : (S : Set V) := ⟨y, by simp [S]⟩
  have hA (v : (S : Set V)) (hv : v ≠ X) (hv' : v ≠ Y) : v.val ∈ A := by
    have hm : v.val ∈ insert x (insert y A) := v.property
    have h1 : v.val ≠ x := fun h => hv (Subtype.ext h)
    have h2 : v.val ≠ y := fun h => hv' (Subtype.ext h)
    exact ((mem_insert.mp ((mem_insert.mp hm).resolve_left h1)).resolve_left h2)
  have forest : (G.induce (S : Set V)).IsAcyclic := by
    apply acyclic_of_two_centers _ X Y (fun h => hne (congrArg Subtype.val h)) hxy
    · intro v w adj
      by_contra! hn
      exact ind v (hA v hn.1 hn.2.1) w (hA w hn.2.2.1 hn.2.2.2) adj
    · intro a b hxa hya hxb hyb
      apply Subtype.ext
      exact hc a (hA a hxa.ne.symm hya.ne.symm) b (hA b hxb.ne.symm hyb.ne.symm) hxa hya hxb hyb
  have hS : S.card = A.card+2 := by simp [S,hx,hy,hne,Nat.add_assoc]
  rw [← hS]
  apply le_csSup (s := {n : ℕ | ∃ s : Finset V, (G.induce (s : Set V)).IsAcyclic ∧ s.card=n})
  · exact ⟨Fintype.card V, fun n ⟨s,_,hs⟩ => hs ▸ s.card_le_univ⟩
  · exact ⟨S,forest,rfl⟩

/-- At least half the vertices of a cycle in A ∪ R belong to R whenever
A is independent. Successors of cycle vertices in A lie outside A. -/
private theorem cycle_length_le_twice_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A R : Finset V) (ind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (n : ℕ) (hn : 3 ≤ n) (φ : (cycleGraph n).Copy G)
    (hmem : ∀ i, φ i ∈ A ∪ R) : n ≤ 2*R.card := by
  classical
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  let I : Finset (Fin (k+2)) := univ.filter fun i => φ i ∈ A
  have successor (i : Fin (k+2)) : (cycleGraph (k+2)).Adj i (i+1) :=
    cycleGraph_adj.mpr (Or.inr (by abel))
  have first : I.card ≤ Iᶜ.card := by
    apply card_le_card_of_injOn (fun i : Fin (k+2) => i+1)
    · intro i hi
      apply mem_compl.mpr
      intro h
      exact ind _ (mem_filter.mp hi).2 _ (mem_filter.mp h).2 (φ.toHom.map_adj (successor i))
    · intro i _ j _ h
      exact add_right_cancel h
  have second : Iᶜ.card ≤ R.card := by
    apply card_le_card_of_injOn (fun i => φ i)
    · intro i hi
      apply (mem_union.mp (hmem i)).resolve_left
      exact fun ha => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,ha⟩)
    · exact fun _ _ _ _ h => φ.injective h
  have total := Finset.card_add_card_compl I
  simp only [Fintype.card_fin] at total
  omega

private theorem exists_large_independent_set {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∧
      G.largestInducedBipartiteSubgraphSize ≤ 2*A.card := by
  classical
  have ex : {n | ∃ B : Finset V, (G.induce (B : Set V)).IsBipartite ∧ B.card=n}.Nonempty := by
    refine ⟨0,∅,?_,rfl⟩
    apply (induce_isBipartite_iff_exists_coloring _ _).mpr
    exact ⟨fun _ => 0,by simp⟩
  have bd : BddAbove {n | ∃ B : Finset V, (G.induce (B : Set V)).IsBipartite ∧ B.card=n} :=
    ⟨Fintype.card V,fun n ⟨s,_,he⟩ => he ▸ s.card_le_univ⟩
  obtain ⟨B,hB,hb⟩ := Nat.sSup_mem ex bd
  change B.card=G.largestInducedBipartiteSubgraphSize at hb
  obtain ⟨c,hc⟩ := (induce_isBipartite_iff_exists_coloring _ _).mp hB
  let X := B.filter fun v => c v=0
  let Y := B.filter fun v => ¬c v=0
  have hs : X.card+Y.card=B.card := card_filter_add_card_filter_not _
  rw [← hb]
  rcases le_total X.card Y.card with h | h
  · refine ⟨Y,?_,by omega⟩
    intro a ha b hB hab
    obtain ⟨ha,hca⟩ := mem_filter.mp ha
    obtain ⟨hb,hcb⟩ := mem_filter.mp hB
    have := hc a ha b hb hab
    omega
  · refine ⟨X,?_,by omega⟩
    intro a ha b hB hab
    obtain ⟨ha,hca⟩ := mem_filter.mp ha
    obtain ⟨hb,hcb⟩ := mem_filter.mp hB
    exact hc _ ha _ hb hab (hca.trans hcb.symm)

/-- Every non-bipartite graph violating Conjecture 40 contains a cycle
of length at most twice the ceiling of (p+1)/2, where p is its path-cover number. -/
theorem short_cycle_of_counterexample {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hnb : ¬ G.IsBipartite)
    (fail : ¬ G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤
      2*G.largestInducedForestSize) :
    ∃ n, 3 ≤ n ∧ n ≤ 2*((G.pathCoverNumber+2)/2) ∧ (cycleGraph n).IsContained G := by
  classical
  let r := (G.pathCoverNumber+2)/2
  obtain ⟨A,ind,hA⟩ := exists_large_independent_set G
  by_contra h
  have long (n : ℕ) (hn : 3 ≤ n) (c : (cycleGraph n).Copy G) : 2*r < n := by
    by_contra! hle
    exact h ⟨n,hn,hle,⟨c⟩⟩
  have enough : r ≤ Aᶜ.card := by
    by_contra! hsmall
    apply hnb
    apply SimpleGraph.IsAcyclic.isBipartite
    apply isAcyclic_iff_free_cycleGraph.mpr
    rintro n hn ⟨φ⟩
    have nle := cycle_length_le_twice_cover G A Aᶜ ind n hn φ (fun _ => by simp)
    have := long n hn φ
    omega
  obtain ⟨R,hR,hcard⟩ := Finset.exists_subset_card_eq enough
  have disj : Disjoint A R := Finset.disjoint_left.mpr fun x ha hr => (mem_compl.mp (hR hr)) ha
  let S := A ∪ R
  have hac : (G.induce (S : Set V)).IsAcyclic := by
    apply isAcyclic_iff_free_cycleGraph.mpr
    rintro n hn ⟨φ⟩
    let c := (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toCopy.comp φ
    have nle := cycle_length_le_twice_cover G A R ind n hn c (fun i => (φ i).property)
    have := long n hn c
    omega
  have bound : S.card ≤ G.largestInducedForestSize := by
    apply le_csSup (s := {n : ℕ | ∃ s : Finset V, (G.induce (s : Set V)).IsAcyclic ∧ s.card=n})
    · exact ⟨Fintype.card V, fun n ⟨s,_,he⟩ => he ▸ s.card_le_univ⟩
    · exact ⟨S,hac,rfl⟩
  change (A ∪ R).card ≤ _ at bound
  rw [card_union_of_disjoint disj,hcard] at bound
  dsimp [r] at bound
  omega


/-- Any choice of enough additional vertices to meet the conjectured bound must
produce a cycle, with its length controlled by the number of additional vertices. -/
private theorem local_cycle_of_counterexample {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (fail : ¬ G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤
      2 * G.largestInducedForestSize)
    (A R : Finset V) (ind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) (disj : Disjoint A R)
    (size : G.pathCoverNumber + G.largestInducedBipartiteSubgraphSize + 1 ≤
      2 * (A.card + R.card)) :
    ∃ n, 3 ≤ n ∧ n ≤ 2 * R.card ∧ (cycleGraph n).IsContained (G.induce ((A ∪ R : Finset V) : Set V)) := by
  classical
  let S := A ∪ R
  by_contra no
  have ac : (G.induce (S : Set V)).IsAcyclic := by
    apply isAcyclic_iff_free_cycleGraph.mpr
    rintro n hn ⟨φ⟩
    let c := (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toCopy.comp φ
    exact no ⟨n, hn, cycle_length_le_twice_cover G A R ind n hn c (fun i => (φ i).property), ⟨φ⟩⟩
  have bound : S.card ≤ G.largestInducedForestSize := by
    apply le_csSup (s := {n : ℕ | ∃ s : Finset V, (G.induce (s : Set V)).IsAcyclic ∧ s.card = n})
    · exact ⟨Fintype.card V, fun n ⟨s, _, he⟩ => he ▸ s.card_le_univ⟩
    · exact ⟨S, ac, rfl⟩
  change (A ∪ R).card ≤ _ at bound
  rw [card_union_of_disjoint disj] at bound
  omega

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1.H2 := by
  intro hlow hhigh V instF instD G hn con del nb cut bp cp
  by_contra fail
  have cycle := short_cycle_of_counterexample G nb fail
  by_cases small : G.pathCoverNumber ≤ 3
  · obtain ⟨n, hn', hlen, hex⟩ := cycle
    apply fail
    apply hlow V G hn con del nb cut bp cp small ⟨n, hn', by omega, hex⟩
    intro A ind size x y hx hy hne hxy
    by_contra no
    have unique : ∀ a ∈ A, ∀ b ∈ A, G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b := by
      intro a ha b hb hxa hya hxb hyb
      by_contra hab
      exact no ⟨a, ha, b, hb, hab, hxa, hya, hxb, hyb⟩
    have bound := independent_add_two_le_forest G A ind x y hx hy hne hxy unique
    omega
  · exact fail (hhigh V G hn con del nb cut bp cp (by omega) cycle (local_cycle_of_counterexample G fail))

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1
