-- Credit: @devallibus
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

/-!
Elimination of connectivity `κ = 4` in the triangle-free non-bipartite five-cycle far-vertex
case of Written on the Wall II #199.

Around an induced five-cycle `c : Fin 5 → V` and a vertex `z` at distance `2` from `c`,
we partition `N(z)` into vertices with `0`, `1`, or `2` neighbors on `c`. Induced trees
formed by attaching leaves from `N(z)` to induced `P₄` and `P₃` subpaths of `c`, together
with attaching two non-adjacent cycle vertices to `{z} ∪ N(z)`, force `tree(G) ≥ 7`
whenever `deg(z) ≥ 4`. Hence `κ = 4` is impossible and `5 ≤ κ`.

We split the remaining `κ ≥ 5` far-vertex case into:
- `H1`: every neighbor of a far vertex meets the five-cycle (zero-far-neighbor regime);
- `H2`: some far vertex has a neighbor also non-adjacent to the five-cycle.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

section

private theorem fin5_ne_cases (i a : Fin 5) (h : a ≠ i) :
    a = i + 1 ∨ a = i + 2 ∨ a = i + 3 ∨ a = i + 4 := by
  fin_cases i <;> fin_cases a <;> simp_all

private theorem fin5_not_adj_cases (i a : Fin 5) (h1 : a ≠ i + 4) (h2 : a ≠ i + 1) :
    a = i ∨ a = i + 2 ∨ a = i + 3 := by
  fin_cases i <;> fin_cases a <;> simp_all

private theorem fin5_W_eq (i j : Fin 5) (h1 : j + 4 = i + 4 ∨ j + 4 = i + 1)
    (h2 : j + 1 = i + 4 ∨ j + 1 = i + 1) : i = j := by
  fin_cases i <;> fin_cases j <;> simp_all

private theorem fin5_sub_one (i : Fin 5) : i - 1 = i + 4 := by
  fin_cases i <;> decide

private theorem fin5_mem_p4 (j a : Fin 5) (ha : a ≠ j) :
    a = j + 1 ∨ a = j + 2 ∨ a = j + 3 ∨ a = j + 4 := by
  fin_cases j <;> fin_cases a <;> simp_all

private theorem fin5_w_hit_k1 (k i : Fin 5) (h : k + 1 = i + 4 ∨ k + 1 = i + 1) :
    i = k ∨ i = k + 2 := by
  fin_cases k <;> fin_cases i <;> simp_all

private theorem fin5_w_hit_k4 (k i : Fin 5) (h : k + 4 = i + 4 ∨ k + 4 = i + 1) :
    i = k ∨ i = k + 3 := by
  fin_cases k <;> fin_cases i <;> simp_all

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private theorem singleton_tree (v : V) : (G.induce ({v} : Set V)).IsTree := by
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem tree_add_uniq_leaves (B S : Finset V)
    (hB : (G.induce (B : Set V)).IsTree)
    (hdis : Disjoint S B)
    (hSi : G.IsIndepSet (S : Set V))
    (huniq : ∀ x ∈ S, ∃ y ∈ B, G.Adj x y ∧ ∀ w ∈ B, G.Adj x w → w = y) :
    (G.induce (↑(B ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | @insert a S ha ih =>
    have hSB : Disjoint S B := hdis.mono_left (subset_insert _ _)
    have hSi' : G.IsIndepSet (S : Set V) :=
      hSi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have hT := ih hSB hSi' (fun x hx => huniq x (mem_insert_of_mem hx))
    obtain ⟨y, hyB, hay, hyu⟩ := huniq a (mem_insert_self a S)
    have haB : a ∉ B := fun h => Finset.disjoint_left.mp hdis (mem_insert_self a S) h
    have haU : a ∉ B ∪ S := by simp [ha, haB]
    have hyU : y ∈ B ∪ S := mem_union.mpr (Or.inl hyB)
    have hnew := hT.induce_insert_of_unique_adj haU hyU hay (by
      intro w hw haw
      rcases mem_union.mp hw with hwB | hwS
      · exact hyu w hwB haw
      · exact (hSi (mem_insert_self a S) (mem_insert_of_mem hwS) haw.ne haw).elim)
    rwa [union_insert]

private theorem tree_add_uniq_leaves_bound (B S : Finset V)
    (hB : (G.induce (B : Set V)).IsTree)
    (hdis : Disjoint S B)
    (hSi : G.IsIndepSet (S : Set V))
    (huniq : ∀ x ∈ S, ∃ y ∈ B, G.Adj x y ∧ ∀ w ∈ B, G.Adj x w → w = y) :
    B.card + S.card ≤ largestInducedTreeSize G := by
  have h := card_le_largestInducedTreeSize (tree_add_uniq_leaves B S hB hdis hSi huniq)
  rwa [card_union_of_disjoint hdis.symm] at h

omit [Fintype V] in
private theorem path3_isTree (a b c : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hnac : ¬ G.Adj a c) (hac : a ≠ c) :
    (G.induce (↑({a, b, c} : Finset V) : Set V)).IsTree := by
  have t1 : (G.induce (↑({c} : Finset V) : Set V)).IsTree := by
    rw [Finset.coe_singleton]
    exact singleton_tree (G := G) c
  have t2 : (G.induce (↑({b, c} : Finset V) : Set V)).IsTree := by
    apply t1.induce_insert_of_unique_adj (by simp [hbc.ne]) (by simp) hbc
    intro y hy _
    simpa using hy
  apply t2.induce_insert_of_unique_adj (by simp [hab.ne, hac]) (by simp) hab
  intro y hy hay
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl
  · rfl
  · exact (hnac hay).elim

omit [Fintype V] in
private theorem path4_isTree (a b c d : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (G.induce (↑({a, b, c, d} : Finset V) : Set V)).IsTree := by
  have t3 := path3_isTree b c d hbc hcd hnbd hbd
  apply t3.induce_insert_of_unique_adj (by simp [hab.ne, hac, had]) (by simp) hab
  intro y hy hay
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · rfl
  · exact (hnac hay).elim
  · exact (hnad hay).elim

omit [Fintype V] in
private theorem star_isTree (v : V) (S : Finset V)
    (hSi : G.IsIndepSet (S : Set V)) (hadj : ∀ x ∈ S, G.Adj v x) :
    (G.induce (↑(insert v S) : Set V)).IsTree := by
  have hvS : v ∉ S := fun h => (hadj v h).ne rfl
  have h1 : (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
    rw [Finset.coe_singleton]
    exact singleton_tree (G := G) v
  have hdis : Disjoint S {v} := by simp [hvS]
  have ht := tree_add_uniq_leaves {v} S h1 hdis hSi (by
    intro x hx
    exact ⟨v, mem_singleton_self v, (hadj x hx).symm, fun w hw _ => mem_singleton.mp hw⟩)
  have heq : ({v} : Finset V) ∪ S = insert v S := by ext x; simp
  rwa [heq] at ht

private theorem star_plus_two_leaves_bound (z a b : V) (S : Finset V)
    (hSi : G.IsIndepSet (S : Set V)) (hadj : ∀ x ∈ S, G.Adj z x)
    (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (hnza : ¬ G.Adj z a) (hnzb : ¬ G.Adj z b)
    (hza : z ≠ a) (hzb : z ≠ b)
    (haS : a ∉ S) (hbS : b ∉ S)
    (ha : ∃ x ∈ S, G.Adj a x ∧ ∀ y ∈ S, G.Adj a y → y = x)
    (hb : ∃ x ∈ S, G.Adj b x ∧ ∀ y ∈ S, G.Adj b y → y = x) :
    S.card + 3 ≤ largestInducedTreeSize G := by
  have hzS : z ∉ S := fun h => (hadj z h).ne rfl
  have hT := star_isTree z S hSi hadj
  have hdis : Disjoint ({a, b} : Finset V) (insert z S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    simp only [mem_insert, mem_singleton] at hx hxB
    rcases hx with rfl | rfl
    · rcases hxB with rfl | h
      · exact hza rfl
      · exact haS h
    · rcases hxB with rfl | h
      · exact hzb rfl
      · exact hbS h
  have hL : G.IsIndepSet (↑({a, b} : Finset V) : Set V) := by
    intro x hx y hy hne
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact hnab
    · exact fun h => hnab h.symm
    · exact (hne rfl).elim
  have huniq : ∀ x ∈ ({a, b} : Finset V), ∃ y ∈ insert z S, G.Adj x y ∧
      ∀ w ∈ insert z S, G.Adj x w → w = y := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · obtain ⟨y, hyS, hay, hyu⟩ := ha
      refine ⟨y, mem_insert_of_mem hyS, hay, fun w hw haw => ?_⟩
      rcases mem_insert.mp hw with rfl | hwS
      · exact (hnza haw.symm).elim
      · exact hyu w hwS haw
    · obtain ⟨y, hyS, hby, hyu⟩ := hb
      refine ⟨y, mem_insert_of_mem hyS, hby, fun w hw hbw => ?_⟩
      rcases mem_insert.mp hw with rfl | hwS
      · exact (hnzb hbw.symm).elim
      · exact hyu w hwS hbw
  have hbnd := tree_add_uniq_leaves_bound (insert z S) {a, b} hT hdis hL huniq
  rw [card_insert_of_notMem hzS, card_insert_of_notMem (by simpa using hab), card_singleton] at hbnd
  omega

/-- Connectivity `κ = 4` is impossible in the triangle-free far-vertex case. -/
theorem five_le_connectivity_of_H2
    (hG : G.Connected) (hk : 4 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (c : Fin 5 → V) (hinj : Function.Injective c)
    (hadj : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)))
    (hnadj : ∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2)))
    (hfar : ∃ z : V, ∀ i : Fin 5, ¬ G.Adj z (c i)) :
    5 ≤ vertexConnectivity G := by
  classical
  by_contra! hlt
  have hk4 : vertexConnectivity G = 4 := by omega
  have ht6 : largestInducedTreeSize G ≤ 6 := by omega
  let near : Finset V := univ.filter (fun x : V => ∃ i : Fin 5, G.Adj x (c i))
  have hne : near.Nonempty := ⟨c 0, mem_filter.mpr ⟨mem_univ _, 1, hadj 0⟩⟩
  have hnu : near ≠ univ := by
    obtain ⟨z₀, hz₀⟩ := hfar
    intro he
    have : z₀ ∈ near := he ▸ mem_univ z₀
    obtain ⟨i, hi⟩ := (mem_filter.mp this).2
    exact hz₀ i hi
  obtain ⟨z, hz_not_near, x₀, hx₀_near, hzx₀⟩ := hG.exists_adj_finset_compl hne hnu
  have hz_far : ∀ i : Fin 5, ¬ G.Adj z (c i) := fun i hi =>
    hz_not_near (mem_filter.mpr ⟨mem_univ _, i, hi⟩)
  have hzc_ne (i : Fin 5) : z ≠ c i := fun e => hz_far (i + 1) (e ▸ hadj i)
  have hi_ne (a b : Fin 5) (h : a ≠ b) : c a ≠ c b := fun e => h (hinj e)
  have hadj_symm (i : Fin 5) : G.Adj (c i) (c (i + 4)) := by
    have : (i + 4) + 1 = i := by fin_cases i <;> decide
    simpa [this] using (hadj (i + 4)).symm
  have hnadj_three (i : Fin 5) : ¬ G.Adj (c i) (c (i + 3)) := by
    have h := hnadj (i + 3)
    have h5 : (i + 3) + 2 = i := by fin_cases i <;> decide
    rw [h5] at h
    exact fun e => h e.symm
  have htri_c (w : V) (i : Fin 5) (h1 : G.Adj w (c i)) : ¬ G.Adj w (c (i + 1)) :=
    fun h2 => isIndepSet_neighborSet_of_triangleFree G htri w h1 h2 (hadj i).ne (hadj i)
  have htri_cm (w : V) (i : Fin 5) (h1 : G.Adj w (c i)) : ¬ G.Adj w (c (i + 4)) :=
    fun h2 => isIndepSet_neighborSet_of_triangleFree G htri w h1 h2 (hadj_symm i).ne (hadj_symm i)
  let Nz : Finset V := G.neighborFinset z
  have hNz_card : 4 ≤ Nz.card := by
    have h := connectivity_le_neighbor_card (G := G) z
    have hdeg : Nz.card = G.degree z := G.card_neighborFinset_eq_degree z
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at h
    omega
  have hNz_ind : G.IsIndepSet (Nz : Set V) := by
    intro a ha b hb hne'
    exact isIndepSet_neighborSet_of_triangleFree G htri z
      ((G.mem_neighborFinset z a).mp ha) ((G.mem_neighborFinset z b).mp hb) hne'
  have hNz_adj (w : V) (hw : w ∈ Nz) : G.Adj z w := (G.mem_neighborFinset z w).mp hw
  have hc_not_Nz (i : Fin 5) : c i ∉ Nz := fun h => hz_far i (hNz_adj _ h)
  let F : Finset V := Nz.filter (fun w => ∀ i : Fin 5, ¬ G.Adj w (c i))
  let U (i : Fin 5) : Finset V := Nz.filter (fun w =>
    G.Adj w (c i) ∧ ¬ G.Adj w (c (i + 2)) ∧ ¬ G.Adj w (c (i + 3)))
  let W (i : Fin 5) : Finset V := Nz.filter (fun w =>
    G.Adj w (c (i + 4)) ∧ G.Adj w (c (i + 1)))
  have hB4_tree (j : Fin 5) :
      (G.induce (↑({c (j + 1), c (j + 2), c (j + 3), c (j + 4)} : Finset V) : Set V)).IsTree := by
    apply path4_isTree (c (j + 1)) (c (j + 2)) (c (j + 3)) (c (j + 4))
    · simpa [add_assoc] using hadj (j + 1)
    · simpa [add_assoc] using hadj (j + 2)
    · simpa [add_assoc] using hadj (j + 3)
    · simpa [add_assoc] using hnadj (j + 1)
    · simpa [add_assoc] using hnadj_three (j + 1)
    · simpa [add_assoc] using hnadj (j + 2)
    · exact hi_ne (j + 1) (j + 3) (by fin_cases j <;> decide)
    · exact hi_ne (j + 1) (j + 4) (by fin_cases j <;> decide)
    · exact hi_ne (j + 2) (j + 4) (by fin_cases j <;> decide)
  have hB4_card (j : Fin 5) :
      ({c (j + 1), c (j + 2), c (j + 3), c (j + 4)} : Finset V).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hi_ne (j + 3) (j + 4) (by fin_cases j <;> decide)]
    · simp [hi_ne (j + 2) (j + 3) (by fin_cases j <;> decide),
            hi_ne (j + 2) (j + 4) (by fin_cases j <;> decide)]
    · simp [hi_ne (j + 1) (j + 2) (by fin_cases j <;> decide),
            hi_ne (j + 1) (j + 3) (by fin_cases j <;> decide),
            hi_ne (j + 1) (j + 4) (by fin_cases j <;> decide)]
  have hB3_tree (i : Fin 5) :
      (G.induce (↑({c (i + 1), c (i + 2), c (i + 3)} : Finset V) : Set V)).IsTree := by
    apply path3_isTree (c (i + 1)) (c (i + 2)) (c (i + 3))
    · simpa [add_assoc] using hadj (i + 1)
    · simpa [add_assoc] using hadj (i + 2)
    · simpa [add_assoc] using hnadj (i + 1)
    · exact hi_ne (i + 1) (i + 3) (by fin_cases i <;> decide)
  have hB3_card (i : Fin 5) :
      ({c (i + 1), c (i + 2), c (i + 3)} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hi_ne (i + 2) (i + 3) (by fin_cases i <;> decide)]
    · simp [hi_ne (i + 1) (i + 2) (by fin_cases i <;> decide),
            hi_ne (i + 1) (i + 3) (by fin_cases i <;> decide)]
  have hU_only (i : Fin 5) (w : V) (hw : w ∈ U i) (a : Fin 5) (hwa : G.Adj w (c a)) : a = i := by
    obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp hw
    have h4 := htri_c w i h1
    have h5 := htri_cm w i h1
    by_contra hne'
    rcases fin5_ne_cases i a hne' with rfl | rfl | rfl | rfl
    · exact h4 hwa
    · exact h2 hwa
    · exact h3 hwa
    · exact h5 hwa
  have hW_only (i : Fin 5) (w : V) (hw : w ∈ W i) (a : Fin 5) (hwa : G.Adj w (c a)) :
      a = i + 4 ∨ a = i + 1 := by
    obtain ⟨_, hm, hp⟩ := mem_filter.mp hw
    have h0 : ¬ G.Adj w (c i) := by
      have := htri_c w (i + 4) hm
      have he : (i + 4) + 1 = i := by fin_cases i <;> decide
      rwa [he] at this
    have h2 : ¬ G.Adj w (c (i + 2)) := by
      have := htri_c w (i + 1) hp
      have he : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
      rwa [he] at this
    have h3 : ¬ G.Adj w (c (i + 3)) := by
      have := htri_cm w (i + 4) hm
      have he : (i + 4) + 4 = i + 3 := by fin_cases i <;> decide
      rwa [he] at this
    by_contra hnot
    push Not at hnot
    rcases fin5_not_adj_cases i a hnot.1 hnot.2 with rfl | rfl | rfl
    · exact h0 hwa
    · exact h2 hwa
    · exact h3 hwa
  have hUW_disj (i j : Fin 5) : Disjoint (U i) (W j) := by
    apply Finset.disjoint_left.mpr
    intro w hwu hww
    have h1 := hU_only i w hwu (j + 4) (mem_filter.mp hww).2.1
    have h2 := hU_only i w hwu (j + 1) (mem_filter.mp hww).2.2
    have hne' : j + 4 ≠ j + 1 := by fin_cases j <;> decide
    exact hne' (h1.trans h2.symm)
  have hWW_disj (i j : Fin 5) (hij : i ≠ j) : Disjoint (W i) (W j) := by
    apply Finset.disjoint_left.mpr
    intro w h1 h2
    have ha := hW_only i w h1 (j + 4) (mem_filter.mp h2).2.1
    have hb := hW_only i w h1 (j + 1) (mem_filter.mp h2).2.2
    exact hij (fin5_W_eq i j ha hb)
  have hcover (w : V) (hw : w ∈ Nz) :
      w ∈ F ∨ (∃ i : Fin 5, w ∈ U i) ∨ (∃ i : Fin 5, w ∈ W i) := by
    by_cases hf : ∀ i : Fin 5, ¬ G.Adj w (c i)
    · exact Or.inl (mem_filter.mpr ⟨hw, hf⟩)
    · push Not at hf
      obtain ⟨k, hwk⟩ := hf
      by_cases hp2 : G.Adj w (c (k + 2))
      · refine Or.inr (Or.inr ⟨k + 1, mem_filter.mpr ⟨hw, ?_, ?_⟩⟩)
        · have : (k + 1) + 4 = k := by fin_cases k <;> decide
          simpa [this] using hwk
        · have : (k + 1) + 1 = k + 2 := by fin_cases k <;> decide
          simpa [this] using hp2
      · by_cases hp3 : G.Adj w (c (k + 3))
        · refine Or.inr (Or.inr ⟨k + 4, mem_filter.mpr ⟨hw, ?_, ?_⟩⟩)
          · have : (k + 4) + 4 = k + 3 := by fin_cases k <;> decide
            simpa [this] using hp3
          · have : (k + 4) + 1 = k := by fin_cases k <;> decide
            simpa [this] using hwk
        · exact Or.inr (Or.inl ⟨k, mem_filter.mpr ⟨hw, hwk, hp2, hp3⟩⟩)
  let S (j : Fin 5) : Finset V := ((univ.erase j).biUnion U) ∪ W (j + 4) ∪ W (j + 1)
  have hS_sub_Nz (j : Fin 5) : S j ⊆ Nz := by
    intro w hw
    simp only [S, mem_union, mem_biUnion, mem_erase] at hw
    rcases hw with (⟨i, _, hwi⟩ | hwm) | hwp
    · exact (mem_filter.mp hwi).1
    · exact (mem_filter.mp hwm).1
    · exact (mem_filter.mp hwp).1
  have hS_uniq (j : Fin 5) (w : V) (hw : w ∈ S j) :
      ∃ y ∈ ({c (j + 1), c (j + 2), c (j + 3), c (j + 4)} : Finset V),
        G.Adj w y ∧ ∀ u ∈ ({c (j + 1), c (j + 2), c (j + 3), c (j + 4)} : Finset V),
          G.Adj w u → u = y := by
    simp only [S, mem_union, mem_biUnion, mem_erase, mem_univ, and_true] at hw
    have hmemB (a : Fin 5) (ha : a ≠ j) :
        c a ∈ ({c (j + 1), c (j + 2), c (j + 3), c (j + 4)} : Finset V) := by
      rcases fin5_mem_p4 j a ha with rfl | rfl | rfl | rfl <;> simp
    rcases hw with (⟨i, hij, hwi⟩ | hwm) | hwp
    · refine ⟨c i, hmemB i hij, (mem_filter.mp hwi).2.1, fun u hu hwu => ?_⟩
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> rw [hU_only i w hwi _ hwu]
    · have hne' : j + 3 ≠ j := by fin_cases j <;> decide
      have he1 : (j + 4) + 4 = j + 3 := by fin_cases j <;> decide
      have he2 : (j + 4) + 1 = j := by fin_cases j <;> decide
      refine ⟨c (j + 3), hmemB (j + 3) hne', by simpa [he1] using (mem_filter.mp hwm).2.1, fun u hu hwu => ?_⟩
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> try rfl
      all_goals
        have hor := hW_only (j + 4) w hwm _ hwu
        rw [he1, he2] at hor
        rcases hor with h | h
        · exact congrArg c h
        · exact absurd h (by fin_cases j <;> decide)
    · have hne' : j + 2 ≠ j := by fin_cases j <;> decide
      have he1 : (j + 1) + 4 = j := by fin_cases j <;> decide
      have he2 : (j + 1) + 1 = j + 2 := by fin_cases j <;> decide
      refine ⟨c (j + 2), hmemB (j + 2) hne', by simpa [he2] using (mem_filter.mp hwp).2.2, fun u hu hwu => ?_⟩
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> try rfl
      all_goals
        have hor := hW_only (j + 1) w hwp _ hwu
        rw [he1, he2] at hor
        rcases hor with h | h
        · exact absurd h (by fin_cases j <;> decide)
        · exact congrArg c h
  have hS_card (j : Fin 5) : (S j).card ≤ 2 := by
    let B : Finset V := {c (j + 1), c (j + 2), c (j + 3), c (j + 4)}
    have hdis : Disjoint (S j) B := by
      apply Finset.disjoint_left.mpr
      intro w hw hwb
      have hwNz := hS_sub_Nz j hw
      simp only [B, mem_insert, mem_singleton] at hwb
      rcases hwb with rfl | rfl | rfl | rfl <;> exact hc_not_Nz _ hwNz
    have hbnd := tree_add_uniq_leaves_bound B (S j) (hB4_tree j) hdis
      (hNz_ind.mono (by exact_mod_cast hS_sub_Nz j)) (hS_uniq j)
    rw [hB4_card j] at hbnd
    omega
  have hFU_empty (j : Fin 5) (hSj : (S j).Nonempty) : F = ∅ ∧ U j = ∅ := by
    obtain ⟨x, hxS⟩ := hSj
    have hxNz : x ∈ Nz := hS_sub_Nz j hxS
    let B : Finset V := {c (j + 1), c (j + 2), c (j + 3), c (j + 4)}
    obtain ⟨y, hyB, hxy, hyu⟩ := hS_uniq j x hxS
    have hxB : x ∉ B := by
      intro h
      simp only [B, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact hc_not_Nz _ hxNz
    have t5 : (G.induce (↑(insert x B) : Set V)).IsTree :=
      (hB4_tree j).induce_insert_of_unique_adj hxB hyB hxy hyu
    have hzB : z ∉ insert x B := by
      simp only [B, mem_insert, mem_singleton, not_or]
      exact ⟨(hNz_adj x hxNz).ne, hzc_ne _, hzc_ne _, hzc_ne _, hzc_ne _⟩
    have t6 : (G.induce (↑(insert z (insert x B)) : Set V)).IsTree := by
      apply t5.induce_insert_of_unique_adj hzB (mem_insert_self x B) (hNz_adj x hxNz)
      intro u hu hzu
      simp only [B, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact (hz_far _ hzu).elim
      · exact (hz_far _ hzu).elim
      · exact (hz_far _ hzu).elim
      · exact (hz_far _ hzu).elim
    have hkill_leaf (w : V) (hwNz : w ∈ Nz) (hwnoB : ∀ a : Fin 5, a ≠ j → ¬ G.Adj w (c a)) : False := by
      have hwx : w ≠ x := by
        intro he
        subst he
        simp only [mem_insert, mem_singleton] at hyB
        rcases hyB with rfl | rfl | rfl | rfl
        all_goals exact hwnoB _ (by fin_cases j <;> decide) hxy
      have hwT : w ∉ insert z (insert x B) := by
        simp only [B, mem_insert, mem_singleton, not_or]
        refine ⟨(hNz_adj w hwNz).ne.symm, hwx, ?_, ?_, ?_, ?_⟩
        all_goals exact fun e => hc_not_Nz _ (e ▸ hwNz)
      have t7 : (G.induce (↑(insert w (insert z (insert x B))) : Set V)).IsTree := by
        apply t6.induce_insert_of_unique_adj hwT (mem_insert_self z _) (hNz_adj w hwNz).symm
        intro u hu hwu
        simp only [B, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact (hNz_ind hwNz hxNz hwx hwu).elim
        · exact (hwnoB (j + 1) (by fin_cases j <;> decide) hwu).elim
        · exact (hwnoB (j + 2) (by fin_cases j <;> decide) hwu).elim
        · exact (hwnoB (j + 3) (by fin_cases j <;> decide) hwu).elim
        · exact (hwnoB (j + 4) (by fin_cases j <;> decide) hwu).elim
      have h7 := card_le_largestInducedTreeSize t7
      rw [card_insert_of_notMem hwT, card_insert_of_notMem hzB, card_insert_of_notMem hxB,
        hB4_card j] at h7
      omega
    constructor
    · apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hkill_leaf w (mem_filter.mp hw).1 (fun a _ => (mem_filter.mp hw).2 a)
    · apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hkill_leaf w (mem_filter.mp hw).1 (fun a ha hwa => ha (hU_only j w hw a hwa))
  have hW3_card (i : Fin 5) : (W (i + 4)).card + (W i).card + (W (i + 1)).card ≤ 3 := by
    let B3 : Finset V := {c (i + 1), c (i + 2), c (i + 3)}
    let L : Finset V := W (i + 4) ∪ W i ∪ W (i + 1)
    have hL_sub : L ⊆ Nz := by
      intro w hw
      simp only [L, mem_union] at hw
      rcases hw with (h | h) | h <;> exact (mem_filter.mp h).1
    have hdis : Disjoint L B3 := by
      apply Finset.disjoint_left.mpr
      intro w hw hwb
      have hwNz := hL_sub hw
      simp only [B3, mem_insert, mem_singleton] at hwb
      rcases hwb with rfl | rfl | rfl <;> exact hc_not_Nz _ hwNz
    have huniq : ∀ w ∈ L, ∃ y ∈ B3, G.Adj w y ∧ ∀ u ∈ B3, G.Adj w u → u = y := by
      intro w hw
      simp only [L, mem_union] at hw
      rcases hw with (hwm | hw0) | hwp
      · have he1 : (i + 4) + 4 = i + 3 := by fin_cases i <;> decide
        have he2 : (i + 4) + 1 = i := by fin_cases i <;> decide
        refine ⟨c (i + 3), by simp [B3], by simpa [he1] using (mem_filter.mp hwm).2.1, fun u hu hwu => ?_⟩
        simp only [B3, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> try rfl
        all_goals
          have hor := hW_only (i + 4) w hwm _ hwu
          rw [he1, he2] at hor
          rcases hor with h | h
          · exact congrArg c h
          · exact absurd h (by fin_cases i <;> decide)
      · refine ⟨c (i + 1), by simp [B3], (mem_filter.mp hw0).2.2, fun u hu hwu => ?_⟩
        simp only [B3, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> try rfl
        all_goals
          have hor := hW_only i w hw0 _ hwu
          rcases hor with h | h
          · exact absurd h (by fin_cases i <;> decide)
          · exact congrArg c h
      · have he1 : (i + 1) + 4 = i := by fin_cases i <;> decide
        have he2 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
        refine ⟨c (i + 2), by simp [B3], by simpa [he2] using (mem_filter.mp hwp).2.2, fun u hu hwu => ?_⟩
        simp only [B3, mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> try rfl
        all_goals
          have hor := hW_only (i + 1) w hwp _ hwu
          rw [he1, he2] at hor
          rcases hor with h | h
          · exact absurd h (by fin_cases i <;> decide)
          · exact congrArg c h
    have hbnd := tree_add_uniq_leaves_bound B3 L (hB3_tree i) hdis
      (hNz_ind.mono (by exact_mod_cast hL_sub)) huniq
    have hd1 : Disjoint (W (i + 4)) (W i) := hWW_disj (i + 4) i (by fin_cases i <;> decide)
    have hd2 : Disjoint (W (i + 4) ∪ W i) (W (i + 1)) := by
      apply Finset.disjoint_union_left.mpr
      exact ⟨hWW_disj (i + 4) (i + 1) (by fin_cases i <;> decide),
             hWW_disj i (i + 1) (by fin_cases i <;> decide)⟩
    have hLcard : L.card = (W (i + 4)).card + (W i).card + (W (i + 1)).card := by
      dsimp [L]
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]
    rw [hB3_card i, hLcard] at hbnd
    omega
  have hS_W_le (j : Fin 5) : (W (j + 4)).card + (W (j + 1)).card ≤ 2 := by
    have hd : Disjoint (W (j + 4)) (W (j + 1)) := hWW_disj (j + 4) (j + 1) (by fin_cases j <;> decide)
    have hsub : W (j + 4) ∪ W (j + 1) ⊆ S j := by
      intro w hw
      simp only [S, mem_union] at hw ⊢
      rcases hw with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have := (card_le_card hsub).trans (hS_card j)
    rwa [card_union_of_disjoint hd] at this
  have hS_UW_le (j i : Fin 5) (hij : i ≠ j) :
      (U i).card + (W (j + 4)).card + (W (j + 1)).card ≤ 2 := by
    have hd1 : Disjoint (U i) (W (j + 4)) := hUW_disj i (j + 4)
    have hd2 : Disjoint (U i ∪ W (j + 4)) (W (j + 1)) :=
      Finset.disjoint_union_left.mpr ⟨hUW_disj i (j + 1), hWW_disj (j + 4) (j + 1) (by fin_cases j <;> decide)⟩
    have hsub : U i ∪ W (j + 4) ∪ W (j + 1) ⊆ S j := by
      intro w hw
      simp only [S, mem_union, mem_biUnion, mem_erase, mem_univ, and_true] at hw ⊢
      rcases hw with (h | h) | h
      · exact Or.inl (Or.inl ⟨i, hij, h⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have := (card_le_card hsub).trans (hS_card j)
    rwa [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at this
  have hx₀Nz : x₀ ∈ Nz := (G.mem_neighborFinset z x₀).mpr hzx₀
  have hF_empty : F = ∅ := by
    rcases hcover x₀ hx₀Nz with hf | ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨k, hxk⟩ := (mem_filter.mp hx₀_near).2
      exact ((mem_filter.mp hf).2 k hxk).elim
    · have hne' : (S (i + 1)).Nonempty := by
        refine ⟨x₀, ?_⟩
        simp only [S, mem_union, mem_biUnion, mem_erase, mem_univ, and_true]
        exact Or.inl (Or.inl ⟨i, by fin_cases i <;> decide, hi⟩)
      exact (hFU_empty (i + 1) hne').1
    · have hne' : (S (i + 1)).Nonempty := by
        refine ⟨x₀, ?_⟩
        have he : (i + 1) + 4 = i := by fin_cases i <;> decide
        simp only [S, he, mem_union]
        exact Or.inl (Or.inr hi)
      exact (hFU_empty (i + 1) hne').1
  have hsum_ge : 4 ≤ (∑ i : Fin 5, (U i).card) + (∑ i : Fin 5, (W i).card) := by
    have hsub : Nz ⊆ univ.biUnion U ∪ univ.biUnion W := by
      intro w hw
      rcases hcover w hw with hf | ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hF_empty] at hf; simp at hf
      · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩))
      · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩))
    have hc1 := card_le_card hsub
    have hc2 := card_union_le (univ.biUnion U) (univ.biUnion W)
    have hcU : (univ.biUnion U).card ≤ ∑ i : Fin 5, (U i).card := card_biUnion_le
    have hcW : (univ.biUnion W).card ≤ ∑ i : Fin 5, (W i).card := card_biUnion_le
    omega
  by_cases hexU : ∃ k : Fin 5, (U k).Nonempty
  · obtain ⟨k, hUk⟩ := hexU
    have hU_other (j : Fin 5) (hjk : j ≠ k) : U j = ∅ := by
      have hSj : (S j).Nonempty := by
        obtain ⟨u, hu⟩ := hUk
        refine ⟨u, ?_⟩
        simp only [S, mem_union, mem_biUnion, mem_erase, mem_univ, and_true]
        exact Or.inl (Or.inl ⟨k, hjk.symm, hu⟩)
      exact (hFU_empty j hSj).2
    have hUsum : ∑ i : Fin 5, (U i).card = (U k).card := by
      rw [Finset.sum_eq_single k]
      · intro j _ hjk
        rw [hU_other j hjk, card_empty]
      · intro h; exact (h (mem_univ k)).elim
    have hUk_pos : 1 ≤ (U k).card := card_pos.mpr hUk
    have hb1 := hS_UW_le (k + 1) k (by fin_cases k <;> decide)
    have hb2 := hS_UW_le (k + 2) k (by fin_cases k <;> decide)
    have hb3 := hS_UW_le (k + 3) k (by fin_cases k <;> decide)
    have hb4 := hS_UW_le (k + 4) k (by fin_cases k <;> decide)
    have he1m : (k + 1) + 4 = k := by fin_cases k <;> decide
    have he1p : (k + 1) + 1 = k + 2 := by fin_cases k <;> decide
    have he2m : (k + 2) + 4 = k + 1 := by fin_cases k <;> decide
    have he2p : (k + 2) + 1 = k + 3 := by fin_cases k <;> decide
    have he3m : (k + 3) + 4 = k + 2 := by fin_cases k <;> decide
    have he3p : (k + 3) + 1 = k + 4 := by fin_cases k <;> decide
    have he4m : (k + 4) + 4 = k + 3 := by fin_cases k <;> decide
    have he4p : (k + 4) + 1 = k := by fin_cases k <;> decide
    rw [he1m, he1p] at hb1
    rw [he2m, he2p] at hb2
    rw [he3m, he3p] at hb3
    rw [he4m, he4p] at hb4
    have hWsum : ∑ i : Fin 5, (W i).card =
        (W k).card + (W (k + 1)).card + (W (k + 2)).card + (W (k + 3)).card + (W (k + 4)).card := by
      fin_cases k <;> simp [Fin.sum_univ_five] <;> ring
    rw [hUsum, hWsum] at hsum_ge
    have hWk_eq : (W k).card = 1 := by omega
    have hWk2_eq : (W (k + 2)).card = 0 := by omega
    have hWk3_eq : (W (k + 3)).card = 0 := by omega
    obtain ⟨wk, hwk_mem⟩ := card_eq_one.mp hWk_eq
    have hwk_in : wk ∈ W k := hwk_mem ▸ mem_singleton_self wk
    have hwk_Nz : wk ∈ Nz := (mem_filter.mp hwk_in).1
    have hWk2_e : W (k + 2) = ∅ := card_eq_zero.mp hWk2_eq
    have hWk3_e : W (k + 3) = ∅ := card_eq_zero.mp hWk3_eq
    have huniq_ck1 : ∀ y ∈ Nz, G.Adj (c (k + 1)) y → y = wk := by
      intro y hy hcy
      rcases hcover y hy with hf | ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hF_empty] at hf; simp at hf
      · have hik : i = k := by
          by_contra hne'
          rw [hU_other i hne'] at hi; simp at hi
        rw [hik] at hi
        have := hU_only k y hi (k + 1) hcy.symm
        exact absurd this (by fin_cases k <;> decide)
      · rcases fin5_w_hit_k1 k i (hW_only i y hi (k + 1) hcy.symm) with rfl | rfl
        · rw [hwk_mem] at hi; exact mem_singleton.mp hi
        · rw [hWk2_e] at hi; simp at hi
    have huniq_ck4 : ∀ y ∈ Nz, G.Adj (c (k + 4)) y → y = wk := by
      intro y hy hcy
      rcases hcover y hy with hf | ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [hF_empty] at hf; simp at hf
      · have hik : i = k := by
          by_contra hne'
          rw [hU_other i hne'] at hi; simp at hi
        rw [hik] at hi
        have := hU_only k y hi (k + 4) hcy.symm
        exact absurd this (by fin_cases k <;> decide)
      · rcases fin5_w_hit_k4 k i (hW_only i y hi (k + 4) hcy.symm) with rfl | rfl
        · rw [hwk_mem] at hi; exact mem_singleton.mp hi
        · rw [hWk3_e] at hi; simp at hi
    have hwk_adj1 : G.Adj (c (k + 1)) wk := (mem_filter.mp hwk_in).2.2.symm
    have hwk_adj4 : G.Adj (c (k + 4)) wk := (mem_filter.mp hwk_in).2.1.symm
    have h7 := star_plus_two_leaves_bound z (c (k + 1)) (c (k + 4)) Nz hNz_ind hNz_adj
      (hi_ne (k + 1) (k + 4) (by fin_cases k <;> decide))
      (by simpa [add_assoc] using hnadj_three (k + 1))
      (hz_far _) (hz_far _) (hzc_ne _) (hzc_ne _) (hc_not_Nz _) (hc_not_Nz _)
      ⟨wk, hwk_Nz, hwk_adj1, huniq_ck1⟩
      ⟨wk, hwk_Nz, hwk_adj4, huniq_ck4⟩
    omega
  · push Not at hexU
    have hU_empty (i : Fin 5) : U i = ∅ := hexU i
    have hUsum : ∑ i : Fin 5, (U i).card = 0 := by simp [hU_empty]
    rw [hUsum, zero_add] at hsum_ge
    have hW_le1 (i : Fin 5) : (W i).card ≤ 1 := by
      by_contra! hge2
      have h1 := hS_W_le (i + 1)
      have h2 := hS_W_le (i + 4)
      have h3 := hW3_card i
      have hWsum : ∑ a : Fin 5, (W a).card =
          (W (i + 4)).card + (W i).card + (W (i + 1)).card + (W (i + 2)).card + (W (i + 3)).card := by
        fin_cases i <;> simp [Fin.sum_univ_five] <;> ring
      have he1m : (i + 1) + 4 = i := by fin_cases i <;> decide
      have he1p : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
      have he2m : (i + 4) + 4 = i + 3 := by fin_cases i <;> decide
      have he2p : (i + 4) + 1 = i := by fin_cases i <;> decide
      rw [he1m, he1p] at h1
      rw [he2m, he2p] at h2
      rw [hWsum] at hsum_ge
      omega
    have hex_j : ∃ j : Fin 5, (W (j + 1)).Nonempty ∧ (W (j + 2)).Nonempty ∧
        (W (j + 3)).Nonempty ∧ (W (j + 4)).Nonempty := by
      by_cases h0 : (W 0).Nonempty
      · by_cases h1 : (W 1).Nonempty
        · by_cases h2 : (W 2).Nonempty
          · by_cases h3 : (W 3).Nonempty
            · exact ⟨4, by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩
            · have h30 : (W 3).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h3)
              have h4 : (W 4).Nonempty := by
                have := hW_le1 0; have := hW_le1 1; have := hW_le1 2
                rw [Fin.sum_univ_five] at hsum_ge
                exact card_pos.mp (by omega)
              exact ⟨3, by simpa using h4, by simpa using h0, by simpa using h1, by simpa using h2⟩
          · have h20 : (W 2).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h2)
            have h3 : (W 3).Nonempty := by
              have := hW_le1 0; have := hW_le1 1; have := hW_le1 4
              rw [Fin.sum_univ_five] at hsum_ge
              exact card_pos.mp (by omega)
            have h4 : (W 4).Nonempty := by
              have := hW_le1 0; have := hW_le1 1; have := hW_le1 3
              rw [Fin.sum_univ_five] at hsum_ge
              exact card_pos.mp (by omega)
            exact ⟨2, by simpa using h3, by simpa using h4, by simpa using h0, by simpa using h1⟩
        · have h10 : (W 1).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h1)
          have h2 : (W 2).Nonempty := by
            have := hW_le1 0; have := hW_le1 3; have := hW_le1 4
            rw [Fin.sum_univ_five] at hsum_ge
            exact card_pos.mp (by omega)
          have h3 : (W 3).Nonempty := by
            have := hW_le1 0; have := hW_le1 2; have := hW_le1 4
            rw [Fin.sum_univ_five] at hsum_ge
            exact card_pos.mp (by omega)
          have h4 : (W 4).Nonempty := by
            have := hW_le1 0; have := hW_le1 2; have := hW_le1 3
            rw [Fin.sum_univ_five] at hsum_ge
            exact card_pos.mp (by omega)
          exact ⟨1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h0⟩
      · have h00 : (W 0).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h0)
        have h1 : (W 1).Nonempty := by
          have := hW_le1 2; have := hW_le1 3; have := hW_le1 4
          rw [Fin.sum_univ_five] at hsum_ge
          exact card_pos.mp (by omega)
        have h2 : (W 2).Nonempty := by
          have := hW_le1 1; have := hW_le1 3; have := hW_le1 4
          rw [Fin.sum_univ_five] at hsum_ge
          exact card_pos.mp (by omega)
        have h3 : (W 3).Nonempty := by
          have := hW_le1 1; have := hW_le1 2; have := hW_le1 4
          rw [Fin.sum_univ_five] at hsum_ge
          exact card_pos.mp (by omega)
        have h4 : (W 4).Nonempty := by
          have := hW_le1 1; have := hW_le1 2; have := hW_le1 3
          rw [Fin.sum_univ_five] at hsum_ge
          exact card_pos.mp (by omega)
        exact ⟨0, by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    obtain ⟨j, ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩ := hex_j
    let Q : Finset V := {a1, a2, a3, a4}
    have hQ_sub : Q ⊆ Nz := by
      intro w hw
      simp only [Q, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact (mem_filter.mp ha1).1
      · exact (mem_filter.mp ha2).1
      · exact (mem_filter.mp ha3).1
      · exact (mem_filter.mp ha4).1
    have ha_ne {p q : Fin 5} {u v : V} (hpq : p ≠ q) (hu : u ∈ W p) (hv : v ∈ W q) : u ≠ v :=
      fun he => Finset.disjoint_left.mp (hWW_disj p q hpq) hu (he ▸ hv)
    have hQ_card : Q.card = 4 := by
      dsimp [Q]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [ha_ne (by fin_cases j <;> decide) ha3 ha4]
      · simp [ha_ne (by fin_cases j <;> decide) ha2 ha3,
              ha_ne (by fin_cases j <;> decide) ha2 ha4]
      · simp [ha_ne (by fin_cases j <;> decide) ha1 ha2,
              ha_ne (by fin_cases j <;> decide) ha1 ha3,
              ha_ne (by fin_cases j <;> decide) ha1 ha4]
    have ha2_adj1 : G.Adj (c (j + 1)) a2 := by
      have : (j + 2) + 4 = j + 1 := by fin_cases j <;> decide
      simpa [this] using (mem_filter.mp ha2).2.1.symm
    have ha3_adj4 : G.Adj (c (j + 4)) a3 := by
      have : (j + 3) + 1 = j + 4 := by fin_cases j <;> decide
      simpa [this] using (mem_filter.mp ha3).2.2.symm
    have huniq_1 : ∀ y ∈ Q, G.Adj (c (j + 1)) y → y = a2 := by
      intro y hy hcy
      simp only [Q, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact absurd (hW_only (j + 1) y ha1 (j + 1) hcy.symm) (by fin_cases j <;> decide)
      · rfl
      · exact absurd (hW_only (j + 3) y ha3 (j + 1) hcy.symm) (by fin_cases j <;> decide)
      · exact absurd (hW_only (j + 4) y ha4 (j + 1) hcy.symm) (by fin_cases j <;> decide)
    have huniq_4 : ∀ y ∈ Q, G.Adj (c (j + 4)) y → y = a3 := by
      intro y hy hcy
      simp only [Q, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact absurd (hW_only (j + 1) y ha1 (j + 4) hcy.symm) (by fin_cases j <;> decide)
      · exact absurd (hW_only (j + 2) y ha2 (j + 4) hcy.symm) (by fin_cases j <;> decide)
      · rfl
      · exact absurd (hW_only (j + 4) y ha4 (j + 4) hcy.symm) (by fin_cases j <;> decide)
    have h7 := star_plus_two_leaves_bound z (c (j + 1)) (c (j + 4)) Q
      (hNz_ind.mono (by exact_mod_cast hQ_sub))
      (fun x hx => hNz_adj x (hQ_sub hx))
      (hi_ne (j + 1) (j + 4) (by fin_cases j <;> decide))
      (by simpa [add_assoc] using hnadj_three (j + 1))
      (hz_far _) (hz_far _) (hzc_ne _) (hzc_ne _)
      (fun h => hc_not_Nz _ (hQ_sub h)) (fun h => hc_not_Nz _ (hQ_sub h))
      ⟨a2, by simp [Q], ha2_adj1, huniq_1⟩
      ⟨a3, by simp [Q], ha3_adj4, huniq_4⟩
    rw [hQ_card] at h7
    omega

end

/-- The `κ ≥ 5` far-vertex case where every neighbor of the far vertex meets the five-cycle. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 5 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∀ u v : V, G.dist u v ≤ 3) →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2))) ∧
      ∃ z : V, (∀ i : Fin 5, ¬ G.Adj z (c i)) ∧
        ∀ w : V, G.Adj z w → ∃ i : Fin 5, G.Adj w (c i)) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The `κ ≥ 5` far-vertex case where some far vertex has a neighbor also non-adjacent to the five-cycle. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 5 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∀ u v : V, G.dist u v ≤ 3) →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2))) ∧
      ∃ z w : V, G.Adj z w ∧ (∀ i : Fin 5, ¬ G.Adj z (c i)) ∧
        (∀ i : Fin 5, ¬ G.Adj w (c i))) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro hall hfar2 V _ _ G hG hGc hk halpha ht hscatter hbi htri hdiam hc5
  obtain ⟨c, hinj, hadj, hnadj, hfar⟩ := hc5
  have hk5 := five_le_connectivity_of_H2 hG hk ht htri c hinj hadj hnadj hfar
  obtain ⟨z, hz⟩ := hfar
  by_cases hex : ∃ w : V, G.Adj z w ∧ ∀ i : Fin 5, ¬ G.Adj w (c i)
  · obtain ⟨w, hzw, hw⟩ := hex
    exact hfar2 G hG hGc hk5 halpha ht hscatter hbi htri hdiam ⟨c, hinj, hadj, hnadj, z, w, hzw, hz, hw⟩
  · push Not at hex
    exact hall G hG hGc hk5 halpha ht hscatter hbi htri hdiam ⟨c, hinj, hadj, hnadj, z, hz, hex⟩

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H2_R1
