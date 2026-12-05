import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1

/-!
Structural reduction for the triangle-free non-bipartite five-cycle case of WOWII #199.
We prove:
1. Every vertex has degree `κ` or `κ + 1`.
2. The graph has diameter at most `3`.
3. Around any five-cycle, the set of vertices adjacent to the cycle has size at most `5 * (κ - 1)`.
4. Connectivity `κ = 3` is impossible (so `4 ≤ κ`).
This splits the remaining `κ ≥ 4`, diameter `≤ 3` case into:
- `H1`: every vertex meets the five-cycle, giving `Fintype.card V ≤ 5 * (κ - 1)`;
- `H2`: some vertex has no neighbor on the five-cycle.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Every vertex has degree at least the vertex connectivity. -/
theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | tail _ he ih =>
        rename_i a b hab
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y, hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK

/-- In a triangle-free graph with `tree(G) - 2 ≤ κ(G)`, every vertex has degree at most `κ + 1`. -/
theorem neighbor_card_le_connectivity_add_one [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (v : V) :
    (G.neighborFinset v).card ≤ vertexConnectivity G + 1 := by
  have hind : (↑(G.neighborFinset v) : Set V).Pairwise (fun a b => ¬ G.Adj a b) := by
    intro x hx y hy hne
    exact isIndepSet_neighborSet_of_triangleFree G htri v
      ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v y).mp hy) hne
  have hstar := star_bound v (G.neighborFinset v) hind
    (fun x hx => (G.mem_neighborFinset v x).mp hx)
  omega

omit [Fintype V] [DecidableEq V] in
private theorem singleton_tree (v : V) : (G.induce ({v} : Set V)).IsTree := by
  let _ : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
  let _ : Subsingleton ↥({v} : Set V) := ⟨fun x y => Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem path4_isTree (a b c d : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (G.induce (↑({a, b, c, d} : Finset V) : Set V)).IsTree := by
  have t1 : (G.induce (↑({d} : Finset V) : Set V)).IsTree := by
    rw [coe_singleton]
    exact singleton_tree (G := G) d
  have t2 : (G.induce (↑({c, d} : Finset V) : Set V)).IsTree := by
    apply t1.induce_insert_of_unique_adj (by simp [hcd.ne]) (by simp) hcd
    intro y hy _
    simpa using hy
  have t3 : (G.induce (↑({b, c, d} : Finset V) : Set V)).IsTree := by
    apply t2.induce_insert_of_unique_adj (by simp [hbc.ne, hbd]) (by simp) hbc
    intro y hy hby
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · rfl
    · exact (hnbd hby).elim
  apply t3.induce_insert_of_unique_adj (by simp [hab.ne, hac, had]) (by simp) hab
  intro y hy hay
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · rfl
  · exact (hnac hay).elim
  · exact (hnad hay).elim

omit [DecidableEq V] in
/-- A connected triangle-free graph with `tree(G) - 2 ≤ κ(G)` has diameter at most 3. -/
theorem dist_le_three_of_triangleFree [DecidableRel G.Adj]
    (hG : G.Connected) (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (x w : V) : G.dist x w ≤ 3 := by
  classical
  by_contra! hgt
  have hdist_tri (a b c : V) : G.dist a c ≤ G.dist a b + G.dist b c := by
    obtain ⟨p1, hp1⟩ := (hG a b).exists_walk_length_eq_dist
    obtain ⟨p2, hp2⟩ := (hG b c).exists_walk_length_eq_dist
    calc G.dist a c ≤ (p1.append p2).length := G.dist_le _
      _ = G.dist a b + G.dist b c := by rw [Walk.length_append, hp1, hp2]
  obtain ⟨p, hp, hlen⟩ := (hG x w).exists_path_of_dist
  cases p with
  | nil => rw [G.dist_self] at hgt; omega
  | @cons _ u₁ _ hxu₁ p₁ =>
    cases p₁ with
    | nil => simp at hlen; omega
    | @cons _ u₂ _ hu₁u₂ p₂ =>
      cases p₂ with
      | nil => simp at hlen; omega
      | @cons _ u₃ _ hu₂u₃ p₃ =>
        cases p₃ with
        | nil => simp at hlen; omega
        | @cons _ w' _ hu₃w' p₄ =>
          have hstep : ∀ {a b : V} (q : G.Walk a b), G.dist a b ≤ q.length :=
            fun q => G.dist_le q
          have hd_x_u₁ : G.dist x u₁ = 1 := by
            have h1 : G.dist x u₁ ≤ 1 := by simpa using hstep (.cons hxu₁ .nil)
            have h2 : G.dist u₁ w ≤ p₄.length + 3 := by
              have := hstep (.cons hu₁u₂ (.cons hu₂u₃ (.cons hu₃w' p₄)))
              simpa [Walk.length_cons] using this
            have htri_d := hdist_tri x u₁ w
            simp only [Walk.length_cons] at hlen
            omega
          have hd_x_u₂ : G.dist x u₂ = 2 := by
            have h1 : G.dist x u₂ ≤ 2 := by simpa using hstep (.cons hxu₁ (.cons hu₁u₂ .nil))
            have h2 : G.dist u₂ w ≤ p₄.length + 2 := by
              have := hstep (.cons hu₂u₃ (.cons hu₃w' p₄))
              simpa [Walk.length_cons] using this
            have htri_d := hdist_tri x u₂ w
            simp only [Walk.length_cons] at hlen
            omega
          have hd_x_u₃ : G.dist x u₃ = 3 := by
            have h1 : G.dist x u₃ ≤ 3 := by
              simpa using hstep (.cons hxu₁ (.cons hu₁u₂ (.cons hu₂u₃ .nil)))
            have h2 : G.dist u₃ w ≤ p₄.length + 1 := by
              have := hstep (.cons hu₃w' p₄)
              simpa [Walk.length_cons] using this
            have htri_d := hdist_tri x u₃ w
            simp only [Walk.length_cons] at hlen
            omega
          have hd_x_w' : G.dist x w' = 4 := by
            have h1 : G.dist x w' ≤ 4 := by
              simpa using hstep (.cons hxu₁ (.cons hu₁u₂ (.cons hu₂u₃ (.cons hu₃w' .nil))))
            have h2 : G.dist w' w ≤ p₄.length := hstep p₄
            have htri_d := hdist_tri x w' w
            simp only [Walk.length_cons] at hlen
            omega
          have hdist_adj : ∀ {a b : V}, G.Adj a b → G.dist x b ≤ G.dist x a + 1 := by
            intro a b hab
            have h1 := hdist_tri x a b
            have h2 : G.dist a b ≤ 1 := by simpa using hstep (.cons hab .nil)
            omega
          let q : G.Walk x w' := .cons hxu₁ (.cons hu₁u₂ (.cons hu₂u₃ (.cons hu₃w' .nil)))
          have hqLen : q.length = G.dist x w' := by simp [q, hd_x_w']
          let B : Finset V := q.support.toFinset
          have hBtree : (G.induce (B : Set V)).IsTree :=
            q.induce_support_isTree_of_length_eq_dist hqLen
          have hBmem (y : V) : y ∈ B ↔ y = x ∨ y = u₁ ∨ y = u₂ ∨ y = u₃ ∨ y = w' := by
            simp [B, q]
          have hBcard : B.card = 5 := by
            have hnd : q.support.Nodup := by
              change [x, u₁, u₂, u₃, w'].Nodup
              have hne : ∀ {a b : V}, G.dist x a ≠ G.dist x b → a ≠ b :=
                fun h e => h (congrArg (G.dist x) e)
              have hd0 : G.dist x x = 0 := G.dist_self
              simp [hne (by omega : G.dist x x ≠ G.dist x u₁),
                hne (by omega : G.dist x x ≠ G.dist x u₂),
                hne (by omega : G.dist x x ≠ G.dist x u₃),
                hne (by omega : G.dist x x ≠ G.dist x w'),
                hne (by omega : G.dist x u₁ ≠ G.dist x u₂),
                hne (by omega : G.dist x u₁ ≠ G.dist x u₃),
                hne (by omega : G.dist x u₁ ≠ G.dist x w'),
                hne (by omega : G.dist x u₂ ≠ G.dist x u₃),
                hne (by omega : G.dist x u₂ ≠ G.dist x w'),
                hne (by omega : G.dist x u₃ ≠ G.dist x w')]
            rw [List.toFinset_card_of_nodup hnd]
            rfl
          let S : Finset V := G.neighborFinset x \ G.neighborFinset u₂
          let T : Finset V := G.neighborFinset w' \ G.neighborFinset u₂
          have hS_dist (s : V) (hs : s ∈ S) : G.dist x s = 1 := by
            have hxs : G.Adj x s := (G.mem_neighborFinset x s).mp (mem_sdiff.mp hs).1
            have h1 : G.dist x s ≤ 1 := by simpa using hstep (.cons hxs .nil)
            have h0 : G.dist x s ≠ 0 := by
              intro h0
              exact hxs.ne ((hG x s).dist_eq_zero_iff.mp h0)
            omega
          have hT_dist (t : V) (ht' : t ∈ T) : 3 ≤ G.dist x t := by
            have hwt : G.Adj w' t := (G.mem_neighborFinset w' t).mp (mem_sdiff.mp ht').1
            have := hdist_adj hwt.symm
            omega
          have hSB : Disjoint S B := by
            apply Finset.disjoint_left.mpr
            intro s hs hsb
            have hds := hS_dist s hs
            have hnsu₂ : ¬ G.Adj u₂ s := fun h => (mem_sdiff.mp hs).2 ((G.mem_neighborFinset u₂ s).mpr h)
            rcases (hBmem s).mp hsb with rfl | rfl | rfl | rfl | rfl
            · simp at hds
            · exact hnsu₂ hu₁u₂.symm
            · omega
            · omega
            · omega
          have hTB : Disjoint T B := by
            apply Finset.disjoint_left.mpr
            intro t ht' htb
            have hdt := hT_dist t ht'
            have hntu₂ : ¬ G.Adj u₂ t := fun h => (mem_sdiff.mp ht').2 ((G.mem_neighborFinset u₂ t).mpr h)
            have hwt : G.Adj w' t := (G.mem_neighborFinset w' t).mp (mem_sdiff.mp ht').1
            rcases (hBmem t).mp htb with rfl | rfl | rfl | rfl | rfl
            · simp at hdt
            · omega
            · omega
            · exact hntu₂ hu₂u₃
            · exact hwt.ne rfl
          have hSi : G.IsIndepSet (S : Set V) := by
            intro a ha b hb hne
            exact isIndepSet_neighborSet_of_triangleFree G htri x
              ((G.mem_neighborFinset x a).mp (mem_sdiff.mp ha).1)
              ((G.mem_neighborFinset x b).mp (mem_sdiff.mp hb).1) hne
          have hTi : G.IsIndepSet (T : Set V) := by
            intro a ha b hb hne
            exact isIndepSet_neighborSet_of_triangleFree G htri w'
              ((G.mem_neighborFinset w' a).mp (mem_sdiff.mp ha).1)
              ((G.mem_neighborFinset w' b).mp (mem_sdiff.mp hb).1) hne
          have hST (s : V) (hs : s ∈ S) (t : V) (ht' : t ∈ T) : s ≠ t ∧ ¬ G.Adj s t := by
            have hds := hS_dist s hs
            have hdt := hT_dist t ht'
            refine ⟨fun e => by subst e; omega, fun hst => ?_⟩
            have := hdist_adj hst
            omega
          have hSu (s : V) (hs : s ∈ S) (y : V) (hy : y ∈ B) (hsy : G.Adj s y) : y = x := by
            have hds := hS_dist s hs
            have hxs : G.Adj x s := (G.mem_neighborFinset x s).mp (mem_sdiff.mp hs).1
            have hnsu₂ : ¬ G.Adj u₂ s := fun h => (mem_sdiff.mp hs).2 ((G.mem_neighborFinset u₂ s).mpr h)
            rcases (hBmem y).mp hy with rfl | rfl | rfl | rfl | rfl
            · rfl
            · exact (isIndepSet_neighborSet_of_triangleFree G htri x hxs hxu₁ hsy.ne hsy).elim
            · exact (hnsu₂ hsy.symm).elim
            · have := hdist_adj hsy; omega
            · have := hdist_adj hsy; omega
          have hTv (t : V) (ht' : t ∈ T) (y : V) (hy : y ∈ B) (hty : G.Adj t y) : y = w' := by
            have hdt := hT_dist t ht'
            have hwt : G.Adj w' t := (G.mem_neighborFinset w' t).mp (mem_sdiff.mp ht').1
            have hntu₂ : ¬ G.Adj u₂ t := fun h => (mem_sdiff.mp ht').2 ((G.mem_neighborFinset u₂ t).mpr h)
            rcases (hBmem y).mp hy with rfl | rfl | rfl | rfl | rfl
            · have h1 := hdist_adj hty.symm; rw [G.dist_self] at h1; omega
            · have := hdist_adj hty.symm; omega
            · exact (hntu₂ hty.symm).elim
            · exact (isIndepSet_neighborSet_of_triangleFree G htri w' hwt hu₃w'.symm hty.ne hty).elim
            · rfl
          have htree := leaf_sets_on_induced_tree B S T x w' hBtree
            ((hBmem x).mpr (Or.inl rfl)) ((hBmem w').mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
            hSB hTB hSi hTi hST
            (fun s hs => ((G.mem_neighborFinset x s).mp (mem_sdiff.mp hs).1).symm)
            (fun t ht' => ((G.mem_neighborFinset w' t).mp (mem_sdiff.mp ht').1).symm)
            hSu hTv
          have hdisI : Disjoint (G.neighborFinset x ∩ G.neighborFinset u₂)
              (G.neighborFinset w' ∩ G.neighborFinset u₂) := by
            apply Finset.disjoint_left.mpr
            intro z hzx hzw
            have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp (mem_inter.mp hzx).1
            have hwz : G.Adj w' z := (G.mem_neighborFinset w' z).mp (mem_inter.mp hzw).1
            have h1 := hdist_adj hxz
            have h2 := hdist_adj hwz.symm
            simp at h1
            omega
          have hsub : (G.neighborFinset x ∩ G.neighborFinset u₂) ∪
              (G.neighborFinset w' ∩ G.neighborFinset u₂) ⊆ G.neighborFinset u₂ :=
            union_subset inter_subset_right inter_subset_right
          have hsumI := card_le_card hsub
          rw [card_union_of_disjoint hdisI] at hsumI
          have hdu₂ := neighbor_card_le_connectivity_add_one htri ht u₂
          have hdx := connectivity_le_neighbor_card (G := G) x
          have hdw' := connectivity_le_neighbor_card (G := G) w'
          have hSx := card_sdiff_add_card_inter (G.neighborFinset x) (G.neighborFinset u₂)
          have hTw' := card_sdiff_add_card_inter (G.neighborFinset w') (G.neighborFinset u₂)
          change S.card + (G.neighborFinset x ∩ G.neighborFinset u₂).card = _ at hSx
          change T.card + (G.neighborFinset w' ∩ G.neighborFinset u₂).card = _ at hTw'
          omega

omit [Fintype V] [DecidableEq V] in
/-- Extract an injective `Fin 5 → V` indexing an induced five-cycle from a 5-cycle walk. -/
theorem induced_five_cycle_of_walk (htri : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    ∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2))) := by
  obtain ⟨v0, p, hp, hlen⟩ := h5
  cases p with
  | nil => simp at hlen
  | @cons _ v1 _ h01 p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ v2 _ h12 p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ v3 _ h23 p3 =>
        cases p3 with
        | nil => simp at hlen
        | @cons _ v4 _ h34 p4 =>
          cases p4 with
          | nil => simp at hlen
          | @cons _ v5 _ h45 p5 =>
            cases p5 with
            | cons _ _ => simp at hlen
            | nil =>
              have hnd : [v1, v2, v3, v4, v0].Nodup := hp.support_nodup
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
              let c : Fin 5 → V := ![v0, v1, v2, v3, v4]
              have hinj : Function.Injective c := by
                intro i j hij
                fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢
                all_goals (first | exact (hnd.1.2.2.2 hij.symm).elim
                                 | exact (hnd.2.1.2.2 hij.symm).elim
                                 | exact (hnd.2.2.1.2 hij.symm).elim
                                 | exact (hnd.2.2.2.1 hij.symm).elim
                                 | exact (hnd.1.1 hij).elim
                                 | exact (hnd.1.2.1 hij).elim
                                 | exact (hnd.1.2.2.1 hij).elim
                                 | exact (hnd.1.2.2.2 hij).elim
                                 | exact (hnd.2.1.1 hij).elim
                                 | exact (hnd.2.1.2.1 hij).elim
                                 | exact (hnd.2.1.2.2 hij).elim
                                 | exact (hnd.2.2.1.1 hij).elim
                                 | exact (hnd.2.2.1.2 hij).elim
                                 | exact (hnd.2.2.2.1 hij).elim
                                 | exact (hnd.1.1 hij.symm).elim
                                 | exact (hnd.1.2.1 hij.symm).elim
                                 | exact (hnd.1.2.2.1 hij.symm).elim
                                 | exact (hnd.2.1.1 hij.symm).elim
                                 | exact (hnd.2.1.2.1 hij.symm).elim
                                 | exact (hnd.2.2.1.1 hij.symm).elim)
              have hadj : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)) := by
                intro i
                fin_cases i
                · exact h01
                · exact h12
                · exact h23
                · exact h34
                · exact h45
              have hnadj : ∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2)) := by
                intro i h
                have h1 := hadj i
                have h2 := hadj (i + 1)
                have hne : c i ≠ c (i + 2) := fun e => by
                  have := hinj e
                  fin_cases i <;> simp at this
                exact isIndepSet_neighborSet_of_triangleFree G htri (c (i + 1))
                  h1.symm (by simpa [add_assoc] using h2) hne h
              exact ⟨c, hinj, hadj, hnadj⟩

/-- Around an induced five-cycle, the vertices with at least one neighbor on the cycle
have cardinality at most `5 * (κ - 1)`. -/
theorem five_cycle_near_card_le [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (c : Fin 5 → V) (hinj : Function.Injective c)
    (hadj : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)))
    (hnadj : ∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2))) :
    (univ.filter fun x : V => ∃ i : Fin 5, G.Adj x (c i)).card ≤
      5 * (vertexConnectivity G - 1) := by
  classical
  let W (i : Fin 5) : Finset V := univ.filter (fun x => G.Adj x (c (i - 1)) ∧ G.Adj x (c (i + 1)))
  let U (i : Fin 5) : Finset V := univ.filter (fun x =>
    G.Adj x (c i) ∧ ¬ G.Adj x (c (i + 2)) ∧ ¬ G.Adj x (c (i - 2)))
  have hpair (i : Fin 5) : (W i).card + (U (i + 1)).card ≤ vertexConnectivity G - 1 := by
    let B : Finset V := {c i, c (i + 1), c (i + 2), c (i + 3)}
    have hi_ne (a b : Fin 5) (h : a ≠ b) : c a ≠ c b := fun e => h (hinj e)
    have h12 : G.Adj (c (i + 1)) (c (i + 2)) := by
      simpa [add_assoc] using hadj (i + 1)
    have h23 : G.Adj (c (i + 2)) (c (i + 3)) := by
      simpa [add_assoc] using hadj (i + 2)
    have h03 : ¬ G.Adj (c i) (c (i + 3)) := by
      have := hnadj (i + 3)
      have h5 : (i + 3) + 2 = i := by fin_cases i <;> decide
      rw [h5] at this
      exact fun h => this h.symm
    have h13 : ¬ G.Adj (c (i + 1)) (c (i + 3)) := by
      simpa [add_assoc] using hnadj (i + 1)
    have hBtree : (G.induce (B : Set V)).IsTree :=
      path4_isTree (c i) (c (i + 1)) (c (i + 2)) (c (i + 3))
        (hadj i) h12 h23 (hnadj i) h03 h13
        (hi_ne i (i + 2) (by fin_cases i <;> decide))
        (hi_ne i (i + 3) (by fin_cases i <;> decide))
        (hi_ne (i + 1) (i + 3) (by fin_cases i <;> decide))
    have hBcard : B.card = 4 := by
      dsimp [B]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hi_ne (i + 2) (i + 3) (by fin_cases i <;> decide)]
      · simp [hi_ne (i + 1) (i + 2) (by fin_cases i <;> decide),
              hi_ne (i + 1) (i + 3) (by fin_cases i <;> decide)]
      · simp [hi_ne i (i + 1) (by fin_cases i <;> decide),
              hi_ne i (i + 2) (by fin_cases i <;> decide),
              hi_ne i (i + 3) (by fin_cases i <;> decide)]
    let S : Finset V := (W i).erase (c i) ∪ U (i + 1)
    have hSadj1 (x : V) (hx : x ∈ S) : G.Adj x (c (i + 1)) := by
      rcases mem_union.mp hx with hx | hx
      · exact (mem_filter.mp (mem_of_mem_erase hx)).2.2
      · exact (mem_filter.mp hx).2.1
    have hSnadj3 (x : V) (hx : x ∈ S) : ¬ G.Adj x (c (i + 3)) := by
      rcases mem_union.mp hx with hx | hx
      · have hxm1 : G.Adj x (c (i - 1)) := (mem_filter.mp (mem_of_mem_erase hx)).2.1
        have h3m1 : G.Adj (c (i + 3)) (c (i - 1)) := by
          have : (i + 3) + 1 = i - 1 := by fin_cases i <;> decide
          simpa [this] using hadj (i + 3)
        intro hx3
        exact isIndepSet_neighborSet_of_triangleFree G htri x hx3 hxm1 h3m1.ne h3m1
      · have := (mem_filter.mp hx).2.2.1
        have h3 : (i + 1) + 2 = i + 3 := by fin_cases i <;> decide
        rwa [h3] at this
    have hSB : Disjoint S B := by
      apply Finset.disjoint_left.mpr
      intro x hx hxb
      have hxa1 := hSadj1 x hx
      have hxn3 := hSnadj3 x hx
      simp only [B, mem_insert, mem_singleton] at hxb
      rcases hxb with rfl | rfl | rfl | rfl
      · rcases mem_union.mp hx with hx | hx
        · exact (mem_erase.mp hx).1 rfl
        · have hsub : (i + 1) - 2 = i - 1 := by fin_cases i <;> decide
          have := (mem_filter.mp hx).2.2.2
          rw [hsub] at this
          have hcm : G.Adj (c i) (c (i - 1)) := by
            have : (i - 1) + 1 = i := by fin_cases i <;> decide
            simpa [this] using (hadj (i - 1)).symm
          exact this hcm
      · exact hxa1.ne rfl
      · rcases mem_union.mp hx with hx | hx
        · have hcm : G.Adj (c (i + 2)) (c (i - 1)) := (mem_filter.mp (mem_of_mem_erase hx)).2.1
          have hsub : (i + 2) + 2 = i - 1 := by fin_cases i <;> decide
          have := hnadj (i + 2)
          rw [hsub] at this
          exact this hcm
        · have := (mem_filter.mp hx).2.2.1
          have h3 : (i + 1) + 2 = i + 3 := by fin_cases i <;> decide
          rw [h3] at this
          exact this h23
      · exact h13 hxa1.symm
    have hSi : G.IsIndepSet (S : Set V) := by
      intro x hx y hy hne
      exact isIndepSet_neighborSet_of_triangleFree G htri (c (i + 1))
        (hSadj1 x hx).symm (hSadj1 y hy).symm hne
    have hSu (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ B) (hxy : G.Adj x y) : y = c (i + 1) := by
      have hxa1 := hSadj1 x hx
      have hxn3 := hSnadj3 x hx
      simp only [B, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact (isIndepSet_neighborSet_of_triangleFree G htri (c (i + 1))
          hxa1.symm (hadj i).symm hxy.ne hxy).elim
      · rfl
      · exact (isIndepSet_neighborSet_of_triangleFree G htri (c (i + 1))
          hxa1.symm h12 hxy.ne hxy).elim
      · exact (hxn3 hxy).elim
    have htree := leaf_sets_on_induced_tree B S ∅ (c (i + 1)) (c (i + 1)) hBtree
      (by simp [B]) (by simp [B]) hSB (Finset.disjoint_empty_left B)
      hSi (by simp) (by simp) hSadj1 (by simp) hSu (by simp)
    have hdisWU : Disjoint ((W i).erase (c i)) (U (i + 1)) := by
      apply Finset.disjoint_left.mpr
      intro x hxw hxu
      have hxm1 : G.Adj x (c (i - 1)) := (mem_filter.mp (mem_of_mem_erase hxw)).2.1
      have hsub : (i + 1) - 2 = i - 1 := by fin_cases i <;> decide
      have := (mem_filter.mp hxu).2.2.2
      rw [hsub] at this
      exact this hxm1
    have hciW : c i ∈ W i := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, hadj i⟩
      have : (i - 1) + 1 = i := by fin_cases i <;> decide
      simpa [this] using (hadj (i - 1)).symm
    have hScard : S.card = (W i).card - 1 + (U (i + 1)).card := by
      dsimp [S]
      rw [card_union_of_disjoint hdisWU, card_erase_of_mem hciW]
    have hWpos : 1 ≤ (W i).card := card_pos.mpr ⟨c i, hciW⟩
    simp only [card_empty, add_zero, hBcard, hScard] at htree
    omega
  have hcover : (univ.filter fun x : V => ∃ i : Fin 5, G.Adj x (c i)) ⊆
      univ.biUnion (fun i : Fin 5 => W i ∪ U (i + 1)) := by
    intro x hx
    obtain ⟨k, hxk⟩ := (mem_filter.mp hx).2
    by_cases hkp2 : G.Adj x (c (k + 2))
    · refine mem_biUnion.mpr ⟨k + 1, mem_univ _, mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩))⟩
      · have : (k + 1) - 1 = k := by fin_cases k <;> decide
        simpa [this] using hxk
      · have : (k + 1) + 1 = k + 2 := by fin_cases k <;> decide
        simpa [this] using hkp2
    · by_cases hkm2 : G.Adj x (c (k - 2))
      · refine mem_biUnion.mpr ⟨k - 1, mem_univ _, mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩))⟩
        · have : (k - 1) - 1 = k - 2 := by fin_cases k <;> decide
          simpa [this] using hkm2
        · have : (k - 1) + 1 = k := by fin_cases k <;> decide
          simpa [this] using hxk
      · refine mem_biUnion.mpr ⟨k - 1, mem_univ _, mem_union.mpr (Or.inr ?_)⟩
        have hkk : (k - 1) + 1 = k := by fin_cases k <;> decide
        rw [hkk]
        exact mem_filter.mpr ⟨mem_univ _, hxk, hkp2, hkm2⟩
  calc
    (univ.filter fun x : V => ∃ i : Fin 5, G.Adj x (c i)).card
      ≤ (univ.biUnion (fun i : Fin 5 => W i ∪ U (i + 1))).card := card_le_card hcover
    _ ≤ ∑ i : Fin 5, (W i ∪ U (i + 1)).card := card_biUnion_le
    _ ≤ ∑ i : Fin 5, ((W i).card + (U (i + 1)).card) :=
      sum_le_sum (fun i _ => card_union_le _ _)
    _ ≤ ∑ _i : Fin 5, (vertexConnectivity G - 1) :=
      sum_le_sum (fun i _ => hpair i)
    _ = 5 * (vertexConnectivity G - 1) := by simp

/-- At connectivity `κ = 3`, every vertex has a neighbor on any induced five-cycle. -/
theorem all_meet_five_cycle_of_kappa_three [DecidableRel G.Adj]
    (hG : G.Connected) (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G ≤ 5)
    (c : Fin 5 → V) (hinj : Function.Injective c)
    (hadj : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)))
    (hnadj : ∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2))) :
    ∀ z : V, ∃ i : Fin 5, G.Adj z (c i) := by
  classical
  by_contra! hex
  let near : Finset V := univ.filter (fun x : V => ∃ i : Fin 5, G.Adj x (c i))
  have hne : near.Nonempty := ⟨c 0, mem_filter.mpr ⟨mem_univ _, 1, hadj 0⟩⟩
  have hnu : near ≠ univ := by
    obtain ⟨z, hz⟩ := hex
    intro he
    have : z ∈ near := he ▸ mem_univ z
    obtain ⟨i, hi⟩ := (mem_filter.mp this).2
    exact hz i hi
  obtain ⟨z, hz, x, hx, hzx⟩ := hG.exists_adj_finset_compl hne hnu
  have hz_far : ∀ i : Fin 5, ¬ G.Adj z (c i) := fun i hi =>
    hz (mem_filter.mpr ⟨mem_univ _, i, hi⟩)
  obtain ⟨k, hxk⟩ := (mem_filter.mp hx).2
  have hi_ne (a b : Fin 5) (h : a ≠ b) : c a ≠ c b := fun e => h (hinj e)
  have hzc_ne (i : Fin 5) : z ≠ c i := fun e => hz_far (i + 1) (e ▸ hadj i)
  have h12 (i : Fin 5) : G.Adj (c (i + 1)) (c (i + 2)) := by
    simpa [add_assoc] using hadj (i + 1)
  have h23 (i : Fin 5) : G.Adj (c (i + 2)) (c (i + 3)) := by
    simpa [add_assoc] using hadj (i + 2)
  have h03 (i : Fin 5) : ¬ G.Adj (c i) (c (i + 3)) := by
    have := hnadj (i + 3)
    have h5 : (i + 3) + 2 = i := by fin_cases i <;> decide
    rw [h5] at this
    exact fun h => this h.symm
  have h13 (i : Fin 5) : ¬ G.Adj (c (i + 1)) (c (i + 3)) := by
    simpa [add_assoc] using hnadj (i + 1)
  have hfour (i : Fin 5) : (G.induce (↑({c i, c (i + 1), c (i + 2), c (i + 3)} : Finset V) : Set V)).IsTree :=
    path4_isTree (c i) (c (i + 1)) (c (i + 2)) (c (i + 3))
      (hadj i) (h12 i) (h23 i) (hnadj i) (h03 i) (h13 i)
      (hi_ne i (i + 2) (by fin_cases i <;> decide))
      (hi_ne i (i + 3) (by fin_cases i <;> decide))
      (hi_ne (i + 1) (i + 3) (by fin_cases i <;> decide))
  have hcard4 (i : Fin 5) : ({c i, c (i + 1), c (i + 2), c (i + 3)} : Finset V).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hi_ne (i + 2) (i + 3) (by fin_cases i <;> decide)]
    · simp [hi_ne (i + 1) (i + 2) (by fin_cases i <;> decide),
            hi_ne (i + 1) (i + 3) (by fin_cases i <;> decide)]
    · simp [hi_ne i (i + 1) (by fin_cases i <;> decide),
            hi_ne i (i + 2) (by fin_cases i <;> decide),
            hi_ne i (i + 3) (by fin_cases i <;> decide)]
  have hkill (i : Fin 5) (a : V) (haB : a ∈ ({c i, c (i + 1), c (i + 2), c (i + 3)} : Finset V))
      (hxB : x ∉ ({c i, c (i + 1), c (i + 2), c (i + 3)} : Finset V))
      (hxa : G.Adj x a)
      (huniq : ∀ y ∈ ({c i, c (i + 1), c (i + 2), c (i + 3)} : Finset V), G.Adj x y → y = a) :
      False := by
    let B : Finset V := {c i, c (i + 1), c (i + 2), c (i + 3)}
    have t5 : (G.induce (↑(insert x B) : Set V)).IsTree :=
      (hfour i).induce_insert_of_unique_adj hxB haB hxa huniq
    have hzB : z ∉ insert x B := by
      simp only [B, mem_insert, mem_singleton, not_or]
      exact ⟨hzx.ne, hzc_ne _, hzc_ne _, hzc_ne _, hzc_ne _⟩
    have t6 : (G.induce (↑(insert z (insert x B)) : Set V)).IsTree := by
      apply t5.induce_insert_of_unique_adj hzB (mem_insert_self x B) hzx
      intro y hy hzy
      simp only [B, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact (hz_far _ hzy).elim
      · exact (hz_far _ hzy).elim
      · exact (hz_far _ hzy).elim
      · exact (hz_far _ hzy).elim
    have hle := card_le_largestInducedTreeSize t6
    rw [card_insert_of_notMem hzB, card_insert_of_notMem hxB, hcard4 i] at hle
    omega
  have hxc_ne (i : Fin 5) : x ≠ c i := fun e => hz_far i (e ▸ hzx)
  have hnx_adj (a b : Fin 5) (hxa : G.Adj x (c a)) (hab : G.Adj (c a) (c b)) : ¬ G.Adj x (c b) :=
    fun hxb => isIndepSet_neighborSet_of_triangleFree G htri x hxa hxb hab.ne hab
  by_cases hkp2 : G.Adj x (c (k + 2))
  · -- x is adjacent to c k and c (k + 2); use B = {c (k+1), c (k+2), c (k+3), c (k+4)} with a = c (k+2)
    have hkn3 : ¬ G.Adj x (c (k + 3)) := hnx_adj (k + 2) (k + 3) hkp2 (by simpa [add_assoc] using hadj (k + 2))
    have hkn4 : ¬ G.Adj x (c (k + 4)) := by
      have h4k : G.Adj (c k) (c (k + 4)) := by
        have : (k + 4) + 1 = k := by fin_cases k <;> decide
        simpa [this] using (hadj (k + 4)).symm
      exact hnx_adj k (k + 4) hxk h4k
    have hkn1 : ¬ G.Adj x (c (k + 1)) := hnx_adj k (k + 1) hxk (hadj k)
    refine hkill (k + 1) (c (k + 2)) ?_ ?_ hkp2 ?_
    · have : (k + 1) + 1 = k + 2 := by fin_cases k <;> decide
      simp [this]
    · simp [hxc_ne]
    · intro y hy hxy
      have h2 : (k + 1) + 1 = k + 2 := by fin_cases k <;> decide
      have h3 : (k + 1) + 2 = k + 3 := by fin_cases k <;> decide
      have h4 : (k + 1) + 3 = k + 4 := by fin_cases k <;> decide
      simp only [h2, h3, h4, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact (hkn1 hxy).elim
      · rfl
      · exact (hkn3 hxy).elim
      · exact (hkn4 hxy).elim
  · by_cases hkm2 : G.Adj x (c (k + 3))
    · -- x is adjacent to c k and c (k + 3); use B = {c (k+4), c k, c (k+1), c (k+2)} with a = c k
      have hkn1 : ¬ G.Adj x (c (k + 1)) := hnx_adj k (k + 1) hxk (hadj k)
      have hkn4 : ¬ G.Adj x (c (k + 4)) := by
        have h4k : G.Adj (c k) (c (k + 4)) := by
          have : (k + 4) + 1 = k := by fin_cases k <;> decide
          simpa [this] using (hadj (k + 4)).symm
        exact hnx_adj k (k + 4) hxk h4k
      refine hkill (k + 4) (c k) ?_ ?_ hxk ?_
      · have : (k + 4) + 1 = k := by fin_cases k <;> decide
        simp [this]
      · simp [hxc_ne]
      · intro y hy hxy
        have h1 : (k + 4) + 1 = k := by fin_cases k <;> decide
        have h2 : (k + 4) + 2 = k + 1 := by fin_cases k <;> decide
        have h3 : (k + 4) + 3 = k + 2 := by fin_cases k <;> decide
        simp only [h1, h2, h3, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact (hkn4 hxy).elim
        · rfl
        · exact (hkn1 hxy).elim
        · exact (hkp2 hxy).elim
    · -- x is adjacent ONLY to c k on c; use B = {c k, c (k+1), c (k+2), c (k+3)} with a = c k
      have hkn1 : ¬ G.Adj x (c (k + 1)) := hnx_adj k (k + 1) hxk (hadj k)
      refine hkill k (c k) (by simp) (by simp [hxc_ne]) hxk ?_
      intro y hy hxy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · rfl
      · exact (hkn1 hxy).elim
      · exact (hkp2 hxy).elim
      · exact (hkm2 hxy).elim

/-- Connectivity `κ = 3` is impossible under the hypotheses of H1. -/
theorem four_le_connectivity_of_H1 [DecidableRel G.Adj]
    (hG : G.Connected) (hk : 3 ≤ vertexConnectivity G)
    (halpha : vertexConnectivity G + 2 ≤ G.indepNum)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hbi : ¬ G.IsBipartite) (htri : G.CliqueFree 3)
    (h5 : ∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) :
    4 ≤ vertexConnectivity G := by
  classical
  by_contra! hlt
  have hk3 : vertexConnectivity G = 3 := by omega
  have ht5 : largestInducedTreeSize G ≤ 5 := by omega
  obtain ⟨c, hinj, hadj, hnadj⟩ := induced_five_cycle_of_walk htri h5
  have hall := all_meet_five_cycle_of_kappa_three hG htri ht5 c hinj hadj hnadj
  have hnear := five_cycle_near_card_le htri ht c hinj hadj hnadj
  have hcardV : Fintype.card V ≤ 10 := by
    have huniv : univ.filter (fun x : V => ∃ i : Fin 5, G.Adj x (c i)) = univ := by
      ext x; simp [hall x]
    rw [huniv, card_univ, hk3] at hnear
    simpa using hnear
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hIcard : 5 ≤ I.card := by rw [hI.card_eq]; omega
  let U : Finset V := Iᶜ
  have hUcard : U.card ≤ 5 := by
    dsimp [U]
    rw [card_compl]
    omega
  have hUedge : ∃ u ∈ U, ∃ v ∈ U, G.Adj u v := by
    by_contra! hUind
    have hbip : G.IsBipartiteWith (I : Set V) (U : Set V) := by
      refine ⟨Set.disjoint_left.mpr (fun x hxI hxU => (mem_compl.mp hxU) hxI), ?_⟩
      intro x y hxy
      by_cases hx : x ∈ I
      · refine Or.inl ⟨hx, ?_⟩
        by_contra hy
        have hyI : y ∈ I := by simpa [U] using hy
        exact hI.isIndepSet hx hyI hxy.ne hxy
      · have hxU : x ∈ U := by simpa [U] using hx
        refine Or.inr ⟨hxU, ?_⟩
        by_contra hy
        have hyU : y ∈ U := by simpa [U] using hy
        exact hUind x hxU y hyU hxy
    exact hbi hbip.isBipartite
  obtain ⟨u, huU, v, hvU, huv⟩ := hUedge
  let S : Finset V := G.neighborFinset u ∩ I
  let T : Finset V := G.neighborFinset v ∩ I
  have hST_le : S.card + T.card ≤ 3 := by
    have hSi : G.IsIndepSet (S : Set V) :=
      hI.isIndepSet.mono (by simp [S, Set.inter_subset_right])
    have hTi : G.IsIndepSet (T : Set V) :=
      hI.isIndepSet.mono (by simp [T, Set.inter_subset_right])
    have hST : ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ G.Adj x y := by
      intro x hx y hy
      have hxI : x ∈ I := (mem_inter.mp hx).2
      have hyI : y ∈ I := (mem_inter.mp hy).2
      have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp hx).1
      have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (mem_inter.mp hy).1
      have hne : x ≠ y := by
        intro e
        subst e
        exact isIndepSet_neighborSet_of_triangleFree G htri x hux.symm hvy.symm huv.ne huv
      exact ⟨hne, hI.isIndepSet hxI hyI hne⟩
    have hs : ∀ x ∈ S, G.Adj u x ∧ ¬ G.Adj v x := by
      intro x hx
      have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_inter.mp hx).1
      exact ⟨hux, fun hvx => isIndepSet_neighborSet_of_triangleFree G htri u huv hux hvx.ne hvx⟩
    have ht' : ∀ y ∈ T, G.Adj v y ∧ ¬ G.Adj u y := by
      intro y hy
      have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (mem_inter.mp hy).1
      exact ⟨hvy, fun huy => isIndepSet_neighborSet_of_triangleFree G htri v huv.symm hvy huy.ne huy⟩
    have hSv : v ∉ S := fun h => (mem_compl.mp hvU) (mem_inter.mp h).2
    have hTu : u ∉ T := fun h => (mem_compl.mp huU) (mem_inter.mp h).2
    have hds := double_star_bound u v huv S T hSi hTi hST hs ht' hSv hTu
    omega
  have hdouble : (∑ x ∈ I, (G.neighborFinset x).card) =
      ∑ w ∈ U, (G.neighborFinset w ∩ I).card := by
    have hL : (∑ x ∈ I, (G.neighborFinset x).card) =
        ∑ x ∈ I, ∑ w ∈ U, if G.Adj x w then 1 else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [sum_boole]
      congr 1
      ext w
      simp only [mem_filter, G.mem_neighborFinset]
      constructor
      · intro hxw
        refine ⟨mem_compl.mpr ?_, hxw⟩
        intro hwI
        exact hI.isIndepSet hx hwI hxw.ne hxw
      · exact fun h => h.2
    have hR : (∑ w ∈ U, (G.neighborFinset w ∩ I).card) =
        ∑ w ∈ U, ∑ x ∈ I, if G.Adj x w then 1 else 0 := by
      apply sum_congr rfl
      intro w _
      rw [sum_boole]
      congr 1
      ext x
      simp only [mem_inter, mem_filter, G.mem_neighborFinset]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
    rw [hL, hR, sum_comm]
  have hsum_lo : 15 ≤ ∑ w ∈ U, (G.neighborFinset w ∩ I).card := by
    rw [← hdouble]
    calc
      15 ≤ 3 * I.card := by omega
      _ = ∑ _x ∈ I, 3 := by simp [mul_comm]
      _ ≤ ∑ x ∈ I, (G.neighborFinset x).card := sum_le_sum fun x _ => by
        have := connectivity_le_neighbor_card (G := G) x
        omega
  let R : Finset V := (U.erase u).erase v
  have hvU' : v ∈ U.erase u := mem_erase.mpr ⟨huv.ne.symm, hvU⟩
  have hsplit : ∑ w ∈ U, (G.neighborFinset w ∩ I).card =
      S.card + T.card + ∑ w ∈ R, (G.neighborFinset w ∩ I).card := by
    have h1 := sum_erase_add (s := U) (fun w => (G.neighborFinset w ∩ I).card) huU
    have h2 := sum_erase_add (s := U.erase u) (fun w => (G.neighborFinset w ∩ I).card) hvU'
    dsimp [S, T, R]
    omega
  have hRcard : R.card ≤ 3 := by
    dsimp [R]
    rw [card_erase_of_mem hvU', card_erase_of_mem huU]
    omega
  have hdeg4 (w : V) : (G.neighborFinset w).card ≤ 4 := by
    have := neighbor_card_le_connectivity_add_one htri ht w
    omega
  have hRterm (w : V) : (G.neighborFinset w ∩ I).card ≤ 4 :=
    (card_le_card inter_subset_left).trans (hdeg4 w)
  have hRall (w : V) (hw : w ∈ R) : (G.neighborFinset w ∩ I).card = 4 := by
    by_contra hne
    have hlt' : (G.neighborFinset w ∩ I).card ≤ 3 := by have := hRterm w; omega
    have hsumR : (∑ y ∈ R, (G.neighborFinset y ∩ I).card) ≤ 4 * R.card - 1 := by
      have h1 := sum_erase_add (s := R) (fun y => (G.neighborFinset y ∩ I).card) hw
      have h2 : ∑ y ∈ R.erase w, (G.neighborFinset y ∩ I).card ≤ ∑ _y ∈ R.erase w, 4 :=
        sum_le_sum (fun y _ => hRterm y)
      simp only [sum_const, smul_eq_mul, card_erase_of_mem hw] at h2
      have hRpos : 1 ≤ R.card := card_pos.mpr ⟨w, hw⟩
      omega
    omega
  have hRnoU (w : V) (hw : w ∈ R) : G.neighborFinset w ⊆ I := by
    have hsub : G.neighborFinset w ∩ I ⊆ G.neighborFinset w := inter_subset_left
    have heq : G.neighborFinset w ∩ I = G.neighborFinset w :=
      eq_of_subset_of_card_le hsub (by rw [hRall w hw]; exact hdeg4 w)
    rw [← heq]
    exact inter_subset_right
  have huSub : G.neighborFinset u ⊆ insert v S := by
    intro y hy
    have huy : G.Adj u y := (G.mem_neighborFinset u y).mp hy
    by_cases hyI : y ∈ I
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hyI⟩)
    · by_cases hyv : y = v
      · simp [hyv]
      · have hyR : y ∈ R := by
          refine mem_erase.mpr ⟨hyv, mem_erase.mpr ⟨huy.ne.symm, mem_compl.mpr hyI⟩⟩
        have huI : u ∈ I := hRnoU y hyR ((G.mem_neighborFinset y u).mpr huy.symm)
        exact (mem_compl.mp huU huI).elim
  have hvSub : G.neighborFinset v ⊆ insert u T := by
    intro y hy
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
    by_cases hyI : y ∈ I
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hy, hyI⟩)
    · by_cases hyu : y = u
      · simp [hyu]
      · have hyR : y ∈ R := by
          refine mem_erase.mpr ⟨hvy.ne.symm, mem_erase.mpr ⟨hyu, mem_compl.mpr hyI⟩⟩
        have hvI : v ∈ I := hRnoU y hyR ((G.mem_neighborFinset y v).mpr hvy.symm)
        exact (mem_compl.mp hvU hvI).elim
  have huCard := (card_le_card huSub).trans (card_insert_le v S)
  have hvCard := (card_le_card hvSub).trans (card_insert_le u T)
  have hdu := connectivity_le_neighbor_card (G := G) u
  have hdv := connectivity_le_neighbor_card (G := G) v
  omega

end

/-- The compact case (`κ ≥ 4`, diameter `≤ 3`, and `|V| ≤ 5(κ - 1)`). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 4 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∀ u v : V, G.dist u v ≤ 3) →
    Fintype.card V ≤ 5 * (vertexConnectivity G - 1) →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2)))) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The far-vertex case (`κ ≥ 4`, diameter `≤ 3`, with an induced five-cycle and a vertex non-adjacent to it). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 4 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∀ u v : V, G.dist u v ≤ 3) →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2))) ∧
      ∃ z : V, ∀ i : Fin 5, ¬ G.Adj z (c i)) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1.H1 := by
  classical
  intro hcompact hfar V _ _ G hG hGc hk halpha ht hscatter hbi htri h5
  have hk4 := four_le_connectivity_of_H1 hG hk halpha ht hbi htri h5
  have hdiam : ∀ u v : V, G.dist u v ≤ 3 := dist_le_three_of_triangleFree hG htri ht
  obtain ⟨c, hinj, hadj, hnadj⟩ := induced_five_cycle_of_walk htri h5
  by_cases hfar_ex : ∃ z : V, ∀ i : Fin 5, ¬ G.Adj z (c i)
  · exact hfar G hG hGc hk4 halpha ht hscatter hbi htri hdiam ⟨c, hinj, hadj, hnadj, hfar_ex⟩
  · push Not at hfar_ex
    have hnear := five_cycle_near_card_le htri ht c hinj hadj hnadj
    have huniv : univ.filter (fun x : V => ∃ i : Fin 5, G.Adj x (c i)) = univ := by
      ext x; simp [hfar_ex x]
    rw [huniv, card_univ] at hnear
    exact hcompact G hG hGc hk4 halpha ht hscatter hbi htri hdiam hnear ⟨c, hinj, hadj, hnadj⟩

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1
