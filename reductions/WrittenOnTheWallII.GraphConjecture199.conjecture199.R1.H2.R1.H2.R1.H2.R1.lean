import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Tight-scattering traceability for the triangle case of WOWII 199 when `2 α(G) ≤ 3 κ(G) + 1`,
and a split of the remaining triangle-containing graphs into the large-independence tight-scattering
boundary and the non-tight-scattering interior `2 α(G) ≤ |V|`. -/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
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

omit [DecidableEq V] in
private theorem part_card_le_of_scattering (A B : Finset V)
    (hdis : Disjoint A B) (hind : G.IsIndepSet (B : Set V))
    (hcover : ∀ x : V, x ∈ A ∨ x ∈ B)
    (hscatter : Nat.card (G.induce ((A : Set V)ᶜ)).ConnectedComponent ≤ A.card + 1) :
    B.card ≤ A.card + 1 := by
  let S := ↥((A : Set V)ᶜ)
  let K := G.induce ((A : Set V)ᶜ)
  let f : B → S := fun x => ⟨x.val, fun hx => Finset.disjoint_left.mp hdis hx x.property⟩
  have hK : K = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro u v huv
    have he : G.Adj u.val v.val := huv
    have hu := (hcover u.val).resolve_left u.property
    have hv := (hcover v.val).resolve_left v.property
    exact (hind hu hv he.ne he).elim
  have hinj : Function.Injective (fun x : B => K.connectedComponentMk (f x)) := by
    intro x y hxy
    have hr := ConnectedComponent.eq.mp hxy
    rw [hK, reachable_bot] at hr
    exact Subtype.ext (congrArg (fun z : S => z.val) hr)
  let _ : Finite K.ConnectedComponent :=
    Finite.of_surjective K.connectedComponentMk Quot.mk_surjective
  have hc := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  exact hc.trans hscatter

omit [Fintype V] in
private theorem chain_predecessors (L : List V) (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (S : Finset V) (hS : ∀ y ∈ S, y ∈ L ∧ L.head? ≠ some y) :
    ∃ R : Finset V, R.card = S.card ∧
      ∀ x ∈ R, ∃ y ∈ S, G.Adj x y ∧ ∃ P Q : List V, L = P ++ x :: y :: Q := by
  classical
  have hpred (y : S) : ∃ x, ∃ P Q : List V, L = P ++ x :: y.val :: Q := by
    obtain ⟨P, Q, hL⟩ := List.append_of_mem (hS y.val y.property).1
    rcases P.eq_nil_or_concat' with h | ⟨P', x, h⟩
    · exact ((hS y.val y.property).2 (by simp [hL, h])).elim
    · exact ⟨x, P', Q, by simp [hL, h, List.append_assoc]⟩
  choose f P Q h using hpred
  have hindex (y : S) : L.idxOf y.val = L.idxOf (f y) + 1 := by
    have hn' := List.nodup_append.mp (h y ▸ hn : (P y ++ f y :: y.val :: Q y).Nodup)
    have hx : f y ∉ P y := fun hx => hn'.2.2 _ hx _ (by simp) rfl
    have hy : y.val ∉ P y := fun hy => hn'.2.2 _ hy _ (by simp) rfl
    have hxy : y.val ≠ f y := by
      intro e
      exact (List.nodup_cons.mp hn'.2.1).1 (by simp [e])
    rw [h y, List.idxOf_append_of_notMem hx, List.idxOf_append_of_notMem hy]
    simp [List.idxOf_cons_ne _ hxy.symm]
  have hfi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hidx : L.idxOf x.val = L.idxOf y.val := by rw [hindex, hindex, hxy]
    have hx := List.getElem?_idxOf (hS x.val x.property).1
    have hy := List.getElem?_idxOf (hS y.val y.property).1
    rw [hidx, hy] at hx
    exact (Option.some.inj hx).symm
  refine ⟨S.attach.image f, by simp [card_image_of_injective _ hfi], ?_⟩
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_image.mp hx
  have hc' : (P y ++ f y :: y.val :: Q y).IsChain G.Adj := h y ▸ hc
  exact ⟨y.val, y.property, List.isChain_cons_cons.mp hc'.right_of_append |>.1, P y, Q y, h y⟩

private theorem longest_chain_contains_other_part_ore [DecidableRel G.Adj]
    (A B : Finset V) (hAB : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hsum : ∀ x ∈ A, ∀ y ∈ B, A.card < (G.neighborFinset x).card + (G.neighborFinset y).card)
    (L : List V) (hn : L.Nodup) (hc : L.IsChain G.Adj)
    (hm : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ L.length)
    {a : V} (ha : L.head? = some a) (haA : a ∈ A) :
    ∀ c ∈ B, c ∈ L := by
  intro c hcB
  by_contra hco
  let S := G.neighborFinset a
  have hS (y : V) (hy : y ∈ S) : y ∈ L ∧ L.head? ≠ some y := by
    have hay := (G.mem_neighborFinset a y).mp hy
    refine ⟨?_, fun h => hay.ne (Option.some.inj (ha.symm.trans h))⟩
    by_contra hyo
    exact (longest_chain_endpoints hn hc hm hyo).1 a (by simp [ha]) hay
  obtain ⟨R, hcard, hR⟩ := chain_predecessors L hn hc S hS
  have hRA : R ⊆ A := by
    intro x hx
    obtain ⟨y, hy, hxy, _, _, _⟩ := hR x hx
    have hyB := hAB.mem_of_mem_adj haA ((G.mem_neighborFinset a y).mp hy)
    exact hAB.symm.mem_of_mem_adj hyB hxy.symm
  let T := G.neighborFinset c
  have hTA : T ⊆ A := fun x hx => hAB.symm.mem_of_mem_adj hcB ((G.mem_neighborFinset c x).mp hx)
  have hd : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro x hx hxT
    obtain ⟨y, hy, _, P, Q, hL⟩ := hR x hx
    have hxc := ((G.mem_neighborFinset c x).mp hxT).symm
    have hNO := longest_chain_head_misses_successor P Q a x y c
      (hL ▸ ha) (hL ▸ hn) (hL ▸ hc)
      (fun M hMn hMc => hL ▸ hm M hMn hMc) (hL ▸ hco) hxc
    exact hNO ((G.mem_neighborFinset a y).mp hy)
  have hsumCard := card_le_card (union_subset hRA hTA)
  rw [card_union_of_disjoint hd, hcard] at hsumCard
  have hdeg : A.card < S.card + T.card := hsum a haA c hcB
  omega

private theorem traceable_of_ore_bipartition [DecidableRel G.Adj] [Nonempty V]
    (A B : Finset V) (hAB : G.IsBipartiteWith (A : Set V) (B : Set V))
    (hcover : ∀ x : V, x ∈ A ∨ x ∈ B)
    (hBA : B.card ≤ A.card + 1) (hAB' : A.card ≤ B.card + 1)
    (hsumA : ∀ x ∈ A, ∀ y ∈ B, A.card < (G.neighborFinset x).card + (G.neighborFinset y).card)
    (hsumB : ∀ x ∈ B, ∀ y ∈ A, B.card < (G.neighborFinset x).card + (G.neighborFinset y).card) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨L, hL, hn, hc, hm⟩ := exists_longest_chain (G := G)
  let a := L.head hL
  let b := L.getLast hL
  have ha : L.head? = some a := List.head?_eq_some_head hL
  have hb : L.getLast? = some b := List.getLast?_eq_some_getLast hL
  have hfinish (X Y : Finset V) (hXY : G.IsBipartiteWith (X : Set V) (Y : Set V))
      (hXY' : X.card ≤ Y.card + 1)
      (hsumX : ∀ x ∈ X, ∀ y ∈ Y, X.card < (G.neighborFinset x).card + (G.neighborFinset y).card)
      (hsumY : ∀ x ∈ Y, ∀ y ∈ X, Y.card < (G.neighborFinset x).card + (G.neighborFinset y).card)
      (haX : a ∈ X) (hcover' : ∀ x : V, x ∈ X ∨ x ∈ Y) :
      ∀ z : V, z ∈ L := by
    have hyMem := longest_chain_contains_other_part_ore X Y hXY hsumX L hn hc hm ha haX
    have hxMem : ∀ x ∈ X, x ∈ L := by
      by_cases hbY : b ∈ Y
      · have hn' := List.nodup_reverse.mpr hn
        have hc' := List.isChain_reverse.mpr (hc.imp fun _ _ h => h.symm)
        have hm' (Q : List V) (hQn : Q.Nodup) (hQc : Q.IsChain G.Adj) :
            Q.length ≤ L.reverse.length := by
          simpa using hm Q.reverse (List.nodup_reverse.mpr hQn)
            (List.isChain_reverse.mpr (hQc.imp fun _ _ h => h.symm))
        have hb' : L.reverse.head? = some b := by rwa [List.head?_reverse]
        intro x hx
        exact List.mem_reverse.mp
          (longest_chain_contains_other_part_ore Y X hXY.symm hsumY
            L.reverse hn' hc' hm' hb' hbY x hx)
      · have hbX := (hcover' b).resolve_right hbY
        have hS (y : V) (hy : y ∈ Y) : y ∈ L ∧ L.head? ≠ some y := by
          refine ⟨hyMem y hy, ?_⟩
          rw [ha]
          exact fun e => Set.disjoint_left.mp hXY.disjoint (Option.some.inj e ▸ haX) hy
        obtain ⟨R, hRcard, hR⟩ := chain_predecessors L hn hc Y hS
        have hXR : insert b R ⊆ X := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact hbX
          · obtain ⟨y, hy, hxy, _, _, _⟩ := hR x hx
            exact hXY.symm.mem_of_mem_adj hy hxy.symm
        have hbR : b ∉ R := by
          intro hbR
          obtain ⟨y, _, _, P, Q, he⟩ := hR b hbR
          have hn' : (P ++ b :: y :: Q).Nodup := he ▸ hn
          refine (List.nodup_cons.mp hn'.of_append_right).1 ?_
          have he' : (y :: Q).getLast? = some b := by
            simpa [he, List.getLast?_append, List.getLast?_cons] using hb
          exact List.mem_of_mem_getLast? he'
        have he : insert b R = X := eq_of_subset_of_card_le hXR (by
          rwa [card_insert_of_notMem hbR, hRcard])
        intro x hx
        rw [← he] at hx
        rcases mem_insert.mp hx with rfl | hx
        · exact List.mem_of_mem_getLast? hb
        · obtain ⟨y, _, _, P, Q, hL'⟩ := hR x hx
          simp [hL']
    intro z
    rcases hcover' z with hz | hz
    · exact hxMem z hz
    · exact hyMem z hz
  have all : ∀ x, x ∈ L := by
    rcases hcover a with he | he
    · exact hfinish A B hAB hAB' hsumA hsumB he hcover
    · exact hfinish B A hAB.symm hBA hsumB hsumA he (fun x => (hcover x).symm)
  let p := Walk.ofSupport L hL hc
  have hp := Walk.support_ofSupport hL hc
  have hpath : p.IsPath := Walk.IsPath.mk' (hp.symm ▸ hn)
  exact ⟨_, _, p, hpath.isHamiltonian_of_mem (fun x => hp.symm ▸ all x)⟩

private theorem traceable_of_tight_indep
    (hG : G.Connected)
    (halpha : vertexConnectivity G + 2 ≤ G.indepNum)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hcard : Fintype.card V = 2 * G.indepNum - 1)
    (hsmall : 2 * G.indepNum ≤ 3 * vertexConnectivity G + 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have : Nonempty V := hG.nonempty
  let k := vertexConnectivity G
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  let U : Finset V := Iᶜ
  have hIcard : I.card = G.indepNum := hI.card_eq
  have hUI : U.card + I.card = Fintype.card V := card_compl_add_card I
  have hUcard : U.card = G.indepNum - 1 := by omega
  have hcover (x : V) : x ∈ U ∨ x ∈ I := by
    by_cases hx : x ∈ I
    · exact Or.inr hx
    · exact Or.inl (mem_compl.mpr hx)
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ ((x ∈ U ∧ y ∈ I) ∨ (x ∈ I ∧ y ∈ U))
    symm := ⟨by
      intro x y h
      refine ⟨h.1.symm, ?_⟩
      rcases h.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inr ⟨hy, hx⟩
      · exact Or.inl ⟨hy, hx⟩⟩
    loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩
  }
  have hHle : H ≤ G := fun _ _ h => h.1
  have hHbi : H.IsBipartiteWith (U : Set V) (I : Set V) := by
    refine ⟨Set.disjoint_left.mpr (fun x hxU hxI => (mem_compl.mp hxU) hxI), ?_⟩
    intro x y hxy
    exact hxy.2
  have hdegI (x : V) (hx : x ∈ I) : k ≤ (H.neighborFinset x).card := by
    have heq : H.neighborFinset x = G.neighborFinset x := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset]
      constructor
      · exact fun h => h.1
      · intro hadj
        refine ⟨hadj, Or.inr ⟨hx, mem_compl.mpr ?_⟩⟩
        intro hyI
        exact hI.isIndepSet hx hyI hadj.ne hadj
    rw [heq]
    exact connectivity_le_neighbor_card x
  have hdegU (u : V) (hu : u ∈ U) : (H.neighborFinset u).card ≤ k + 1 := by
    have hsub : (H.neighborFinset u : Set V) ⊆ (I : Set V) := by
      intro x hx
      exact hHbi.mem_of_mem_adj hu ((H.mem_neighborFinset u x).mp hx)
    have hind : (H.neighborFinset u : Set V).Pairwise (fun a b => ¬ G.Adj a b) :=
      hI.isIndepSet.mono hsub
    have hstar := star_bound u (H.neighborFinset u) hind (fun x hx =>
      hHle ((H.mem_neighborFinset u x).mp hx))
    change _ - 2 ≤ k at ht
    omega
  have hE : ∑ u ∈ U, (H.neighborFinset u).card = ∑ x ∈ I, (H.neighborFinset x).card := by
    have hL (u : V) (hu : u ∈ U) :
        (H.neighborFinset u).card = ∑ x ∈ I, if H.Adj u x then (1 : ℕ) else 0 := by
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      congr 1
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun h => ⟨hHbi.mem_of_mem_adj hu h, h⟩, fun h => h.2⟩
    have hR (x : V) (hx : x ∈ I) :
        (H.neighborFinset x).card = ∑ u ∈ U, if H.Adj u x then (1 : ℕ) else 0 := by
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      congr 1
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun h => ⟨hHbi.symm.mem_of_mem_adj hx h, h.symm⟩, fun h => h.2.symm⟩
    rw [Finset.sum_congr rfl hL, Finset.sum_comm, ← Finset.sum_congr rfl hR]
  have hElow : I.card * k ≤ ∑ u ∈ U, (H.neighborFinset u).card := by
    rw [hE]
    calc
      I.card * k = ∑ _x ∈ I, k := by simp
      _ ≤ ∑ x ∈ I, (H.neighborFinset x).card := Finset.sum_le_sum fun x hx => hdegI x hx
  let D (u : V) : ℕ := k + 1 - (H.neighborFinset u).card
  have hbal (u : V) (hu : u ∈ U) : (H.neighborFinset u).card + D u = k + 1 :=
    Nat.add_sub_of_le (hdegU u hu)
  have hsumD : (∑ u ∈ U, (H.neighborFinset u).card) + (∑ u ∈ U, D u) = U.card * (k + 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hbal]
    simp
  have hDu (u : V) (hu : u ∈ U) : D u ≤ ∑ w ∈ U, D w :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu
  have hdegUlow (u : V) (hu : u ∈ U) : 2 * k + 1 ≤ (H.neighborFinset u).card + U.card := by
    have h1 := hbal u hu
    have h2 := hDu u hu
    have h3 : I.card = U.card + 1 := by omega
    have hElow' : U.card * k + k ≤ ∑ w ∈ U, (H.neighborFinset w).card := by
      have h4 : (U.card + 1) * k = U.card * k + k := by ring
      rw [← h4, ← h3]
      exact hElow
    have hsumD' : (∑ w ∈ U, (H.neighborFinset w).card) + (∑ w ∈ U, D w) = U.card * k + U.card := by
      have h5 : U.card * (k + 1) = U.card * k + U.card := by ring
      rw [← h5]
      exact hsumD
    omega
  have hsumU : ∀ u ∈ U, ∀ x ∈ I,
      U.card < (H.neighborFinset u).card + (H.neighborFinset x).card := by
    intro u hu x hx
    have h1 := hdegUlow u hu
    have h2 := hdegI x hx
    omega
  have hsumI : ∀ x ∈ I, ∀ u ∈ U,
      I.card < (H.neighborFinset x).card + (H.neighborFinset u).card := by
    intro x hx u hu
    have h1 := hdegUlow u hu
    have h2 := hdegI x hx
    omega
  obtain ⟨a, b, p, hp⟩ := traceable_of_ore_bipartition U I hHbi hcover
    (by omega) (by omega) hsumU hsumI
  exact ⟨a, b, p.map (SimpleGraph.Hom.ofLE hHle), hp.map (SimpleGraph.Hom.ofLE hHle) Function.bijective_id⟩

end

/-- Tight-scattering triangle case with large independence number `3 κ(G) + 1 < 2 α(G)`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 3 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.CliqueFree 3 →
    Fintype.card V = 2 * G.indepNum - 1 →
    3 * vertexConnectivity G + 1 < 2 * G.indepNum →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- Non-tight-scattering triangle case `2 α(G) ≤ |V|`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 3 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.CliqueFree 3 →
    2 * G.indepNum ≤ Fintype.card V →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1.H2 := by
  classical
  intro htightLarge hnonTight V _ _ G hG hGc hk halpha ht hscatter htri
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  let U : Finset V := Iᶜ
  have hcover (x : V) : x ∈ U ∨ x ∈ I := by
    by_cases hx : x ∈ I
    · exact Or.inr hx
    · exact Or.inl (mem_compl.mpr hx)
  have hdis : Disjoint U I := Finset.disjoint_left.mpr (fun _ hxU hxI => (mem_compl.mp hxU) hxI)
  have hle := part_card_le_of_scattering U I hdis hI.isIndepSet hcover (hscatter U)
  have hUI : U.card + I.card = Fintype.card V := card_compl_add_card I
  have hIcard : I.card = G.indepNum := hI.card_eq
  by_cases htight : Fintype.card V = 2 * G.indepNum - 1
  · by_cases hsmall : 2 * G.indepNum ≤ 3 * vertexConnectivity G + 1
    · exact traceable_of_tight_indep hG halpha ht htight hsmall
    · exact htightLarge G hG hGc hk halpha ht hscatter htri htight (by omega)
  · exact hnonTight G hG hGc hk halpha ht hscatter htri (by omega)

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1
