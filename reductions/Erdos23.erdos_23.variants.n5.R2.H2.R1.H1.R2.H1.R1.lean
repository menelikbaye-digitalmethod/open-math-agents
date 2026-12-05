import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2
import Mathlib

/-! # Structural reduction for the Erdős 23 order-21 bipartization bound

Reduces the order-21 cut bound (`≤ 32` ordered monochromatic pairs, i.e., `≤ 16`
monochromatic edges) to global maximal triangle-free extremizers on `Fin 21`
satisfying:
- `41 ≤ |E| ≤ 89` (sparse averaging handles `|E| ≤ 40`; neighborhood-cut averaging handles `|E| ≥ 90`),
- `Δ(K) ≤ 11` and `α(K) ≤ 12` (neighborhood / independent-set cut with Mantel on `≤ 8` vertices),
- `δ(K) ≤ 8` (Andrásfai-Erdős-Sós handles `δ(K) ≥ 9`),
- every vertex has at least three distinct neighborhood classes among its neighbors
  (at most two classes induces a homomorphism to `C_5`).
The remaining core is split between `max degree ≤ 10` (`H1`) and `max degree = 11` (`H2`). -/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H1_R1
open Finset SimpleGraph
open scoped Classical

private lemma best_mono {H K : SimpleGraph (Fin 21)} (hHK : H ≤ K) :
    let loss (J : SimpleGraph (Fin 21)) (c : Fin 21 → Bool) :=
      ∑ i, ∑ j, if J.Adj i j ∧ c i = c j then (1 : ℕ) else 0
    (univ.image (loss H)).min' (univ_nonempty.image _) ≤
      (univ.image (loss K)).min' (univ_nonempty.image _) := by
  intro loss
  have hmem : (univ.image (loss K)).min' (univ_nonempty.image _) ∈ univ.image (loss K) :=
    min'_mem _ _
  obtain ⟨c, _, hc⟩ := mem_image.mp hmem
  rw [← hc]
  refine (min'_le _ (loss H c) (mem_image_of_mem _ (mem_univ c))).trans ?_
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases h : H.Adj i j ∧ c i = c j
  · simp [h.1, h.2, hHK h.1]
  · simp [h]

private lemma to_global_maximal_extremizer
    (core : ∀ K : SimpleGraph (Fin 21),
      Maximal (fun H : SimpleGraph (Fin 21) => H.CliqueFree 3) K →
      let loss (H : SimpleGraph (Fin 21)) (c : Fin 21 → Bool) :=
        ∑ i, ∑ j, if H.Adj i j ∧ c i = c j then (1 : ℕ) else 0
      let best (H : SimpleGraph (Fin 21)) := (univ.image (loss H)).min' (univ_nonempty.image _)
      (∀ H : SimpleGraph (Fin 21), H.CliqueFree 3 → best H ≤ best K) →
      ∃ c : Fin 21 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 32) :
    OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2.H1 := by
  intro G tri W size
  let e : Fin 21 ≃ W := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let inc : Fin 21 ↪ Fin 25 :=
    e.toEmbedding.trans (Function.Embedding.subtype (fun x : Fin 25 => x ∈ W))
  let H₀ : SimpleGraph (Fin 21) := G.comap inc
  have tri₀ : H₀.CliqueFree 3 := tri.comap (Embedding.comap inc G).isContained
  let loss (J : SimpleGraph (Fin 21)) (c : Fin 21 → Bool) : ℕ :=
    ∑ i, ∑ j, if J.Adj i j ∧ c i = c j then 1 else 0
  let best (J : SimpleGraph (Fin 21)) : ℕ := (univ.image (loss J)).min' (univ_nonempty.image _)
  have : Nonempty {J : SimpleGraph (Fin 21) // J.CliqueFree 3} := ⟨⟨H₀, tri₀⟩⟩
  obtain ⟨⟨K₀, hK₀tf⟩, hK₀max⟩ :=
    Finite.exists_max (fun J : {J : SimpleGraph (Fin 21) // J.CliqueFree 3} => best J.val)
  obtain ⟨K, hsub, hKmax⟩ :=
    Finite.exists_le_maximal (p := fun J : SimpleGraph (Fin 21) => J.CliqueFree 3) hK₀tf
  have hext : ∀ J : SimpleGraph (Fin 21), J.CliqueFree 3 → best J ≤ best K :=
    fun J hJ => (hK₀max ⟨J, hJ⟩).trans (best_mono hsub)
  obtain ⟨cK, hcK⟩ := core K hKmax hext
  have hbestK : best K ≤ 32 :=
    (min'_le _ (loss K cK) (mem_image_of_mem _ (mem_univ cK))).trans hcK
  have hbestH₀ : best H₀ ≤ 32 := (hext H₀ tri₀).trans hbestK
  obtain ⟨c₀, _, hc₀⟩ := mem_image.mp (min'_mem (univ.image (loss H₀)) (univ_nonempty.image _))
  have hc₀le : loss H₀ c₀ ≤ 32 := by simpa [best, hc₀] using hbestH₀
  let c : Fin 25 → Bool := fun x => if hx : x ∈ W then c₀ (e.symm ⟨x, hx⟩) else false
  refine ⟨c, le_trans ?_ hc₀le⟩
  have hsumEq :
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = loss H₀ c₀ := by
    rw [← sum_coe_sort W, ← Equiv.sum_comp e]
    apply sum_congr rfl
    intro i _
    rw [← sum_coe_sort W, ← Equiv.sum_comp e]
    apply sum_congr rfl
    intro j _
    have hi : (e i).val ∈ W := (e i).property
    have hj : (e j).val ∈ W := (e j).property
    have hci : c (e i).val = c₀ i := by simp [c, hi]
    have hcj : c (e j).val = c₀ j := by simp [c, hj]
    have hadj : G.Adj (e i).val (e j).val ↔ H₀.Adj i j := Iff.rfl
    simp [hci, hcj, hadj]
  exact hsumEq.le

private lemma mantel_eight {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (tri : H.CliqueFree 3) (cardV : Fintype.card V ≤ 8) :
    H.edgeFinset.card ≤ 16 := by
  have hbound := CliqueFree.card_edgeFinset_le (r := 2) tri
  have hcalc : ∀ n : ℕ, n ≤ 8 →
      (n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2) + (n % 2).choose 2 ≤ 16 := by
    intro n hn
    interval_cases n <;> decide
  exact hbound.trans (hcalc _ cardV)

private lemma loss_eq_induce_edges {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (W : Finset V) (c : V → Bool)
    (hspec : ∀ i j, (K.Adj i j ∧ c i = c j) ↔ (i ∈ W ∧ j ∈ W) ∧ K.Adj i j) :
    (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
      2 * (K.induce (W : Set V)).edgeFinset.card := by
  classical
  have restricted (i j : V) :
      (if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
        if i ∈ W then (if j ∈ W then (if K.Adj i j then 1 else 0) else 0) else 0 := by
    by_cases hi : i ∈ W <;> by_cases hj : j ∈ W <;> simp [hspec, hi, hj]
  simp_rw [restricted]
  have restrictRow (i : V) :
      (∑ j, if i ∈ W then (if j ∈ W then (if K.Adj i j then (1 : ℕ) else 0) else 0) else 0) =
        if i ∈ W then ∑ j ∈ W, if K.Adj i j then 1 else 0 else 0 := by
    by_cases hi : i ∈ W <;> simp [hi]
  simp_rw [restrictRow]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, univ_inter]
  let H := K.induce (W : Set V)
  have inner (i : ↥(W : Set V)) :
      (∑ j ∈ W, if K.Adj i.val j then (1 : ℕ) else 0) = H.degree i := by
    rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
    change (∑ j, if H.Adj i j then (1 : ℕ) else 0) = H.degree i
    rw [← Finset.sum_filter, ← neighborFinset_eq_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree]
    simp
  rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
  simp_rw [inner]
  exact H.sum_degrees_eq_twice_card_edges

private lemma indep_cut (K : SimpleGraph (Fin 21)) (tri : K.CliqueFree 3)
    (I : Finset (Fin 21)) (hind : ∀ i ∈ I, ∀ j ∈ I, ¬ K.Adj i j) (hcard : 13 ≤ I.card) :
    ∃ c : Fin 21 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 32 := by
  classical
  let W : Finset (Fin 21) := Iᶜ
  let c (i : Fin 21) : Bool := decide (i ∈ I)
  refine ⟨c, ?_⟩
  have hspec (i j : Fin 21) : (K.Adj i j ∧ c i = c j) ↔ (i ∈ W ∧ j ∈ W) ∧ K.Adj i j := by
    constructor
    · rintro ⟨ij, same⟩
      have hi : i ∉ I := by
        intro hiI
        have hjI : j ∈ I := by
          have : decide (j ∈ I) = true := same.symm.trans (decide_eq_true hiI)
          exact of_decide_eq_true this
        exact hind i hiI j hjI ij
      have hj : j ∉ I := by
        intro hjI
        have hiI : i ∈ I := by
          have : decide (i ∈ I) = true := same.trans (decide_eq_true hjI)
          exact of_decide_eq_true this
        exact hind i hiI j hjI ij
      exact ⟨⟨mem_compl.mpr hi, mem_compl.mpr hj⟩, ij⟩
    · rintro ⟨⟨hi, hj⟩, ij⟩
      exact ⟨ij, by simp [c, mem_compl.mp hi, mem_compl.mp hj]⟩
  rw [loss_eq_induce_edges K W c hspec]
  have hcf : (K.induce (W : Set (Fin 21))).CliqueFree 3 :=
    tri.comap (Embedding.induce (W : Set (Fin 21))).isContained
  have hc : Fintype.card ↥(W : Set (Fin 21)) = W.card := by simp
  have hW : Fintype.card ↥(W : Set (Fin 21)) ≤ 8 := by
    rw [hc, show W = Iᶜ from rfl, card_compl, Fintype.card_fin]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (mantel_eight _ hcf hW)) (by decide)

private lemma high_degree_cut (K : SimpleGraph (Fin 21)) (tri : K.CliqueFree 3)
    (v : Fin 21) (large : 12 ≤ K.degree v) :
    ∃ c : Fin 21 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 32 := by
  classical
  let W : Finset (Fin 21) := (insert v (K.neighborFinset v))ᶜ
  let c (i : Fin 21) : Bool := decide (K.Adj v i)
  refine ⟨c, ?_⟩
  have hspec (i j : Fin 21) : (K.Adj i j ∧ c i = c j) ↔ (i ∈ W ∧ j ∈ W) ∧ K.Adj i j := by
    constructor
    · rintro ⟨ij, same⟩
      have equiv : K.Adj v i ↔ K.Adj v j := by
        by_cases vi : K.Adj v i <;> by_cases vj : K.Adj v j <;> simp_all [c]
      have ni : ¬ K.Adj v i := fun vi =>
        tri _ (is3Clique_triple_iff.mpr ⟨vi, equiv.mp vi, ij⟩)
      have nj : ¬ K.Adj v j := fun vj => ni (equiv.mpr vj)
      have iv : i ≠ v := fun eq => nj (eq ▸ ij)
      have jv : j ≠ v := fun eq => ni (eq ▸ ij.symm)
      exact ⟨⟨by simp [W, iv, ni], by simp [W, jv, nj]⟩, ij⟩
    · rintro ⟨⟨hi, hj⟩, ij⟩
      have hi' : i ≠ v ∧ ¬ K.Adj v i := by simpa [W] using hi
      have hj' : j ≠ v ∧ ¬ K.Adj v j := by simpa [W] using hj
      exact ⟨ij, by simp [c, hi'.2, hj'.2]⟩
  rw [loss_eq_induce_edges K W c hspec]
  have hcf : (K.induce (W : Set (Fin 21))).CliqueFree 3 :=
    tri.comap (Embedding.induce (W : Set (Fin 21))).isContained
  have hc : Fintype.card ↥(W : Set (Fin 21)) = W.card := by simp
  have hW : Fintype.card ↥(W : Set (Fin 21)) ≤ 8 := by
    rw [hc, show W = (insert v (K.neighborFinset v))ᶜ from rfl,
      card_compl, Fintype.card_fin,
      card_insert_of_notMem (K.notMem_neighborFinset_self v), card_neighborFinset_eq_degree]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (mantel_eight _ hcf hW)) (by decide)

private lemma aes_cut (K : SimpleGraph (Fin 21)) (tri : K.CliqueFree 3)
    (hmin : ∀ v, 9 ≤ K.degree v) :
    ∃ c : Fin 21 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 32 := by
  classical
  obtain ⟨v, hv⟩ := K.exists_minimal_degree_vertex
  have hminDeg : 8 < K.minDegree := by
    have := hmin v
    omega
  obtain ⟨paint⟩ := colorable_of_cliqueFree_lt_minDegree (G := K) (r := 2) tri
    (by simpa using hminDeg)
  let b := (Fintype.equivFin Bool).symm
  refine ⟨fun i => b (paint i), ?_⟩
  have vanish (i j : Fin 21) :
      (if K.Adj i j ∧ b (paint i) = b (paint j) then (1 : ℕ) else 0) = 0 :=
    if_neg fun h => paint.valid h.1 (b.injective h.2)
  simp_rw [vanish]
  simp

private lemma tri_false {V : Type*} {G : SimpleGraph V} (tri : G.CliqueFree 3)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False :=
  tri _ (is3Clique_triple_iff.mpr ⟨ab, ac, bc⟩)

private lemma common_neighbor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (maximal : Maximal (fun G : SimpleGraph V => G.CliqueFree 3) G)
    {u v : V} (ne : u ≠ v) (nonedge : ¬ G.Adj u v) :
    ∃ w, G.Adj u w ∧ G.Adj v w := by
  classical
  obtain ⟨S, uNotS, vNotS, hu, hv⟩ :=
    SimpleGraph.exists_of_maximal_cliqueFree_not_adj (n := 2) maximal ne nonedge
  have rest : S.Nonempty := by
    by_contra h
    have empty : S = ∅ := not_nonempty_iff_eq_empty.mp h
    have card := hu.card_eq
    simp [empty] at card
  obtain ⟨w, hw⟩ := rest
  have uw : u ≠ w := fun eq => uNotS (eq ▸ hw)
  have vw : v ≠ w := fun eq => vNotS (eq ▸ hw)
  exact ⟨w, hu.isClique (by simp) (by simp [hw]) uw,
    hv.isClique (by simp) (by simp [hw]) vw⟩

private lemma twin_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V}
    (same : G.neighborFinset u = G.neighborFinset v) (w : V) :
    G.Adj u w ↔ G.Adj v w := by
  simpa only [G.mem_neighborFinset] using
    (show w ∈ G.neighborFinset u ↔ w ∈ G.neighborFinset v by rw [same])

private lemma maps_to_cycle {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (maximal : Maximal (fun G : SimpleGraph V => G.CliqueFree 3) G)
    {x y z : V} (xy : G.Adj x y) (xz : G.Adj x z)
    (different : G.neighborFinset y ≠ G.neighborFinset z)
    (neighbors : ∀ v, G.Adj x v →
      G.neighborFinset v = G.neighborFinset y ∨ G.neighborFinset v = G.neighborFinset z) :
    ∃ f : V → Fin 5, ∀ u v, G.Adj u v →
      (f u, f v) ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)} : Finset (Fin 5 × Fin 5)) ∨
      (f v, f u) ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)} : Finset (Fin 5 × Fin 5)) := by
  classical
  let cycleEdges : Finset (Fin 5 × Fin 5) := {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}
  let A (u : V) := G.neighborFinset u = G.neighborFinset y
  let B (u : V) := G.neighborFinset u = G.neighborFinset z
  let L (u : V) := G.Adj y u
  let R (u : V) := G.Adj z u
  let f (u : V) : Fin 5 :=
    if A u then 1 else if B u then 4 else if L u then (if R u then 0 else 2) else 3
  have yz : ¬ G.Adj y z := fun h => tri_false maximal.1 xy xz h
  have separate (u : V) (a : A u) (b : B u) : False := different (a.symm.trans b)
  have Aabsent (u : V) (h : A u) : ¬ L u ∧ ¬ R u :=
    ⟨fun e => G.irrefl ((twin_adj h y).mp e.symm), fun e => yz ((twin_adj h z).mp e.symm)⟩
  have Babsent (u : V) (h : B u) : ¬ L u ∧ ¬ R u :=
    ⟨fun e => yz ((twin_adj h y).mp e.symm).symm, fun e => G.irrefl ((twin_adj h z).mp e.symm)⟩
  have cover (u : V) (notA : ¬ A u) (notB : ¬ B u) : L u ∨ R u := by
    by_cases eq : u = x
    · subst u
      exact Or.inl xy.symm
    · have no : ¬ G.Adj x u := fun h => (neighbors u h).elim notA notB
      obtain ⟨w, xw, uw⟩ := common_neighbor maximal (Ne.symm eq) no
      rcases neighbors w xw with before | after
      · exact Or.inl ((twin_adj before u).mp uw.symm)
      · exact Or.inr ((twin_adj after u).mp uw.symm)
  have leftEdges (u v : V) (A_u : A u) (edge : G.Adj u v) :
      (f u, f v) ∈ cycleEdges ∨ (f v, f u) ∈ cycleEdges := by
    have L_v : L v := (twin_adj A_u v).mp edge
    have notA : ¬ A v := fun h => (Aabsent v h).1 L_v
    have notB : ¬ B v := fun h => (Babsent v h).1 L_v
    by_cases right : R v <;> simp [f, A_u, notA, notB, L_v, right, cycleEdges]
  have rightEdges (u v : V) (B_u : B u) (edge : G.Adj u v) :
      (f u, f v) ∈ cycleEdges ∨ (f v, f u) ∈ cycleEdges := by
    have notA_u : ¬ A u := fun h => separate u h B_u
    have R_v : R v := (twin_adj B_u v).mp edge
    have notA : ¬ A v := fun h => (Aabsent v h).2 R_v
    have notB : ¬ B v := fun h => (Babsent v h).2 R_v
    by_cases left : L v <;> simp [f, B_u, notA_u, notA, notB, R_v, left, cycleEdges]
  refine ⟨f, ?_⟩
  intro u v edge
  by_cases au : A u
  · exact leftEdges u v au edge
  by_cases bu : B u
  · exact rightEdges u v bu edge
  by_cases av : A v
  · exact (leftEdges v u av edge.symm).symm
  by_cases bv : B v
  · exact (rightEdges v u bv edge.symm).symm
  rcases cover u au bu with lu | ru
  · have nl : ¬ L v := fun lv => tri_false maximal.1 lu lv edge
    have rv := (cover v av bv).resolve_left nl
    have nr : ¬ R u := fun r => tri_false maximal.1 r rv edge
    simp [f, au, bu, av, bv, lu, nl, nr]
  · have nr : ¬ R v := fun rv => tri_false maximal.1 ru rv edge
    have lv := (cover v av bv).resolve_right nr
    have nl : ¬ L u := fun lu => tri_false maximal.1 lu lv edge
    simp [f, au, bu, av, bv, nr, lv, nl]

private lemma neighbor_weight {u v a b : ℕ} (small : u ≤ a) (prod : 17 ≤ u * v)
    (cutoff : a * (b - 1) < 17) : b ≤ v := by
  by_contra h
  have bound : u * v ≤ a * (b - 1) := Nat.mul_le_mul small (by omega)
  omega

private lemma impossible_two_small {a b c d e : ℕ}
    (aPos : 0 < a) (cPos : 0 < c) (a4 : a ≤ 4) (c4 : c ≤ 4)
    (b5 : 5 ≤ b) (d5 : 5 ≤ d) (e5 : 5 ≤ e)
    (total : a + b + c + d + e ≤ 22) (ab : 17 ≤ a * b) (bc : 17 ≤ b * c)
    (cd : 17 ≤ c * d) (ea : 17 ≤ e * a) : False := by
  have cb : 17 ≤ c * b := by simpa only [Nat.mul_comm] using bc
  have ae : 17 ≤ a * e := by simpa only [Nat.mul_comm] using ea
  have small3 : a ≤ 3 ∨ c ≤ 3 := by omega
  have small2 : a ≤ 2 ∨ c ≤ 2 := by
    rcases small3 with ha | hc
    · have b6 := neighbor_weight ha ab (by decide : 3 * (6 - 1) < 17)
      have e6 := neighbor_weight ha ae (by decide : 3 * (6 - 1) < 17)
      omega
    · have b6 := neighbor_weight hc cb (by decide : 3 * (6 - 1) < 17)
      have d6 := neighbor_weight hc cd (by decide : 3 * (6 - 1) < 17)
      omega
  rcases small2 with ha | hc
  · have b9 := neighbor_weight ha ab (by decide : 2 * (9 - 1) < 17)
    have e9 := neighbor_weight ha ae (by decide : 2 * (9 - 1) < 17)
    omega
  · have b9 := neighbor_weight hc cb (by decide : 2 * (9 - 1) < 17)
    have d9 := neighbor_weight hc cd (by decide : 2 * (9 - 1) < 17)
    omega

private lemma impossible_cycle {a b c d e : ℕ} (small : a ≤ 4)
    (total : a + b + c + d + e ≤ 22) (ab : 17 ≤ a * b) (bc : 17 ≤ b * c)
    (cd : 17 ≤ c * d) (de : 17 ≤ d * e) (ea : 17 ≤ e * a) : False := by
  have aPos : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at ab)
  have cPos : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at cd)
  have dPos : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at de)
  have ae : 17 ≤ a * e := by simpa only [Nat.mul_comm] using ea
  have b5 := neighbor_weight small ab (by decide : 4 * (5 - 1) < 17)
  have e5 := neighbor_weight small ae (by decide : 4 * (5 - 1) < 17)
  by_cases cb : 5 ≤ c <;> by_cases db : 5 ≤ d
  · by_cases a3 : a ≤ 3
    · have b6 := neighbor_weight a3 ab (by decide : 3 * (6 - 1) < 17)
      have e6 := neighbor_weight a3 ae (by decide : 3 * (6 - 1) < 17)
      omega
    · omega
  · exact impossible_two_small aPos dPos small (by omega) e5 cb b5 (by omega) ae
      (by simpa only [Nat.mul_comm] using de)
      (by simpa only [Nat.mul_comm] using cd)
      (by simpa only [Nat.mul_comm] using ab)
  · exact impossible_two_small aPos cPos small (by omega) b5 db e5 total ab bc cd ea
  · have lower : c * d ≤ 4 * 4 := Nat.mul_le_mul (by omega) (by omega)
    omega

private lemma cheap_cycle_edge (w : Fin 5 → ℕ) (mass : ∑ i, w i = 21) :
    ∃ e ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)} : Finset (Fin 5 × Fin 5)),
      w e.1 * w e.2 ≤ 16 := by
  classical
  by_contra! all
  have h01 := all (0, 1) (by decide)
  have h12 := all (1, 2) (by decide)
  have h23 := all (2, 3) (by decide)
  have h34 := all (3, 4) (by decide)
  have h04 := all (0, 4) (by decide)
  change 16 < w 0 * w 1 at h01
  change 16 < w 1 * w 2 at h12
  change 16 < w 2 * w 3 at h23
  change 16 < w 3 * w 4 at h34
  change 16 < w 0 * w 4 at h04
  have h40 : 17 ≤ w 4 * w 0 := by rw [Nat.mul_comm]; omega
  have sum : w 0 + w 1 + w 2 + w 3 + w 4 = 21 := by
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using mass
  have low : ∃ i, w i ≤ 4 := by
    by_contra! none
    have lower : (∑ i : Fin 5, (5 : ℕ)) ≤ ∑ i, w i :=
      Finset.sum_le_sum fun i _ => none i
    simp [mass] at lower
  obtain ⟨i, hi⟩ := low
  fin_cases i
  · exact impossible_cycle (a := w 0) (b := w 1) (c := w 2) (d := w 3) (e := w 4) hi (by omega) h01 h12 h23 h34 h40
  · exact impossible_cycle (a := w 1) (b := w 2) (c := w 3) (d := w 4) (e := w 0) hi (by omega) h12 h23 h34 h40 h01
  · exact impossible_cycle (a := w 2) (b := w 3) (c := w 4) (d := w 0) (e := w 1) hi (by omega) h23 h34 h40 h01 h12
  · exact impossible_cycle (a := w 3) (b := w 4) (c := w 0) (d := w 1) (e := w 2) hi (by omega) h34 h40 h01 h12 h23
  · exact impossible_cycle (a := w 4) (b := w 0) (c := w 1) (d := w 2) (e := w 3) hi (by omega) h40 h01 h12 h23 h34

private lemma unique_lost_edge :
    ∀ p : Fin 5 × Fin 5, p ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)} : Finset (Fin 5 × Fin 5)) →
      ∃ m : Fin 32, ∀ e ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)} : Finset (Fin 5 × Fin 5)),
        (m.val.testBit e.1.val = m.val.testBit e.2.val) ↔ e = p := by
  decide

private lemma fiber_cut {V : Type*} [DecidableEq V] (W : Finset V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → Fin 5) (E : Finset (Fin 5 × Fin 5))
    (hom : ∀ i ∈ W, ∀ j ∈ W, G.Adj i j → (f i, f j) ∈ E ∨ (f j, f i) ∈ E)
    (m : ℕ) :
    let w (a : Fin 5) := (W.filter (fun i => f i = a)).card
    (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ m.testBit (f i).val = m.testBit (f j).val then (1 : ℕ) else 0)
      ≤ 2 * (∑ e ∈ E, if m.testBit e.1.val = m.testBit e.2.val then w e.1 * w e.2 else 0) := by
  classical
  intro w
  let rect (e : Fin 5 × Fin 5) (i j : V) := if f i = e.1 ∧ f j = e.2 then (1 : ℕ) else 0
  let M := E.filter (fun e => m.testBit e.1.val = m.testBit e.2.val)
  have side (e) : (∑ i ∈ W, ∑ j ∈ W, rect e i j) = w e.1 * w e.2 := by
    have row (i) : (∑ j ∈ W, rect e i j) = if f i = e.1 then w e.2 else 0 := by
      by_cases h : f i = e.1 <;> simp only [rect, h, true_and, false_and, if_true, if_false, sum_const_zero, w, card_filter]
    simp_rw [row]
    rw [← sum_filter]
    simp [w]
  have point (i) (hi : i ∈ W) (j) (hj : j ∈ W) :
      (if G.Adj i j ∧ m.testBit (f i).val = m.testBit (f j).val then 1 else 0) ≤
        ∑ e ∈ M, (rect e i j + rect e j i) := by
    split
    · rename_i h
      rcases hom i hi j hj h.1 with hE | hE
      · have he : (f i, f j) ∈ M := mem_filter.mpr ⟨hE, h.2⟩
        apply le_trans _ (single_le_sum (f := fun e => rect e i j + rect e j i) (fun _ _ => Nat.zero_le _) he)
        simp [rect]
      · have he : (f j, f i) ∈ M := mem_filter.mpr ⟨hE, h.2.symm⟩
        apply le_trans _ (single_le_sum (f := fun e => rect e i j + rect e j i) (fun _ _ => Nat.zero_le _) he)
        simp [rect]
    · exact Nat.zero_le _
  calc
    _ ≤ ∑ i ∈ W, ∑ j ∈ W, ∑ e ∈ M, (rect e i j + rect e j i) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => point i hi j hj
    _ = ∑ e ∈ M, ∑ i ∈ W, ∑ j ∈ W, (rect e i j + rect e j i) := by
      calc
        _ = ∑ i ∈ W, ∑ e ∈ M, ∑ j ∈ W, (rect e i j + rect e j i) := sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    _ = ∑ e ∈ M, 2 * (w e.1 * w e.2) := by
      apply sum_congr rfl; intro e _
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => rect e j i), side]; omega
    _ = _ := by rw [← mul_sum]; simp only [M, sum_filter]

private lemma cycle_cut (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj] (f : Fin 21 → Fin 5)
    (hom : ∀ i j, G.Adj i j →
      (f i, f j) ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)} : Finset (Fin 5 × Fin 5)) ∨
      (f j, f i) ∈ ({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)} : Finset (Fin 5 × Fin 5))) :
    ∃ c : Fin 21 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 32 := by
  classical
  let cycleEdges : Finset (Fin 5 × Fin 5) := {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}
  let w (a : Fin 5) := (univ.filter (fun i => f i = a)).card
  have mass : ∑ i, w i = 21 := by
    have hm := (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 21)))
      (t := (univ : Finset (Fin 5))) (f := f) (fun _ _ => mem_univ _)).symm
    simpa only [w, Finset.card_univ, Fintype.card_fin] using hm
  obtain ⟨e, he, small⟩ := cheap_cycle_edge w mass
  obtain ⟨m, colors⟩ := unique_lost_edge e he
  refine ⟨fun i => m.val.testBit (f i).val, ?_⟩
  have charged := fiber_cut univ G f cycleEdges (fun i _ j _ => hom i j) m.val
  have loss : (∑ p ∈ cycleEdges, if m.val.testBit p.1.val = m.val.testBit p.2.val then w p.1 * w p.2 else 0)
      = w e.1 * w e.2 := by
    rw [← sum_filter]
    have filterEq : cycleEdges.filter (fun p => m.val.testBit p.1.val = m.val.testBit p.2.val) = {e} := by
      ext p
      simp only [mem_filter, mem_singleton]
      constructor
      · exact fun h => (colors p h.1).mp h.2
      · intro eq
        subst p
        exact ⟨he, (colors e he).mpr rfl⟩
    rw [filterEq, sum_singleton]
  change _ ≤ 2 * (∑ p ∈ cycleEdges, if m.val.testBit p.1.val = m.val.testBit p.2.val then w p.1 * w p.2 else 0) at charged
  rw [loss] at charged
  exact charged.trans (by omega)

private lemma one_neighbor_class (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (maximal : Maximal (fun G : SimpleGraph (Fin 21) => G.CliqueFree 3) G)
    {x y : Fin 21} (xy : G.Adj x y)
    (only : ∀ v, G.Adj x v → G.neighborFinset v = G.neighborFinset y) :
    ∃ c : Fin 21 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 0 := by
  classical
  let A (i : Fin 21) := G.neighborFinset i = G.neighborFinset y
  let c (i : Fin 21) := decide (A i)
  have joins (i : Fin 21) (outside : ¬ A i) : G.Adj y i := by
    by_cases eq : i = x
    · simpa [eq] using xy.symm
    · have nonedge : ¬ G.Adj x i := fun ed => outside (only i ed)
      obtain ⟨v, xv, iv⟩ := common_neighbor maximal (Ne.symm eq) nonedge
      exact (twin_adj (only v xv) i).mp iv.symm
  have different (i j : Fin 21) (edge : G.Adj i j) : c i ≠ c j := by
    by_cases ai : A i <;> by_cases aj : A j
    · have yj := (twin_adj ai j).mp edge
      have yy := (twin_adj aj y).mp yj.symm
      exact False.elim (G.irrefl yy)
    · simp [c, ai, aj]
    · simp [c, ai, aj]
    · exact False.elim (tri_false maximal.1 (joins i ai) (joins j aj) edge)
  refine ⟨c, ?_⟩
  have vanish (i j : Fin 21) :
      (if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 0 :=
    if_neg (fun h => different i j h.1 h.2)
  simp_rw [vanish]
  simp

private lemma low_neighbor_class_cut (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (maximal : Maximal (fun G : SimpleGraph (Fin 21) => G.CliqueFree 3) G)
    (x : Fin 21)
    (few : ((G.neighborFinset x).image fun i => G.neighborFinset i).card ≤ 2) :
    ∃ c : Fin 21 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 32 := by
  classical
  let S := (G.neighborFinset x).image fun v => G.neighborFinset v
  have nonempty : S.Nonempty := by
    obtain ⟨y, ne⟩ := exists_ne x
    by_cases edge : G.Adj x y
    · exact ⟨G.neighborFinset y, mem_image_of_mem _ ((G.mem_neighborFinset x _).mpr edge)⟩
    · obtain ⟨w, xw, _⟩ := common_neighbor maximal (Ne.symm ne) edge
      exact ⟨G.neighborFinset w, mem_image_of_mem _ ((G.mem_neighborFinset x _).mpr xw)⟩
  have positive := Finset.card_pos.mpr nonempty
  change S.card ≤ 2 at few
  by_cases one : S.card = 1
  · obtain ⟨A, fibers⟩ := Finset.card_eq_one.mp one
    obtain ⟨y, yIn, hy⟩ := mem_image.mp (show A ∈ S by rw [fibers]; simp)
    have only (v : Fin 21) (xv : G.Adj x v) : G.neighborFinset v = G.neighborFinset y := by
      have hx : G.neighborFinset v ∈ S :=
        mem_image_of_mem _ ((G.mem_neighborFinset x _).mpr xv)
      rw [fibers, mem_singleton] at hx
      exact hx.trans hy.symm
    obtain ⟨c, zero⟩ := one_neighbor_class G maximal ((G.mem_neighborFinset x _).mp yIn) only
    exact ⟨c, zero.trans_le (by decide)⟩
  · have two : S.card = 2 := by omega
    obtain ⟨A, B, diff, fibers⟩ := Finset.card_eq_two.mp two
    obtain ⟨y, yIn, hy⟩ := mem_image.mp (show A ∈ S by rw [fibers]; simp)
    obtain ⟨z, zIn, hz⟩ := mem_image.mp (show B ∈ S by rw [fibers]; simp)
    have distinct : G.neighborFinset y ≠ G.neighborFinset z := by simpa [hy, hz] using diff
    have only (v : Fin 21) (xv : G.Adj x v) :
        G.neighborFinset v = G.neighborFinset y ∨ G.neighborFinset v = G.neighborFinset z := by
      have hx : G.neighborFinset v ∈ S :=
        mem_image_of_mem _ ((G.mem_neighborFinset x _).mpr xv)
      simpa [fibers, hy, hz] using hx
    obtain ⟨f, hom⟩ := maps_to_cycle maximal ((G.mem_neighborFinset x _).mp yIn)
      ((G.mem_neighborFinset x _).mp zIn) distinct only
    exact cycle_cut G f hom

private lemma loss_even (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj] (c : Fin 21 → Bool) :
    ∃ k : ℕ, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 2 * k := by
  let M : SimpleGraph (Fin 21) := {
    Adj := fun i j => G.Adj i j ∧ c i = c j
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun i h => G.irrefl h.1⟩ }
  let _ : DecidableRel M.Adj := fun i j => inferInstanceAs (Decidable (G.Adj i j ∧ c i = c j))
  refine ⟨M.edgeFinset.card, ?_⟩
  rw [← M.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  rw [← M.card_neighborFinset_eq_degree, M.neighborFinset_eq_filter, card_filter]

private lemma cut_as_nonadjacent (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 21) :
    (∑ i, ∑ j, if G.Adj i j ∧ decide (G.Adj v i) = decide (G.Adj v j) then (1 : ℕ) else 0) =
      ∑ i, ∑ j, if G.Adj i j ∧ (¬ G.Adj v i ∧ ¬ G.Adj v j) then (1 : ℕ) else 0 := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases edge : G.Adj i j
  · by_cases vi : G.Adj v i <;> by_cases vj : G.Adj v j <;> simp [edge, vi, vj]
    exact False.elim (tri _ (is3Clique_triple_iff.mpr ⟨vi, vj, edge⟩))
  · simp [edge]

private lemma neither_count (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) {i j : Fin 21} (ij : G.Adj i j) :
    (∑ v : Fin 21, if ¬ G.Adj v i ∧ ¬ G.Adj v j then (1 : ℤ) else 0) =
      21 - (G.degree i : ℤ) - (G.degree j : ℤ) := by
  classical
  let N := G.neighborFinset i
  let M := G.neighborFinset j
  have disjoint : Disjoint N M := disjoint_left.mpr (fun v vn vm =>
    tri _ (is3Clique_triple_iff.mpr
      ⟨ij, (G.mem_neighborFinset i v).mp vn, (G.mem_neighborFinset j v).mp vm⟩))
  have comp : (univ.filter fun v => ¬ G.Adj v i ∧ ¬ G.Adj v j) = (N ∪ M)ᶜ := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_compl, mem_union, not_or, N, M, G.mem_neighborFinset]
    exact ⟨fun h => ⟨fun e => h.1 e.symm, fun e => h.2 e.symm⟩,
      fun h => ⟨fun e => h.1 e.symm, fun e => h.2 e.symm⟩⟩
  rw [← sum_filter, comp, sum_const, nsmul_eq_mul, mul_one]
  have parts : (N ∪ M)ᶜ.card + G.degree i + G.degree j = 21 := by
    have cap := card_le_univ (N ∪ M)
    rw [card_compl, card_union_of_disjoint disjoint, Fintype.card_fin] at *
    simp only [N, M, card_neighborFinset_eq_degree] at *
    omega
  omega

set_option maxHeartbeats 1000000 in
private lemma dense_average (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) :
    (∑ v : Fin 21, ∑ i : Fin 21, ∑ j : Fin 21,
      if G.Adj i j ∧ (¬ G.Adj v i ∧ ¬ G.Adj v j) then (1 : ℤ) else 0) =
      42 * (G.edgeFinset.card : ℤ) - 2 * ∑ v : Fin 21, (G.degree v : ℤ) ^ 2 := by
  classical
  let d (i : Fin 21) : ℤ := G.degree i
  let adj (i j : Fin 21) : ℤ := if G.Adj i j then 1 else 0
  have row (i : Fin 21) : (∑ j, adj i j) = d i := by
    unfold adj
    rw [← sum_filter, ← G.neighborFinset_eq_filter, sum_const, nsmul_eq_mul, mul_one]
    simp [d, card_neighborFinset_eq_degree]
  have dsum : (∑ i, d i) = 2 * (G.edgeFinset.card : ℤ) := by
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : ℤ)) G.sum_degrees_eq_twice_card_edges
  let val (v i j : Fin 21) := if G.Adj i j ∧ (¬ G.Adj v i ∧ ¬ G.Adj v j) then (1 : ℤ) else 0
  change (∑ v, ∑ i, ∑ j, val v i j) = 42 * (G.edgeFinset.card : ℤ) - 2 * ∑ v, d v ^ 2
  have pair (i j : Fin 21) : (∑ v, val v i j) = adj i j * (21 - d i - d j) := by
    by_cases edge : G.Adj i j
    · simpa only [val, adj, if_pos edge, edge, true_and, one_mul, d] using neither_count G tri edge
    · simp [val, adj, edge]
  have swap (i : Fin 21) : (∑ v, ∑ j, val v i j) = ∑ j, ∑ v, val v i j := sum_comm
  rw [sum_comm]
  simp_rw [swap, pair, mul_sub, sum_sub_distrib]
  have total : (∑ i, ∑ j, adj i j * 21) = 42 * (G.edgeFinset.card : ℤ) := by
    simp_rw [← sum_mul, row]
    rw [dsum]
    ring
  have square : (∑ i, ∑ j, adj i j * d i) = ∑ i, d i ^ 2 := by
    simp_rw [← sum_mul, row, pow_two]
  have swapped : (∑ i, ∑ j, adj i j * d j) = ∑ i, d i ^ 2 := by
    rw [sum_comm, ← square]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [adj, adj_comm]
  rw [total, square, swapped]
  ring

set_option maxHeartbeats 1000000 in
private lemma dense_cut (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (dense : 90 ≤ G.edgeFinset.card) :
    ∃ c : Fin 21 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 32 := by
  classical
  by_contra! all
  let d (i : Fin 21) : ℤ := G.degree i
  let m : ℤ := G.edgeFinset.card
  have low (v : Fin 21) :
      (34 : ℤ) ≤ ∑ i, ∑ j, if G.Adj i j ∧ (¬ G.Adj v i ∧ ¬ G.Adj v j) then (1 : ℤ) else 0 := by
    let c (i : Fin 21) := decide (G.Adj v i)
    have big := all c
    obtain ⟨k, hk⟩ := loss_even G c
    dsimp only [c] at hk
    change 32 < ∑ i, ∑ j, if G.Adj i j ∧ decide (G.Adj v i) = decide (G.Adj v j) then (1 : ℕ) else 0 at big
    have minLoss : 34 ≤ ∑ i, ∑ j, if G.Adj i j ∧ decide (G.Adj v i) = decide (G.Adj v j) then (1 : ℕ) else 0 := by
      omega
    rw [cut_as_nonadjacent G tri v] at minLoss
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using
      (Int.ofNat_le.mpr minLoss)
  have bigSum := sum_le_sum (s := (univ : Finset (Fin 21))) (fun v _ => low v)
  rw [dense_average G tri] at bigSum
  norm_num at bigSum
  change 714 ≤ 42 * m - 2 * ∑ v, d v ^ 2 at bigSum
  have dsum : (∑ i, d i) = 2 * m := by
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : ℤ)) G.sum_degrees_eq_twice_card_edges
  have cauchy := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 21)) (fun _ => (1 : ℤ)) d
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at cauchy
  rw [dsum] at cauchy
  norm_num at cauchy
  have mdense : 90 ≤ m := Int.ofNat_le.mpr dense
  nlinarith [mul_nonneg (show 0 ≤ 8 * m - 714 by omega) (show 0 ≤ m - 21 by omega)]

private lemma sum_nbhd_deg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, ∑ u ∈ G.neighborFinset v, G.degree u = ∑ u, G.degree u ^ 2 := by
  simp_rw [neighborFinset_eq_filter (G := G), Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  congr 1
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  congr 1
  ext w
  simp [adj_comm]

private lemma toggle_count {V : Type*} [Fintype V] [DecidableEq V] (P : Finset V → Prop) [DecidablePred P]
    (x : V) (hP : ∀ T, P (symmDiff T {x}) ↔ ¬ P T) :
    2 * ((univ : Finset (Finset V)).filter P).card = 2 ^ Fintype.card V := by
  have hAB : ((univ : Finset (Finset V)).filter P).card
      = ((univ : Finset (Finset V)).filter (fun T => ¬ P T)).card := by
    apply Finset.card_nbij' (fun S => symmDiff S {x}) (fun S => symmDiff S {x})
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [hP]
      exact not_not.mpr hS
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [hP]
      exact hS
    · intro S _
      simp [symmDiff_symmDiff_cancel_right]
    · intro S _
      simp [symmDiff_symmDiff_cancel_right]
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Finset V))) P
  rw [Finset.card_univ, Fintype.card_finset] at hsum
  omega

private lemma edge_count {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset V → Sym2 V → Prop) (hP : ∀ S u v, P S s(u, v) ↔ (u ∈ S ↔ v ∈ S))
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v x y : V) (hxy : x ≠ y)
    (hx : x ∉ G.neighborFinset u) (hx' : x ∉ G.neighborFinset v) :
    2 * ((univ : Finset (Finset V)).filter
      (fun T => P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) s(x, y))).card
      = 2 ^ Fintype.card V := by
  classical
  apply toggle_count _ x
  intro T
  have hyx : y ≠ x := hxy.symm
  simp only [hP, Finset.mem_sdiff, Finset.mem_union, Finset.mem_symmDiff, Finset.mem_singleton,
    hyx, hx, hx', not_false_eq_true, and_true, or_false, true_and, false_and, and_false,
    false_or, not_true_eq_false]
  tauto

private lemma exists_edge_cut {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finset V → Sym2 V → Prop) (hP : ∀ S u v, P S s(u, v) ↔ (u ∈ S ↔ v ∈ S))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) {u v : V}
    (huv : G.Adj u v) :
    ∃ S : Finset V, 2 * (G.edgeFinset.filter (P S)).card + G.degree u + G.degree v
      ≤ G.edgeFinset.card + 1 := by
  classical
  set N := G.neighborFinset u ∪ G.neighborFinset v with hN
  set E0 := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ N) with hE0
  set ER := G.edgeFinset.filter (fun e => ¬ ∀ x ∈ e, x ∈ N) with hER
  have hsplit : E0.card + ER.card = G.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hu : u ∈ N := by
    rw [hN, Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
    exact Or.inr huv.symm
  have hv : v ∈ N := by
    rw [hN, Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
    exact Or.inl huv
  have hNu : ∀ z, G.Adj u z → z ∈ N := fun z hz => by
    rw [hN, Finset.mem_union, mem_neighborFinset]; exact Or.inl hz
  have hNv : ∀ z, G.Adj v z → z ∈ N := fun z hz => by
    rw [hN, Finset.mem_union, mem_neighborFinset, mem_neighborFinset]; exact Or.inr hz
  have nbhd_disj (x : V) (hxu : x ∈ G.neighborFinset u) : x ∉ G.neighborFinset v := by
    intro hxv
    rw [mem_neighborFinset] at hxu hxv
    exact hG {u, v, x} (is3Clique_triple_iff.2 ⟨huv, hxu, hxv⟩)
  have hinc : G.incidenceFinset u ∪ G.incidenceFinset v ⊆ E0 := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [Finset.mem_union, mem_incidenceFinset, mem_incidenceFinset,
        mk'_mem_incidenceSet_iff, mk'_mem_incidenceSet_iff] at he
      rw [hE0, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
      rcases he with ⟨hxy, hux | huy⟩ | ⟨hxy, hvx | hvy⟩
      · subst hux
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hu
        · exact hNu _ hxy
      · subst huy
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hNu _ hxy.symm
        · exact hu
      · subst hvx
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hv
        · exact hNv _ hxy
      · subst hvy
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hNv _ hxy.symm
        · exact hv
  have hinter : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
    ext e
    rw [Finset.mem_inter, mem_incidenceFinset, mem_incidenceFinset, Finset.mem_singleton]
    have hset := G.incidenceSet_inter_incidenceSet_of_adj huv
    constructor
    · intro h
      have h' : e ∈ G.incidenceSet u ∩ G.incidenceSet v := h
      rw [hset] at h'
      exact h'
    · intro h
      have h' : e ∈ ({s(u, v)} : Set (Sym2 V)) := h
      rw [← hset] at h'
      exact h'
  have hcard : (G.incidenceFinset u ∪ G.incidenceFinset v).card + 1 = G.degree u + G.degree v := by
    have := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
    rw [hinter, Finset.card_singleton, card_incidenceFinset_eq_degree,
      card_incidenceFinset_eq_degree] at this
    exact this
  have hzero : ∀ e ∈ G.edgeFinset, (∀ x ∈ e, x ∈ N) →
      ∀ T : Finset V, ¬ P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e := by
    intro e he hall T hs
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rw [hP, Finset.mem_sdiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_union] at hs
      have hx := hall x (Sym2.mem_mk_left x y)
      have hy := hall y (Sym2.mem_mk_right x y)
      rw [hN, Finset.mem_union] at hx hy
      rcases hx with hxu | hxv
      · have hxv := nbhd_disj x hxu
        rcases hy with hyu | hyv
        · rw [mem_neighborFinset] at hxu hyu
          exact hG {u, x, y} (is3Clique_triple_iff.2 ⟨hxu, hyu, he⟩)
        · exact (fun h => h.2 hyv) (hs.1 ⟨Or.inr hxu, hxv⟩)
      · rcases hy with hyu | hyv
        · have hyv := nbhd_disj y hyu
          exact (fun h => h.2 hxv) (hs.2 ⟨Or.inr hyu, hyv⟩)
        · rw [mem_neighborFinset] at hxv hyv
          exact hG {v, x, y} (is3Clique_triple_iff.2 ⟨hxv, hyv, he⟩)
  have hcount : ∀ e ∈ G.edgeFinset,
      2 * ((univ : Finset (Finset V)).filter
        (fun T => P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e)).card
        = if (∀ x ∈ e, x ∈ N) then 0 else 2 ^ Fintype.card V := by
    intro e he
    split_ifs with hall
    · rw [Finset.filter_false_of_mem (fun T _ => hzero e he hall T)]
      simp
    · push Not at hall
      obtain ⟨x, hxe, hxN⟩ := hall
      have hspec := Sym2.other_spec hxe
      rw [← hspec] at he ⊢
      have hne : x ≠ Sym2.Mem.other hxe := by
        rw [mem_edgeFinset, mem_edgeSet] at he
        exact he.ne
      rw [hN, Finset.mem_union, not_or] at hxN
      exact edge_count P hP G u v x _ hne hxN.1 hxN.2
  have key : ∑ T : Finset V, 2 * (G.edgeFinset.filter
      (P ((T ∪ G.neighborFinset u) \ G.neighborFinset v))).card
      = ∑ T : Finset V, ER.card := by
    calc ∑ T : Finset V, 2 * (G.edgeFinset.filter
          (P ((T ∪ G.neighborFinset u) \ G.neighborFinset v))).card
        = ∑ T : Finset V, ∑ e ∈ G.edgeFinset,
            2 * (if P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e then 1 else 0) := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          rw [Finset.card_filter, Finset.mul_sum]
      _ = ∑ e ∈ G.edgeFinset, ∑ T : Finset V,
            2 * (if P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, (if (∀ x ∈ e, x ∈ N) then 0 else 2 ^ Fintype.card V) := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [← Finset.mul_sum, ← Finset.card_filter]
          exact hcount e he
      _ = ∑ T : Finset V, ER.card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, Fintype.card_finset, smul_eq_mul, smul_eq_mul, mul_comm]
  obtain ⟨T, -, hT⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty key.le
  refine ⟨(T ∪ G.neighborFinset u) \ G.neighborFinset v, ?_⟩
  have := Finset.card_le_card hinc
  omega

private lemma exists_good_edge (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (hm : 1 ≤ G.edgeFinset.card) :
    ∃ u v, G.Adj u v ∧ 4 * G.edgeFinset.card ≤ 21 * (G.degree u + G.degree v) := by
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image univ
    (fun u => ∑ w ∈ G.neighborFinset u, G.degree w) univ_nonempty
  have hS : ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w
      ≤ 21 * ∑ w ∈ G.neighborFinset u, G.degree w := by
    calc ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w
        ≤ ∑ _v : Fin 21, ∑ w ∈ G.neighborFinset u, G.degree w :=
          Finset.sum_le_sum (fun v _ => hu v (mem_univ v))
      _ = 21 * ∑ w ∈ G.neighborFinset u, G.degree w := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [sum_nbhd_deg] at hS
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 21)))
    (f := fun v => G.degree v)
  rw [sum_degrees_eq_twice_card_edges] at hcs
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_id] at hcs
  generalize hD : ∑ u, G.degree u ^ 2 = D at hS hcs
  generalize hM : G.edgeFinset.card = M at hm hcs ⊢
  by_cases hne : (G.neighborFinset u).Nonempty
  · obtain ⟨v, hv, hvmax⟩ :=
      Finset.exists_max_image (G.neighborFinset u) (fun w => G.degree w) hne
    have hSle : ∑ w ∈ G.neighborFinset u, G.degree w ≤ G.degree u * G.degree v := by
      calc ∑ w ∈ G.neighborFinset u, G.degree w
          ≤ ∑ _w ∈ G.neighborFinset u, G.degree v := Finset.sum_le_sum (fun w hw => hvmax w hw)
        _ = G.degree u * G.degree v := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
    refine ⟨u, v, (mem_neighborFinset _ _ _).1 hv, ?_⟩
    generalize hSu : ∑ w ∈ G.neighborFinset u, G.degree w = Su at hS hSle
    generalize G.degree u = a at hSle ⊢
    generalize G.degree v = b at hSle ⊢
    have key : (4 * M) * (4 * M) ≤ (21 * (a + b)) * (21 * (a + b)) := by
      have h1 : (2 * (M : ℤ)) ^ 2 ≤ 21 * (D : ℤ) := by exact_mod_cast hcs
      have h2 : (D : ℤ) ≤ 21 * (Su : ℤ) := by exact_mod_cast hS
      have h3 : (Su : ℤ) ≤ (a : ℤ) * b := by exact_mod_cast hSle
      have : (4 * (M : ℤ)) * (4 * M) ≤ (21 * ((a : ℤ) + b)) * (21 * ((a : ℤ) + b)) := by
        nlinarith [sq_nonneg ((a : ℤ) - b)]
      exact_mod_cast this
    exact Nat.mul_self_le_mul_self_iff.1 key
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hS
    have hD0 : D = 0 := by omega
    rw [hD0] at hcs
    simp at hcs
    omega

set_option maxHeartbeats 1000000 in
private lemma sparse_cut (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : G.edgeFinset.card ≤ 40) :
    ∃ c : Fin 21 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 32 := by
  classical
  by_cases e : G.edgeFinset.card = 0
  · have noedge (i j : Fin 21) : ¬ G.Adj i j := by
      intro ij
      have one := card_pos.mpr (show G.edgeFinset.Nonempty from ⟨s(i, j), mem_edgeFinset.mpr ij⟩)
      omega
    exact ⟨fun _ => false, by simp [noedge]⟩
  obtain ⟨u, v, uv, good⟩ := exists_good_edge G (by omega)
  let P (S : Finset (Fin 21)) (e : Sym2 (Fin 21)) := ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)
  have same (S : Finset (Fin 21)) (i j : Fin 21) : P S s(i, j) ↔ (i ∈ S ↔ j ∈ S) := by
    constructor
    · exact fun h => h i (Sym2.mem_mk_left i j) j (Sym2.mem_mk_right i j)
    · intro h x hx y hy
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hy with rfl | rfl
      · rfl
      · exact h
      · exact h.symm
      · rfl
  obtain ⟨S, hs⟩ := exists_edge_cut P same G tri uv
  let _ : DecidablePred (P S) := fun _ => Classical.propDecidable _
  have chargeBound : 2 * (G.edgeFinset.filter (P S)).card + G.degree u + G.degree v
      ≤ G.edgeFinset.card + 1 := hs
  have amount : (G.edgeFinset.filter (P S)).card ≤ 16 := by omega
  let c (i : Fin 21) := decide (i ∈ S)
  let H : SimpleGraph (Fin 21) := {
    Adj := fun i j => G.Adj i j ∧ c i = c j
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  let _ : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (G.Adj i j ∧ c i = c j))
  have edges : H.edgeFinset = G.edgeFinset.filter (P S) := by
    ext p
    induction p using Sym2.ind with
    | h i j =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_filter, same]
      change (G.Adj i j ∧ c i = c j) ↔ (G.Adj i j ∧ (i ∈ S ↔ j ∈ S))
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [c, hi, hj]
  have row (i : Fin 21) : (∑ j, if H.Adj i j then (1 : ℕ) else 0) = H.degree i := by
    rw [← sum_filter, ← H.neighborFinset_eq_filter]
    simp
  refine ⟨c, ?_⟩
  have whole : (∑ i, ∑ j, if H.Adj i j then (1 : ℕ) else 0) = 2 * H.edgeFinset.card := by
    simp_rw [row]
    exact H.sum_degrees_eq_twice_card_edges
  rw [edges] at whole
  change (∑ i, ∑ j, if H.Adj i j then (1 : ℕ) else 0) ≤ _
  omega

def H1 : Prop := ∀ K : SimpleGraph (Fin 21),
  Maximal (fun H : SimpleGraph (Fin 21) => H.CliqueFree 3) K →
  let loss (H : SimpleGraph (Fin 21)) (c : Fin 21 → Bool) :=
    ∑ i, ∑ j, if H.Adj i j ∧ c i = c j then (1 : ℕ) else 0
  let best (H : SimpleGraph (Fin 21)) := (univ.image (loss H)).min' (univ_nonempty.image _)
  (∀ H : SimpleGraph (Fin 21), H.CliqueFree 3 → best H ≤ best K) →
  (∀ I : Finset (Fin 21), (∀ i ∈ I, ∀ j ∈ I, ¬ K.Adj i j) → I.card ≤ 12) →
  (∀ v, 3 ≤ ((K.neighborFinset v).image fun i => K.neighborFinset i).card) →
  41 ≤ K.edgeFinset.card → K.edgeFinset.card ≤ 89 →
  (∃ v, K.degree v ≤ 8) →
  (∀ v, K.degree v ≤ 10) →
  ∃ c : Fin 21 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 32

def H2 : Prop := ∀ K : SimpleGraph (Fin 21),
  Maximal (fun H : SimpleGraph (Fin 21) => H.CliqueFree 3) K →
  let loss (H : SimpleGraph (Fin 21)) (c : Fin 21 → Bool) :=
    ∑ i, ∑ j, if H.Adj i j ∧ c i = c j then (1 : ℕ) else 0
  let best (H : SimpleGraph (Fin 21)) := (univ.image (loss H)).min' (univ_nonempty.image _)
  (∀ H : SimpleGraph (Fin 21), H.CliqueFree 3 → best H ≤ best K) →
  (∀ I : Finset (Fin 21), (∀ i ∈ I, ∀ j ∈ I, ¬ K.Adj i j) → I.card ≤ 12) →
  (∀ v, 3 ≤ ((K.neighborFinset v).image fun i => K.neighborFinset i).card) →
  41 ≤ K.edgeFinset.card → K.edgeFinset.card ≤ 89 →
  (∃ v, K.degree v ≤ 8) →
  (∀ v, K.degree v ≤ 11) → (∃ v, K.degree v = 11) →
  ∃ c : Fin 21 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 32

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2.H1 := by
  classical
  intro h₁ h₂
  apply to_global_maximal_extremizer
  intro K maximal loss best extremal
  by_cases sparse : K.edgeFinset.card ≤ 40
  · exact sparse_cut K maximal.1 sparse
  by_cases dense : 90 ≤ K.edgeFinset.card
  · exact dense_cut K maximal.1 dense
  by_cases high : ∃ v, 12 ≤ K.degree v
  · obtain ⟨v, large⟩ := high
    exact high_degree_cut K maximal.1 v large
  by_cases bigIndep : ∃ I : Finset (Fin 21), (∀ i ∈ I, ∀ j ∈ I, ¬ K.Adj i j) ∧ 13 ≤ I.card
  · obtain ⟨I, hind, hcard⟩ := bigIndep
    exact indep_cut K maximal.1 I hind hcard
  by_cases aes : ∀ v, 9 ≤ K.degree v
  · exact aes_cut K maximal.1 aes
  by_cases lowClass : ∃ v, ((K.neighborFinset v).image fun i => K.neighborFinset i).card ≤ 2
  · obtain ⟨v, few⟩ := lowClass
    exact low_neighbor_class_cut K maximal v few
  have smallIndep : ∀ I : Finset (Fin 21), (∀ i ∈ I, ∀ j ∈ I, ¬ K.Adj i j) → I.card ≤ 12 := by
    intro I hind
    by_contra! large
    exact bigIndep ⟨I, hind, by omega⟩
  have minClass (v : Fin 21) : 3 ≤ ((K.neighborFinset v).image fun i => K.neighborFinset i).card := by
    by_contra! few
    exact lowClass ⟨v, by omega⟩
  have hasSmallDeg : ∃ v, K.degree v ≤ 8 := by
    obtain ⟨v, hv⟩ := not_forall.mp aes
    exact ⟨v, by omega⟩
  have maxDeg : ∀ v, K.degree v ≤ 11 := by
    by_contra! hasLarge
    obtain ⟨v, hv⟩ := hasLarge
    exact high ⟨v, by omega⟩
  by_cases eleven : ∃ v, K.degree v = 11
  · exact h₂ K maximal extremal smallIndep minClass (by omega) (by omega) hasSmallDeg maxDeg eleven
  · refine h₁ K maximal extremal smallIndep minClass (by omega) (by omega) hasSmallDeg fun v => ?_
    have upper := maxDeg v
    have ne11 : K.degree v ≠ 11 := fun eq => eleven ⟨v, eq⟩
    omega

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H1_R1
