import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1
import Mathlib.Data.Fintype.Card

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H2.R1
-- of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H2
-- Credit: @Goodideax

/-!
# Structural degree-10 minimum-degree-3 reduction for R(4,5) = 25 (`R1.H2.R1.H2`)

In the degree-`10` neighborhood branch of `R(4, 5) = 25` where every vertex of the `10`-vertex
neighborhood `T` has internal degree `3` or `4`, the `24`-vertex host graph partitions into a
`(3, 5; 10)` graph on `T` of minimum degree at least `3` and a `(4, 4; 14)` graph on `univ \ T`.

Inside `main` we:
1. Normalize `T` and `univ \ T` via `Equiv.Perm (Fin 24)` onto the fixed blocks
   `L = {v | v.val < 10}` and `R = {v | 10 ≤ v.val}`.
2. Prove all sharp internal and crossing degree bounds across both blocks from `R(3, 4) ≤ 9`,
   `R(3, 5) ≤ 14`, and `R(4, 4) ≤ 18`:
   - every `v ∈ L` has `3 ≤ deg_L(v) ≤ 4`, `2 ≤ deg_R(v) ≤ 8`, and `6 ≤ deg(v) ≤ 12`;
   - every `u ∈ R` has `5 ≤ deg_R(u) ≤ 8`, `2 ≤ deg_L(u) ≤ 8`, and `7 ≤ deg(u) ≤ 13`.
3. Prove `four_regular_has_twin`: whenever `G[L]` is `4`-regular (`∑ v ∈ L, deg_L(v) = 40`),
   every vertex `v ∈ L` admits a distinct non-adjacent twin `w ∈ L` sharing the exact same
   internal neighborhood `L.filter (G.Adj w) = L.filter (G.Adj v)`.
4. Establish parity and range `30 ≤ ∑ v ∈ L, deg_L(v) ≤ 40` and split the `45` non-isomorphic
   `(3, 5; 10)` minimum-degree-`3` graphs across four degree-sum regimes (`H1`: `30` or `32`;
   `H2`: `34`; `H3`: `36`; `H4`: `38` or `40` with the twin decomposition at `40`).
-/

open RamseyNumbers SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1

open OMA.R_RamseyNumbers_ramsey_number_four_five_R1

/-- Sparse `(3, 5; 10)` regime with `δ ≥ 3`: internal degree sum `30` or `32` (`15` or `16` edges). -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card; s = 30 ∨ s = 32) →
    False

/-- Lower-middle `(3, 5; 10)` regime with `δ ≥ 3`: internal degree sum `34` (`17` edges, `3^6 4^4`). -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 34 →
    False

/-- Upper-middle `(3, 5; 10)` regime with `δ ≥ 3`: internal degree sum `36` (`18` edges, `3^4 4^6`). -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 36 →
    False

/-- Dense `(3, 5; 10)` regime with `δ ≥ 3`: internal degree sum `38` or `40`, with twin pairing at `40`. -/
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    (∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card
     (s = 38 ∨ s = 40) ∧
     (s = 40 → ∀ v ∈ L, ∃ w ∈ L, w ≠ v ∧ ¬ G.Adj v w ∧
       L.filter (G.Adj w) = L.filter (G.Adj v))) →
    False

lemma degree_split_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u0 x : Fin n) :
    G.degree x =
      (if G.Adj x u0 then 1 else 0) +
      ((G.neighborFinset u0).filter (G.Adj x)).card +
      ((Gᶜ.neighborFinset u0).filter (G.Adj x)).card := by
  classical
  let A := G.neighborFinset u0
  let W := Gᶜ.neighborFinset u0
  have hdis_uA : u0 ∉ A := fun h => ((G.mem_neighborFinset u0 u0).mp h).ne rfl
  have hdis_uW : u0 ∉ W := fun h => ((Gᶜ.mem_neighborFinset u0 u0).mp h).ne rfl
  have hdis_AW : Disjoint A W := by
    refine Finset.disjoint_left.mpr fun y hyA hyW => ?_
    exact ((Gᶜ.mem_neighborFinset u0 y).mp hyW).2 ((G.mem_neighborFinset u0 y).mp hyA)
  have hcover : insert u0 (A ∪ W) = Finset.univ := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true, A, W,
      SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    by_cases hy : u0 = y
    · exact Or.inl hy.symm
    · by_cases hadj : G.Adj u0 y
      · exact Or.inr (Or.inl hadj)
      · exact Or.inr (Or.inr ⟨hy, hadj⟩)
  have hN : G.neighborFinset x = (insert u0 (A ∪ W)).filter (G.Adj x) := by
    rw [hcover]
    ext y
    simp [SimpleGraph.mem_neighborFinset]
  have hdis_f : Disjoint (A.filter (G.Adj x)) (W.filter (G.Adj x)) :=
    Finset.disjoint_filter_filter hdis_AW
  rw [← G.card_neighborFinset_eq_degree, hN, Finset.filter_insert, Finset.filter_union]
  split_ifs with hxu
  · have hnot_f : u0 ∉ A.filter (G.Adj x) ∪ W.filter (G.Adj x) := by
      intro hm
      rcases Finset.mem_union.mp hm with hm1 | hm2
      · exact hdis_uA (Finset.mem_filter.mp hm1).1
      · exact hdis_uW (Finset.mem_filter.mp hm2).1
    rw [Finset.card_insert_of_notMem hnot_f, Finset.card_union_of_disjoint hdis_f]
    dsimp only [A, W]
    omega
  · rw [Finset.card_union_of_disjoint hdis_f]
    dsimp only [A, W]
    omega

private lemma bip_sum_comm {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (A W : Finset α) :
    (∑ a ∈ A, (W.filter (G.Adj a)).card) = ∑ w ∈ W, (A.filter (G.Adj w)).card := by
  calc ∑ a ∈ A, (W.filter (G.Adj a)).card
      = ∑ a ∈ A, ∑ w ∈ W, if G.Adj a w then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_filter]
    _ = ∑ w ∈ W, ∑ a ∈ A, if G.Adj a w then 1 else 0 := Finset.sum_comm
    _ = ∑ w ∈ W, ∑ a ∈ A, if G.Adj w a then 1 else 0 := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
        by_cases h : G.Adj a w
        · simp [h, h.symm]
        · have h' : ¬ G.Adj w a := fun hwa => h hwa.symm
          simp [h, h']
    _ = ∑ w ∈ W, (A.filter (G.Adj w)).card := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.card_filter]

private lemma not_adj_of_common_neighbor {n : ℕ} (Q : SimpleGraph (Fin n))
    (hTri : Q.CliqueFree 3) {u x y : Fin n} (hux : Q.Adj u x) (huy : Q.Adj u y) :
    ¬ Q.Adj x y := by
  classical
  intro hxy
  apply hTri {u, x, y}
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hux
    · exact huy
    · exact hux.symm
    · exact (hab rfl).elim
    · exact hxy
    · exact huy.symm
    · exact hxy.symm
    · exact (hab rfl).elim
  · rw [Finset.card_insert_of_notMem (by simp [hux.ne, huy.ne]),
      Finset.card_insert_of_notMem (by simp [hxy.ne]), Finset.card_singleton]

private lemma four_regular_has_twin (Q : SimpleGraph (Fin 10)) [DecidableRel Q.Adj]
    (hTri : Q.CliqueFree 3) (hInd : Qᶜ.CliqueFree 5)
    (hreg : ∀ x : Fin 10, Q.degree x = 4) (v : Fin 10) :
    ∃ w : Fin 10, w ≠ v ∧ ¬ Q.Adj v w ∧ Q.neighborFinset w = Q.neighborFinset v := by
  classical
  let A := Q.neighborFinset v
  let W := Qᶜ.neighborFinset v
  have hAcard : A.card = 4 := by rw [Q.card_neighborFinset_eq_degree, hreg v]
  have hWcard : W.card = 5 := by
    rw [Qᶜ.card_neighborFinset_eq_degree, Q.degree_compl, Fintype.card_fin, hreg v]
  have hA_indep : ∀ a ∈ A, (A.filter (Q.Adj a)).card = 0 := by
    intro a ha
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hab
    exact not_adj_of_common_neighbor Q hTri
      ((Q.mem_neighborFinset v a).mp ha) ((Q.mem_neighborFinset v b).mp hb) hab
  have hW_degA : ∀ a ∈ A, (W.filter (Q.Adj a)).card = 3 := by
    intro a ha
    have hsp := degree_split_fin Q v a
    have hav : Q.Adj a v := ((Q.mem_neighborFinset v a).mp ha).symm
    have h0 := hA_indep a ha
    change Q.degree a = (if Q.Adj a v then 1 else 0) +
      (A.filter (Q.Adj a)).card + (W.filter (Q.Adj a)).card at hsp
    rw [hreg a, if_pos hav, h0] at hsp
    omega
  have heAW : ∑ w ∈ W, (A.filter (Q.Adj w)).card = 12 := by
    rw [← bip_sum_comm Q A W]
    calc ∑ a ∈ A, (W.filter (Q.Adj a)).card
        = ∑ _a ∈ A, 3 := Finset.sum_congr rfl hW_degA
      _ = 12 := by rw [Finset.sum_const, hAcard]; rfl
  have hd_split : ∀ w ∈ W, (A.filter (Q.Adj w)).card + (W.filter (Q.Adj w)).card = 4 := by
    intro w hw
    have hsp := degree_split_fin Q v w
    have hnot : ¬ Q.Adj w v := fun hadj => ((Qᶜ.mem_neighborFinset v w).mp hw).2 hadj.symm
    change Q.degree w = (if Q.Adj w v then 1 else 0) +
      (A.filter (Q.Adj w)).card + (W.filter (Q.Adj w)).card at hsp
    rw [hreg w, if_neg hnot] at hsp
    omega
  have hsumW : ∑ w ∈ W, (W.filter (Q.Adj w)).card = 8 := by
    have htot : ∑ w ∈ W, ((A.filter (Q.Adj w)).card + (W.filter (Q.Adj w)).card) = 20 := by
      calc ∑ w ∈ W, ((A.filter (Q.Adj w)).card + (W.filter (Q.Adj w)).card)
          = ∑ _w ∈ W, 4 := Finset.sum_congr rfl hd_split
        _ = 20 := by rw [Finset.sum_const, hWcard]; rfl
    rw [Finset.sum_add_distrib, heAW] at htot
    omega
  have hex0 : ∃ w ∈ W, (W.filter (Q.Adj w)).card = 0 := by
    by_contra! hpos
    have hdW_ge1 : ∀ w ∈ W, 1 ≤ (W.filter (Q.Adj w)).card := fun w hw => Nat.pos_of_ne_zero (hpos w hw)
    have hdW_le3 : ∀ w ∈ W, (W.filter (Q.Adj w)).card ≤ 3 := by
      intro w hw
      by_contra! h4
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h4
      have hv_not_S : v ∉ S := by
        intro hvS
        have hvW : v ∈ W := (Finset.mem_filter.mp (hSsub hvS)).1
        exact ((Qᶜ.mem_neighborFinset v v).mp hvW).1 rfl
      apply hInd (insert v S)
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rw [Q.compl_adj]
        refine ⟨hxy, ?_⟩
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with hxv | hxS <;> rcases hy with hyv | hyS
        · exact (hxy (hxv.trans hyv.symm)).elim
        · rw [hxv]
          exact ((Qᶜ.mem_neighborFinset v y).mp (Finset.mem_filter.mp (hSsub hyS)).1).2
        · rw [hyv]
          exact fun hadj =>
            ((Qᶜ.mem_neighborFinset v x).mp (Finset.mem_filter.mp (hSsub hxS)).1).2 hadj.symm
        · exact not_adj_of_common_neighbor Q hTri
            (Finset.mem_filter.mp (hSsub hxS)).2 (Finset.mem_filter.mp (hSsub hyS)).2
      · rw [Finset.card_insert_of_notMem hv_not_S, hScard]
    have hdeg1_nb3 : ∀ x ∈ W, (W.filter (Q.Adj x)).card = 1 →
        ∀ y ∈ W, Q.Adj x y → (W.filter (Q.Adj y)).card = 3 := by
      intro x hx hx1 y hy hxy
      have hdisA : Disjoint (A.filter (Q.Adj x)) (A.filter (Q.Adj y)) := by
        refine Finset.disjoint_left.mpr fun a hax hay => ?_
        exact not_adj_of_common_neighbor Q hTri
          ((Finset.mem_filter.mp hax).2.symm) ((Finset.mem_filter.mp hay).2.symm) hxy
      have hsubA : A.filter (Q.Adj x) ∪ A.filter (Q.Adj y) ⊆ A :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hleA : (A.filter (Q.Adj x)).card + (A.filter (Q.Adj y)).card ≤ 4 := by
        rw [← Finset.card_union_of_disjoint hdisA, ← hAcard]
        exact Finset.card_le_card hsubA
      have hdx := hd_split x hx
      have hdy := hd_split y hy
      have hdy3 := hdW_le3 y hy
      omega
    let W1 := W.filter (fun w => (W.filter (Q.Adj w)).card = 1)
    let W2 := W.filter (fun w => (W.filter (Q.Adj w)).card = 2)
    let W3 := W.filter (fun w => (W.filter (Q.Adj w)).card = 3)
    have hcards : W1.card + W2.card + W3.card = 5 := by
      calc W1.card + W2.card + W3.card
          = (∑ w ∈ W, if (W.filter (Q.Adj w)).card = 1 then 1 else 0) +
            (∑ w ∈ W, if (W.filter (Q.Adj w)).card = 2 then 1 else 0) +
            (∑ w ∈ W, if (W.filter (Q.Adj w)).card = 3 then 1 else 0) := by
              simp only [W1, W2, W3, Finset.card_filter]
        _ = ∑ w ∈ W, ((if (W.filter (Q.Adj w)).card = 1 then 1 else 0) +
              (if (W.filter (Q.Adj w)).card = 2 then 1 else 0) +
              (if (W.filter (Q.Adj w)).card = 3 then 1 else 0)) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = ∑ _w ∈ W, 1 := by
              refine Finset.sum_congr rfl fun w hw => ?_
              have hlo := hdW_ge1 w hw
              have hhi := hdW_le3 w hw
              rcases (show (W.filter (Q.Adj w)).card = 1 ∨
                (W.filter (Q.Adj w)).card = 2 ∨ (W.filter (Q.Adj w)).card = 3 by omega) with h | h | h <;>
                simp [h]
        _ = 5 := by rw [Finset.sum_const, hWcard]; rfl
    have hweights : W1.card + 2 * W2.card + 3 * W3.card = 8 := by
      rw [← hsumW]
      calc W1.card + 2 * W2.card + 3 * W3.card
          = (∑ w ∈ W, if (W.filter (Q.Adj w)).card = 1 then 1 else 0) +
            2 * (∑ w ∈ W, if (W.filter (Q.Adj w)).card = 2 then 1 else 0) +
            3 * (∑ w ∈ W, if (W.filter (Q.Adj w)).card = 3 then 1 else 0) := by
              simp only [W1, W2, W3, Finset.card_filter]
        _ = ∑ w ∈ W, ((if (W.filter (Q.Adj w)).card = 1 then 1 else 0) +
              2 * (if (W.filter (Q.Adj w)).card = 2 then 1 else 0) +
              3 * (if (W.filter (Q.Adj w)).card = 3 then 1 else 0)) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = ∑ w ∈ W, (W.filter (Q.Adj w)).card := by
              refine Finset.sum_congr rfl fun w hw => ?_
              have hlo := hdW_ge1 w hw
              have hhi := hdW_le3 w hw
              rcases (show (W.filter (Q.Adj w)).card = 1 ∨
                (W.filter (Q.Adj w)).card = 2 ∨ (W.filter (Q.Adj w)).card = 3 by omega) with h | h | h <;>
                simp [h]
    rcases (show (W3.card = 0 ∧ W1.card = 2) ∨ (W3.card = 1 ∧ W2.card = 1) by omega) with
      ⟨h3_0, h1_2⟩ | ⟨h3_1, h2_1⟩
    · obtain ⟨x, hx1⟩ := Finset.card_pos.mp (by omega : 0 < W1.card)
      obtain ⟨hxW, hdx1⟩ := Finset.mem_filter.mp hx1
      obtain ⟨y, hyf⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (Q.Adj x)).card)
      obtain ⟨hyW, hxy⟩ := Finset.mem_filter.mp hyf
      have hdy3 := hdeg1_nb3 x hxW hdx1 y hyW hxy
      have hy3 : y ∈ W3 := Finset.mem_filter.mpr ⟨hyW, hdy3⟩
      have hpos3 : 0 < W3.card := Finset.card_pos.mpr ⟨y, hy3⟩
      omega
    · obtain ⟨z, hz2⟩ := Finset.card_pos.mp (by omega : 0 < W2.card)
      obtain ⟨hzW, hdz2⟩ := Finset.mem_filter.mp hz2
      have hsub3 : W.filter (Q.Adj z) ⊆ W3 := by
        intro u hu
        obtain ⟨huW, hzu⟩ := Finset.mem_filter.mp hu
        have hlo := hdW_ge1 u huW
        have hhi := hdW_le3 u huW
        have hne1 : (W.filter (Q.Adj u)).card ≠ 1 := by
          intro hu1
          have hdz3 := hdeg1_nb3 u huW hu1 z hzW hzu.symm
          omega
        have hne2 : (W.filter (Q.Adj u)).card ≠ 2 := by
          intro hu2
          have hu_mem2 : u ∈ W2 := Finset.mem_filter.mpr ⟨huW, hu2⟩
          have huz : u = z := Finset.card_le_one.mp (by omega : W2.card ≤ 1) u hu_mem2 z hz2
          exact hzu.ne huz.symm
        exact Finset.mem_filter.mpr ⟨huW, by omega⟩
      have hle1 : (W.filter (Q.Adj z)).card ≤ W3.card := Finset.card_le_card hsub3
      omega
  obtain ⟨w, hwW, hw0⟩ := hex0
  have hwv_ne : w ≠ v := ((Qᶜ.mem_neighborFinset v w).mp hwW).1.symm
  have hwv_nadj : ¬ Q.Adj v w := ((Qᶜ.mem_neighborFinset v w).mp hwW).2
  have hAw4 : (A.filter (Q.Adj w)).card = 4 := by
    have := hd_split w hwW
    omega
  have hsub1 : A.filter (Q.Adj w) ⊆ Q.neighborFinset w := by
    intro a ha
    exact (Q.mem_neighborFinset w a).mpr (Finset.mem_filter.mp ha).2
  have heq1 : A.filter (Q.Adj w) = Q.neighborFinset w := by
    apply Finset.eq_of_subset_of_card_le hsub1
    rw [Q.card_neighborFinset_eq_degree, hreg w, hAw4]
  have heq2 : A.filter (Q.Adj w) = A := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [hAcard, hAw4]
  exact ⟨w, hwv_ne, hwv_nadj, heq1.symm.trans heq2⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 h4 H0 hK4_0 hI5_0 T hT noTri0 out0 _hcross0 hdeg0
  let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
  let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  have hL_card : L.card = 10 := by decide
  have hTc_card : (Finset.univ.filter (fun v : Fin 24 => v ∉ T)).card = 14 := by
    have h1' := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 24))) (p := (· ∈ T))
    have h2' : (Finset.univ.filter (fun v : Fin 24 => v ∈ T)) = T := by ext v; simp
    rw [h2', hT, Finset.card_univ, Fintype.card_fin] at h1'
    omega
  have hLc_card : (Finset.univ.filter (fun v : Fin 24 => ¬ v.val < 10)).card = 14 := by decide
  have eL_card : Fintype.card {v : Fin 24 // v.val < 10} = Fintype.card {v : Fin 24 // v ∈ T} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hL_card]
    have : Finset.univ.filter (fun v : Fin 24 => v ∈ T) = T := by ext v; simp
    rw [this, hT]
  have eR_card : Fintype.card {v : Fin 24 // ¬ v.val < 10} = Fintype.card {v : Fin 24 // v ∉ T} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hLc_card, hTc_card]
  let eL := Fintype.equivOfCardEq eL_card
  let eR := Fintype.equivOfCardEq eR_card
  let σ : Fin 24 ≃ Fin 24 :=
    (Equiv.sumCompl (fun v : Fin 24 => v.val < 10)).symm.trans
      ((eL.sumCongr eR).trans (Equiv.sumCompl (fun v : Fin 24 => v ∈ T)))
  have hσ_mem (v : Fin 24) : σ v ∈ T ↔ v.val < 10 := by
    dsimp [σ]
    by_cases hv : v.val < 10
    · simp [hv, (eL ⟨v, hv⟩).2]
    · simp [hv, (eR ⟨v, hv⟩).2]
  let G := H0.comap σ
  let embG : G ↪g H0 := SimpleGraph.Embedding.comap σ.toEmbedding H0
  let embGc : Gᶜ ↪g H0ᶜ := SimpleGraph.Embedding.complEquiv embG
  have hK4 : G.CliqueFree 4 := CliqueFree.comap embG.isContained hK4_0
  have hI5 : Gᶜ.CliqueFree 5 := CliqueFree.comap embGc.isContained hI5_0
  have noTriL : ∀ S ⊆ L, ¬ G.IsNClique 3 S := by
    intro S hSL hs
    apply noTri0 (S.map σ.toEmbedding)
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      exact (hσ_mem v).mpr (Finset.mem_filter.mp (hSL hv)).2
    · exact map_clique embG hs
  have outR : ∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S := by
    intro S hSR hs
    apply out0 (S.map σ.toEmbedding)
    · refine Finset.disjoint_left.mpr fun x hxS hxT => ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hxS
      have hv10 : 10 ≤ v.val := (Finset.mem_filter.mp (hSR hv)).2
      have hvlt : v.val < 10 := (hσ_mem v).mp hxT
      omega
    · exact map_clique embGc hs
  have hdegL : ∀ v ∈ L, 3 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4 := by
    intro v hv
    have hvT : σ v ∈ T := (hσ_mem v).mpr (Finset.mem_filter.mp hv).2
    have hmap_eq : (L.filter (G.Adj v)).map σ.toEmbedding = T.filter (H0.Adj (σ v)) := by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, L, Finset.mem_univ,
        true_and, G, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨w, ⟨hw10, hadj⟩, rfl⟩
        exact ⟨(hσ_mem w).mpr hw10, hadj⟩
      · rintro ⟨hyT, hadj⟩
        refine ⟨σ.symm y, ⟨?_, ?_⟩, σ.apply_symm_apply y⟩
        · exact (hσ_mem (σ.symm y)).mp (by simpa using hyT)
        · simpa using hadj
    rw [← Finset.card_map σ.toEmbedding, hmap_eq]
    exact hdeg0 (σ v) hvT
  let embL : Fin 10 ↪ Fin 24 := Fin.castAddEmb 14
  let embR : Fin 14 ↪ Fin 24 := Fin.natAddEmb 10
  have hmapL : Finset.univ.map embL = L := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, L, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      exact i.isLt
    · intro hv
      exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
  have hmapR : Finset.univ.map embR = R := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and, R, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      change 10 ≤ 10 + i.val
      omega
    · intro hv
      refine ⟨⟨v.val - 10, by omega⟩, Fin.ext ?_⟩
      change 10 + (v.val - 10) = v.val
      omega
  let Q := G.comap embL
  let eqL : Q ↪g G := SimpleGraph.Embedding.comap embL G
  let eqLc : Qᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv eqL
  have hQTri : Q.CliqueFree 3 := by
    intro t ht
    apply noTriL (t.map embL)
    · rw [← hmapL]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
    · exact map_clique eqL ht
  have hQInd : Qᶜ.CliqueFree 5 := CliqueFree.comap eqLc.isContained hI5
  have hQnb (i : Fin 10) : (Q.neighborFinset i).map embL = L.filter (G.Adj (embL i)) := by
    ext v
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Q,
      SimpleGraph.comap_adj]
    constructor
    · rintro ⟨j, hij, rfl⟩
      rw [← hmapL]
      exact ⟨Finset.mem_map_of_mem embL (Finset.mem_univ j), hij⟩
    · rintro ⟨hvL, hadj⟩
      rw [← hmapL] at hvL
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvL
      exact ⟨j, hadj, rfl⟩
  have hQdeg_eq (i : Fin 10) : (L.filter (G.Adj (embL i))).card = Q.degree i := by
    rw [← Q.card_neighborFinset_eq_degree, ← hQnb i, Finset.card_map]
  let P := G.comap embR
  let eqR : P ↪g G := SimpleGraph.Embedding.comap embR G
  let eqRc : Pᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv eqR
  have hPK4 : P.CliqueFree 4 := CliqueFree.comap eqR.isContained hK4
  have hPI4 : Pᶜ.CliqueFree 4 := by
    intro t ht
    apply outR (t.map embR)
    · rw [← hmapR]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
    · exact map_clique eqRc ht
  have hPdeg_eq (i : Fin 14) : (R.filter (G.Adj (embR i))).card = P.degree i := by
    rw [← P.card_neighborFinset_eq_degree]
    have hm : (P.neighborFinset i).map embR = R.filter (G.Adj (embR i)) := by
      ext v
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter, P,
        SimpleGraph.comap_adj]
      constructor
      · rintro ⟨j, hij, rfl⟩
        rw [← hmapR]
        exact ⟨Finset.mem_map_of_mem embR (Finset.mem_univ j), hij⟩
      · rintro ⟨hvR, hadj⟩
        rw [← hmapR] at hvR
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvR
        exact ⟨j, hadj, rfl⟩
    rw [← hm, Finset.card_map]
  have hdegR : ∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8 := by
    intro u hu
    rw [← hmapR] at hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    rw [hPdeg_eq i]
    have nine_sym := (IsGraphRamsey.symm 9 3 4).mp nine_works
    have h1' := nonneighbors_lt nine_sym P hPK4 hPI4 i
    have h2' := nonneighbors_lt nine_sym Pᶜ hPI4 (by simpa using hPK4 : Pᶜᶜ.CliqueFree 4) i
    rw [P.degree_compl, Fintype.card_fin] at h1'
    rw [Pᶜ.degree_compl, P.degree_compl, Fintype.card_fin] at h2'
    omega
  have hdisLR : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun v hvL hvR => ?_
    have h1' := (Finset.mem_filter.mp hvL).2
    have h2' := (Finset.mem_filter.mp hvR).2
    omega
  have hunivLR : L ∪ R = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, L, R, Finset.mem_filter, true_and]
    omega
  have hdeg_total (v : Fin 24) :
      G.degree v = (L.filter (G.Adj v)).card + (R.filter (G.Adj v)).card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hm : G.neighborFinset v = (L ∪ R).filter (G.Adj v) := by
      rw [hunivLR]
      ext x
      simp [SimpleGraph.mem_neighborFinset]
    rw [hm, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisLR)]
  have hG_deg_bounds (v : Fin 24) : 6 ≤ G.degree v ∧ G.degree v ≤ 13 := by
    have hlo := nonneighbors_lt eighteen_works G hK4 hI5 v
    have hhi := nonneighbors_lt ((IsGraphRamsey.symm 14 3 5).mp fourteen_works)
      Gᶜ hI5 (by simpa using hK4 : Gᶜᶜ.CliqueFree 4) v
    rw [G.degree_compl, Fintype.card_fin] at hlo
    rw [Gᶜ.degree_compl, G.degree_compl, Fintype.card_fin] at hhi
    omega
  have hcrossL : ∀ v ∈ L,
      2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v := by
    intro v hv
    have hdL := hdegL v hv
    have hdT := hdeg_total v
    have hgb := hG_deg_bounds v
    have hle8 : (R.filter (G.Adj v)).card ≤ 8 := by
      by_contra! h9
      obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
        (α := Fin 9) (s := R.filter (G.Adj v)) (by rw [Fintype.card_fin]; omega)
      let N9 := G.comap f
      let e9 : N9 ↪g G := SimpleGraph.Embedding.comap f G
      let ec9 : N9ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e9
      apply nine_works N9
      refine ⟨?_, ?_⟩
      · intro S hS
        have hm := map_clique e9 hS
        apply hK4 _ (hm.insert (a := v) ?_)
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).2
      · intro S hS
        apply outR (S.map f)
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
          exact (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).1
        · exact map_clique ec9 hS
    exact ⟨by omega, hle8, hgb.1⟩
  have hcrossR : ∀ u ∈ R,
      2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13 := by
    intro u hu
    have hdR := hdegR u hu
    have hdT := hdeg_total u
    have hgb := hG_deg_bounds u
    have hge2 : 2 ≤ (L.filter (G.Adj u)).card := by
      by_contra! hlt2
      have hpart := Finset.card_filter_add_card_filter_not (s := L) (p := G.Adj u)
      have h9 : 9 ≤ (L.filter (fun v => ¬ G.Adj u v)).card := by omega
      obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
        (α := Fin 9) (s := L.filter (fun v => ¬ G.Adj u v)) (by simpa using h9)
      let M9 := G.comap f
      let e9 : M9 ↪g G := SimpleGraph.Embedding.comap f G
      let ec9 : M9ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e9
      apply nine_works M9
      refine ⟨?_, ?_⟩
      · intro S hS
        apply noTriL (S.map f)
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
          exact (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).1
        · exact map_clique e9 hS
      · intro S hS
        have hm := map_clique ec9 hS
        apply hI5 _ (hm.insert (a := u) ?_)
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        have hmem := Finset.mem_filter.mp (hf ⟨i, rfl⟩)
        have hne : u ≠ f i := by
          intro heq
          rw [← heq] at hmem
          exact Finset.disjoint_left.mp hdisLR hmem.1 hu
        exact (G.compl_adj u (f i)).mpr ⟨hne, hmem.2⟩
    exact ⟨hge2, by omega, by omega, hgb.2⟩
  have hsumL_eq : (∑ v ∈ L, (L.filter (G.Adj v)).card) = ∑ i : Fin 10, Q.degree i := by
    rw [← hmapL, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => hQdeg_eq i
  have hge30 : 30 ≤ ∑ v ∈ L, (L.filter (G.Adj v)).card := by
    calc 30 = ∑ _v ∈ L, 3 := by rw [Finset.sum_const, hL_card]; rfl
      _ ≤ ∑ v ∈ L, (L.filter (G.Adj v)).card := Finset.sum_le_sum fun v hv => (hdegL v hv).1
  have hle40 : ∑ v ∈ L, (L.filter (G.Adj v)).card ≤ 40 := by
    calc ∑ v ∈ L, (L.filter (G.Adj v)).card
        ≤ ∑ _v ∈ L, 4 := Finset.sum_le_sum fun v hv => (hdegL v hv).2
      _ = 40 := by rw [Finset.sum_const, hL_card]; rfl
  have hevenL : ∑ v ∈ L, (L.filter (G.Adj v)).card = 2 * Q.edgeFinset.card := by
    rw [hsumL_eq]
    exact Q.sum_degrees_eq_twice_card_edges
  have htwin40 : (∑ v ∈ L, (L.filter (G.Adj v)).card) = 40 →
      ∀ v ∈ L, ∃ w ∈ L, w ≠ v ∧ ¬ G.Adj v w ∧
        L.filter (G.Adj w) = L.filter (G.Adj v) := by
    intro hs40 v hv
    have hQsum40 : ∑ i : Fin 10, Q.degree i = 40 := by rwa [← hsumL_eq]
    have hQle4 (i : Fin 10) : Q.degree i ≤ 4 := by
      rw [← hQdeg_eq i]
      exact (hdegL (embL i) (by rw [← hmapL]; exact Finset.mem_map_of_mem embL (Finset.mem_univ i))).2
    have hQreg (i : Fin 10) : Q.degree i = 4 := by
      by_contra hne
      have hlt4 : Q.degree i ≤ 3 := by have := hQle4 i; omega
      have hsub := Finset.sum_erase_add (s := Finset.univ) (f := fun x : Fin 10 => Q.degree x)
        (Finset.mem_univ i)
      have herase : ∑ x ∈ Finset.univ.erase i, Q.degree x ≤ 36 := by
        have hcard_er : (Finset.univ.erase i).card = 9 := by simp
        calc ∑ x ∈ Finset.univ.erase i, Q.degree x
            ≤ ∑ _x ∈ Finset.univ.erase i, 4 := Finset.sum_le_sum fun x _ => hQle4 x
          _ = 36 := by rw [Finset.sum_const, hcard_er]; rfl
      omega
    rw [← hmapL] at hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨j, hji_ne, hij_nadj, hnb_eq⟩ := four_regular_has_twin Q hQTri hQInd hQreg i
    refine ⟨embL j, ?_, fun heq => hji_ne (embL.injective heq), hij_nadj, ?_⟩
    · rw [← hmapL]
      exact Finset.mem_map_of_mem embL (Finset.mem_univ j)
    · rw [← hQnb j, ← hQnb i, hnb_eq]
  let s := ∑ v ∈ L, (L.filter (G.Adj v)).card
  have hcases : (s = 30 ∨ s = 32) ∨ s = 34 ∨ s = 36 ∨ (s = 38 ∨ s = 40) := by
    dsimp only [s]
    omega
  rcases hcases with hc1 | hc2 | hc3 | hc4
  · exact @h1 G _ hK4 hI5 noTriL outR hdegL hcrossL hdegR hcrossR hc1
  · exact @h2 G _ hK4 hI5 noTriL outR hdegL hcrossL hdegR hcrossR hc2
  · exact @h3 G _ hK4 hI5 noTriL outR hdegL hcrossL hdegR hcrossR hc3
  · exact @h4 G _ hK4 hI5 noTriL outR hdegL hcrossL hdegR hcrossR ⟨hc4, htwin40⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1
