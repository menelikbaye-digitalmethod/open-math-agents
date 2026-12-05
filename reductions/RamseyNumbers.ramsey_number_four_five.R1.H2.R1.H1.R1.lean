import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1
-- of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1
-- Credit: @Goodideax

/-!
# Structural low-degree neighborhood reduction for R(4,5) = 25 (`R1.H2.R1.H1`)

In the degree-`10` neighborhood branch of `R(4, 5) = 25` where the `10`-vertex neighborhood `T`
contains a vertex of internal degree `1` or `2`, we split on whether `T` has minimum internal
degree `1` (`H1`) or minimum internal degree `2` (`H2`, `H3`, `H4`) and break vertex symmetry
inside `T` via fiber-preserving permutations on `Fin 24`:

1. **Internal degree `1` (`H1`, `28` non-isomorphic `(3, 5; 10)` graphs):**
   Pin the degree-`1` pivot to `0`, its unique `T`-neighbor to `1`, its `8` non-neighbors in `T`
   to `M8 = {2..9}`, and `univ \ T` to `R = {10..23}`. Prove `5 ≤ deg_R(0) ≤ 8`, prove that
   `G[M8]` is a `(3, 4; 8)` graph with `2 ≤ deg_M8(x) ≤ 3`, and prove
   `20 ≤ ∑ x ∈ M8, deg_M8(x) ≤ 24` (ruling out all `≤ 9`-edge `8`-vertex subgraphs).
2. **Minimum internal degree `2` (`H2..H4`, `240` non-isomorphic `(3, 5; 10)` graphs):**
   Pin a degree-`2` pivot to `0`, its two non-adjacent `T`-neighbors to `{1, 2}`, its `7`
   non-neighbors in `T` to `M7 = {3..9}`, and `univ \ T` to `R = {10..23}`. Prove `4 ≤ deg_R(0) ≤ 8`,
   `1 ≤ deg_M7(x) ≤ 3` on `M7`, sharp crossing bounds across `L` and `R`, and prove
   `20 ≤ ∑ v ∈ L, deg_L(v) ≤ 36` (eliminating `s = 38` via `∑ x ∈ M7, deg_M7(x) ≤ 20`),
   partitioning `{20..36}` into three balanced regimes (`H2`: `20..28`, `93` graphs;
   `H3`: `30`, `76` graphs; `H4`: `32..36`, `71` graphs).
-/

open RamseyNumbers SimpleGraph Finset

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1

open OMA.R_RamseyNumbers_ramsey_number_four_five_R1

/-- Internal-degree-`1` regime (`28` graphs), with pivot `0` adjacent to `1` and `(3, 4; 8)` core `M8 = {2..9}`. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M8 := Finset.univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → (∀ x ∈ M8, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (5 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3) →
    (20 ≤ ∑ x ∈ M8, (M8.filter (G.Adj x)).card ∧ ∑ x ∈ M8, (M8.filter (G.Adj x)).card ≤ 24) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    False

/-- Sparse minimum-degree-`2` regime (`93` graphs): internal degree sum in `{20, 22, 24, 26, 28}`. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (4 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card
     s = 20 ∨ s = 22 ∨ s = 24 ∨ s = 26 ∨ s = 28) →
    False

/-- Middle minimum-degree-`2` regime (`76` graphs): internal degree sum `30` (`15` edges). -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (4 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (∑ v ∈ L, (L.filter (G.Adj v)).card) = 30 →
    False

/-- Dense minimum-degree-`2` regime (`71` graphs): internal degree sum in `{32, 34, 36}`. -/
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ S ⊆ L, ¬ G.IsNClique 3 S) →
    (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
    G.Adj 0 1 → G.Adj 0 2 → ¬ G.Adj 1 2 → (∀ x ∈ M7, ¬ G.Adj 0 x) →
    (∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4) →
    (4 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8) →
    (∀ v ∈ L, 2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) →
    (∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3) →
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) →
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) →
    (let s := ∑ v ∈ L, (L.filter (G.Adj v)).card; s = 32 ∨ s = 34 ∨ s = 36) →
    False

lemma five_two_regular (S : SimpleGraph (Fin 5)) [DecidableRel S.Adj]
    (hTri : S.CliqueFree 3) (hInd : Sᶜ.CliqueFree 3) (x : Fin 5) :
    S.degree x = 2 := by
  have h1 := degree_lt S hTri hInd x
  have h2 := degree_lt Sᶜ hInd (by simpa using hTri : Sᶜᶜ.CliqueFree 3) x
  rw [S.degree_compl, Fintype.card_fin] at h2
  omega

private lemma align_colors {n k : ℕ} (f g : Fin n → Fin k)
    (counts : ∀ a : Fin k, (Finset.univ.filter fun i => f i = a).card =
      (Finset.univ.filter fun i => g i = a).card) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, f (e i) = g i := by
  classical
  let fiber (h : Fin n → Fin k) (a : Fin k) :
      {i // h i = a} ≃ ↥(Finset.univ.filter fun i => h i = a) :=
    Equiv.subtypeEquivProp (funext fun i => propext (by simp))
  let matched (a : Fin k) : {i // g i = a} ≃ {i // f i = a} :=
    (fiber g a).trans ((Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, counts])).trans (fiber f a).symm)
  let e := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight matched).trans (Equiv.sigmaFiberEquiv f))
  exact ⟨e, fun i => (matched (g i) ⟨i, rfl⟩).property⟩

private lemma degree_split_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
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

private lemma eight_degree_sum_ge_twenty (M : SimpleGraph (Fin 8)) [DecidableRel M.Adj]
    (hTri : M.CliqueFree 3) (hInd : Mᶜ.CliqueFree 4) :
    20 ≤ ∑ v : Fin 8, M.degree v := by
  classical
  have hdeg (v : Fin 8) : 2 ≤ M.degree v ∧ M.degree v ≤ 3 := by
    have h1 := degree_lt M hTri hInd v
    have h2 := nonneighbors_lt six_works M hTri hInd v
    rw [M.degree_compl, Fintype.card_fin] at h2
    omega
  have heven := M.sum_degrees_eq_twice_card_edges
  by_contra! hlt
  have hle18 : ∑ v : Fin 8, M.degree v ≤ 18 := by omega
  have hex2 : ∃ u0 : Fin 8, M.degree u0 = 2 := by
    by_contra! hall
    have h3 : ∀ v : Fin 8, 3 ≤ M.degree v := fun v => by have := hdeg v; have := hall v; omega
    have h24 : 24 ≤ ∑ v : Fin 8, M.degree v := by
      calc 24 = ∑ _v : Fin 8, 3 := by decide
        _ ≤ ∑ v : Fin 8, M.degree v := Finset.sum_le_sum fun v _ => h3 v
    omega
  obtain ⟨u0, hu0⟩ := hex2
  let A := M.neighborFinset u0
  let W := Mᶜ.neighborFinset u0
  have hAcard : A.card = 2 := by rw [M.card_neighborFinset_eq_degree, hu0]
  have hWcard : W.card = 5 := by
    rw [Mᶜ.card_neighborFinset_eq_degree, M.degree_compl, Fintype.card_fin, hu0]
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 5) (s := W) (by rw [Fintype.card_fin, hWcard])
  have hf_eq : Finset.univ.map f = W := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact hf ⟨i, rfl⟩
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hWcard]
  let S := M.comap f
  let eS : S ↪g M := SimpleGraph.Embedding.comap f M
  let ecS : Sᶜ ↪g Mᶜ := SimpleGraph.Embedding.complEquiv eS
  have hSTri : S.CliqueFree 3 := CliqueFree.comap eS.isContained hTri
  have hSInd : Sᶜ.CliqueFree 3 := by
    intro t ht
    have hmap := map_clique ecS ht
    apply hInd _ (hmap.insert (a := u0) ?_)
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact (Mᶜ.mem_neighborFinset u0 (f i)).mp (hf ⟨i, rfl⟩)
  have hSdeg2 (i : Fin 5) : S.degree i = 2 := five_two_regular S hSTri hSInd i
  have hWdeg2 (i : Fin 5) : (W.filter (M.Adj (f i))).card = 2 := by
    rw [← hSdeg2 i, ← S.card_neighborFinset_eq_degree]
    have hmapW : (S.neighborFinset i).map f = W.filter (M.Adj (f i)) := by
      ext y
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter, S,
        SimpleGraph.comap_adj]
      constructor
      · rintro ⟨j, hij, rfl⟩
        exact ⟨hf ⟨j, rfl⟩, hij⟩
      · rintro ⟨hyW, hadj⟩
        rw [← hf_eq] at hyW
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hyW
        exact ⟨j, hadj, rfl⟩
    rw [← hmapW, Finset.card_map]
  have hWdeg2' : ∀ w ∈ W, (W.filter (M.Adj w)).card = 2 := by
    intro w hw
    rw [← hf_eq] at hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
    exact hWdeg2 i
  have hA_indep : ∀ a ∈ A, (A.filter (M.Adj a)).card = 0 := by
    intro a ha
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hab
    have hau : M.Adj u0 a := (M.mem_neighborFinset u0 a).mp ha
    have hbu : M.Adj u0 b := (M.mem_neighborFinset u0 b).mp hb
    apply hTri {u0, a, b}
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hau
      · exact hbu
      · exact hau.symm
      · exact (hxy rfl).elim
      · exact hab
      · exact hbu.symm
      · exact hab.symm
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp [hau.ne, hbu.ne]),
        Finset.card_insert_of_notMem (by simp [hab.ne]), Finset.card_singleton]
  have hdis_uA : u0 ∉ A := fun h => ((M.mem_neighborFinset u0 u0).mp h).ne rfl
  have hdis_uW : u0 ∉ W := fun h => ((Mᶜ.mem_neighborFinset u0 u0).mp h).ne rfl
  have hdis_AW : Disjoint A W := by
    refine Finset.disjoint_left.mpr fun y hyA hyW => ?_
    exact ((Mᶜ.mem_neighborFinset u0 y).mp hyW).2 ((M.mem_neighborFinset u0 y).mp hyA)
  have hcover : insert u0 (A ∪ W) = Finset.univ := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true, A, W,
      SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
    by_cases hy : u0 = y
    · exact Or.inl hy.symm
    · by_cases hadj : M.Adj u0 y
      · exact Or.inr (Or.inl hadj)
      · exact Or.inr (Or.inr ⟨hy, hadj⟩)
  have hsum_all : ∑ x : Fin 8, M.degree x =
      M.degree u0 + ∑ a ∈ A, M.degree a + ∑ w ∈ W, M.degree w := by
    rw [← hcover, Finset.sum_insert (by
        intro hm
        rcases Finset.mem_union.mp hm with hm1 | hm2
        · exact hdis_uA hm1
        · exact hdis_uW hm2),
      Finset.sum_union hdis_AW]
    omega
  have hsumA : ∑ a ∈ A, M.degree a = 2 + ∑ a ∈ A, (W.filter (M.Adj a)).card := by
    have h1 : ∑ a ∈ A, M.degree a = ∑ a ∈ A, (1 + (W.filter (M.Adj a)).card) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hsp := degree_split_fin M u0 a
      have hau : M.Adj a u0 := ((M.mem_neighborFinset u0 a).mp ha).symm
      have h0 := hA_indep a ha
      change M.degree a = (if M.Adj a u0 then 1 else 0) +
        (A.filter (M.Adj a)).card + (W.filter (M.Adj a)).card at hsp
      rw [if_pos hau, h0] at hsp
      omega
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, hAcard]
    rfl
  have hsumW : ∑ w ∈ W, M.degree w = 10 + ∑ w ∈ W, (A.filter (M.Adj w)).card := by
    have h1 : ∑ w ∈ W, M.degree w = ∑ w ∈ W, (2 + (A.filter (M.Adj w)).card) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hsp := degree_split_fin M u0 w
      have hnot : ¬ M.Adj w u0 := fun hadj =>
        ((Mᶜ.mem_neighborFinset u0 w).mp hw).2 hadj.symm
      have hw2 := hWdeg2' w hw
      change M.degree w = (if M.Adj w u0 then 1 else 0) +
        (A.filter (M.Adj w)).card + (W.filter (M.Adj w)).card at hsp
      rw [if_neg hnot, hw2] at hsp
      omega
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, hWcard]
    rfl
  have heAW_le : ∑ w ∈ W, (A.filter (M.Adj w)).card ≤ 2 := by
    have heq := bip_sum_comm M A W
    omega
  let bad := W.filter (fun w => 1 ≤ (A.filter (M.Adj w)).card)
  have hbad_le : bad.card ≤ 2 := by
    have hle : bad.card ≤ ∑ w ∈ W, (A.filter (M.Adj w)).card := by
      calc bad.card = ∑ _w ∈ bad, 1 := by simp
        _ ≤ ∑ w ∈ bad, (A.filter (M.Adj w)).card :=
          Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
        _ ≤ ∑ w ∈ W, (A.filter (M.Adj w)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hgood_ge : 3 ≤ (W \ bad).card := by
    have hsub : bad ⊆ W := Finset.filter_subset _ _
    have hcard : (W \ bad).card + bad.card = W.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
    omega
  obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq hgood_ge
  have hnot_clique : ¬ M.IsClique (Z : Set (Fin 8)) := fun hcl => hTri Z ⟨hcl, hZcard⟩
  unfold SimpleGraph.IsClique Set.Pairwise at hnot_clique
  push Not at hnot_clique
  obtain ⟨p, hpZ, q, hqZ, hpq_ne, hpq_nadj⟩ := hnot_clique
  have hp_good := Finset.mem_sdiff.mp (hZsub hpZ)
  have hq_good := Finset.mem_sdiff.mp (hZsub hqZ)
  have hp_noA : ∀ a ∈ A, ¬ M.Adj a p := by
    intro a ha hap
    have h1 : 1 ≤ (A.filter (M.Adj p)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hap.symm⟩⟩
    exact hp_good.2 (Finset.mem_filter.mpr ⟨hp_good.1, h1⟩)
  have hq_noA : ∀ a ∈ A, ¬ M.Adj a q := by
    intro a ha haq
    have h1 : 1 ≤ (A.filter (M.Adj q)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, haq.symm⟩⟩
    exact hq_good.2 (Finset.mem_filter.mpr ⟨hq_good.1, h1⟩)
  have hdis_Apq : Disjoint A {p, q} := by
    refine Finset.disjoint_left.mpr fun a ha hpq => ?_
    rcases Finset.mem_insert.mp hpq with rfl | hq'
    · exact Finset.disjoint_left.mp hdis_AW ha hp_good.1
    · rw [Finset.mem_singleton.mp hq'] at ha
      exact Finset.disjoint_left.mp hdis_AW ha hq_good.1
  apply hInd (A ∪ {p, q})
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rw [M.compl_adj]
    refine ⟨hxy, ?_⟩
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hxA | hxp | hxq <;> rcases hy with hyA | hyp | hyq
    · intro hadj
      have h0 := hA_indep x hxA
      have hpos : 0 < (A.filter (M.Adj x)).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyA, hadj⟩⟩
      omega
    · rw [hyp]; exact hp_noA x hxA
    · rw [hyq]; exact hq_noA x hxA
    · rw [hxp]; exact fun hadj => hp_noA y hyA hadj.symm
    · exact (hxy (hxp.trans hyp.symm)).elim
    · rw [hxp, hyq]; exact hpq_nadj
    · rw [hxq]; exact fun hadj => hq_noA y hyA hadj.symm
    · rw [hxq, hyp]; exact fun hadj => hpq_nadj hadj.symm
    · exact (hxy (hxq.trans hyq.symm)).elim
  · rw [Finset.card_union_of_disjoint hdis_Apq, hAcard,
      Finset.card_insert_of_notMem (by simp [hpq_ne]), Finset.card_singleton]

private lemma common_lr_bounds (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) (hI5 : Gᶜ.CliqueFree 5)
    (noTriL : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S)
    (outR : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S) :
    let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
    let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
    (∀ v : Fin 24, G.degree v = (L.filter (G.Adj v)).card + (R.filter (G.Adj v)).card) ∧
    (∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v) ∧
    (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ (R.filter (G.Adj u)).card ≤ 8) ∧
    (∀ u ∈ R, 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧
      7 ≤ G.degree u ∧ G.degree u ≤ 13) := by
  classical
  let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
  let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  have hL_card : L.card = 10 := by decide
  have hdisLR : Disjoint L R := by decide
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
  let embR : Fin 14 ↪ Fin 24 := Fin.natAddEmb 10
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
  let P := G.comap embR
  let eqR : P ↪g G := SimpleGraph.Embedding.comap embR G
  let eqRc : Pᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv eqR
  have hPK4 : P.CliqueFree 4 := CliqueFree.comap eqR.isContained hK4
  have hPI4 : Pᶜ.CliqueFree 4 := by
    intro t ht
    apply outR (t.map embR)
    · change t.map embR ⊆ R
      rw [← hmapR]
      exact Finset.map_subset_map.mpr (Finset.subset_univ _)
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
  have hcrossL : ∀ v ∈ L, (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v := by
    intro v _hv
    have hgb := hG_deg_bounds v
    refine ⟨?_, hgb.1⟩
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
  exact ⟨hdeg_total, hcrossL, hdegR, hcrossR⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 h4 H0 hK4_0 hI5_0 T hT noTri0 out0 hdeg0 _hcross0 hex_low
  let L := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
  let M8 := Finset.univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
  let M7 := Finset.univ.filter (fun v : Fin 24 => 3 ≤ v.val ∧ v.val < 10)
  let R := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  have hTc_card : (Finset.univ \ T).card = 14 := by
    have hsub : T ⊆ Finset.univ := Finset.subset_univ T
    have hcard : (Finset.univ \ T).card + T.card = (Finset.univ : Finset (Fin 24)).card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
    rw [hT, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  by_cases hex1 : ∃ v0 ∈ T, (T.filter (H0.Adj v0)).card = 1
  · obtain ⟨v0, hv0T, hv0_1⟩ := hex1
    obtain ⟨u0, hu0_eq⟩ := Finset.card_eq_one.mp hv0_1
    have hu0_mem : u0 ∈ T.filter (H0.Adj v0) := by rw [hu0_eq]; exact Finset.mem_singleton_self u0
    obtain ⟨hu0T, hadj_vu0⟩ := Finset.mem_filter.mp hu0_mem
    have hvu0_ne : v0 ≠ u0 := hadj_vu0.ne
    let f : Fin 24 → Fin 4 := fun x =>
      if x = v0 then 0 else if x = u0 then 1 else if x ∈ T then 2 else 3
    let g : Fin 24 → Fin 4 := fun i =>
      if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val < 10 then 2 else 3
    have hcounts : ∀ a : Fin 4, (Finset.univ.filter fun x => f x = a).card =
        (Finset.univ.filter fun i => g i = a).card := by
      intro a
      fin_cases a
      · change (Finset.univ.filter fun x => f x = 0).card =
          (Finset.univ.filter fun i => g i = 0).card
        have hf0 : (Finset.univ.filter fun x => f x = 0) = {v0} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
          split_ifs with h1' h2' h3' <;> simp_all
        have hg0 : (Finset.univ.filter fun i => g i = 0).card = 1 := by decide
        rw [hf0, Finset.card_singleton, hg0]
      · change (Finset.univ.filter fun x => f x = 1).card =
          (Finset.univ.filter fun i => g i = 1).card
        have hf1 : (Finset.univ.filter fun x => f x = 1) = {u0} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
          split_ifs with h1' h2' h3'
          · exact ⟨fun h => (by cases h), fun h => (hvu0_ne (h1'.symm.trans h)).elim⟩
          · simp [h2']
          · simp [h2']
          · simp [h2']
        have hg1 : (Finset.univ.filter fun i => g i = 1).card = 1 := by decide
        rw [hf1, Finset.card_singleton, hg1]
      · change (Finset.univ.filter fun x => f x = 2).card =
          (Finset.univ.filter fun i => g i = 2).card
        have hf2 : (Finset.univ.filter fun x => f x = 2) = (T.erase v0).erase u0 := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, f]
          split_ifs with h1' h2' h3' <;> simp_all
        have hu0_er : u0 ∈ T.erase v0 := Finset.mem_erase.mpr ⟨hvu0_ne.symm, hu0T⟩
        have hcf2 : ((T.erase v0).erase u0).card = 8 := by
          rw [Finset.card_erase_of_mem hu0_er, Finset.card_erase_of_mem hv0T, hT]
        have hg2 : (Finset.univ.filter fun i => g i = 2).card = 8 := by decide
        rw [hf2, hcf2, hg2]
      · change (Finset.univ.filter fun x => f x = 3).card =
          (Finset.univ.filter fun i => g i = 3).card
        have hf3 : (Finset.univ.filter fun x => f x = 3) = Finset.univ \ T := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, f]
          split_ifs with h1' h2' h3'
          · subst h1'; simp [hv0T]
          · subst h2'; simp [hu0T]
          · simp [h3']
          · simp [h3']
        have hg3 : (Finset.univ.filter fun i => g i = 3).card = 14 := by decide
        rw [hf3, hTc_card, hg3]
    obtain ⟨σ, hσ⟩ := align_colors f g hcounts
    have hσ0 : σ 0 = v0 := by
      have h := hσ 0
      change f (σ 0) = 0 at h
      dsimp [f] at h
      split_ifs at h with h1' h2' h3'
      · exact h1'
      all_goals cases h
    have hσ1 : σ 1 = u0 := by
      have h := hσ 1
      change f (σ 1) = 1 at h
      dsimp [f] at h
      split_ifs at h with h1' h2' h3'
      · cases h
      · exact h2'
      all_goals cases h
    have hσ_mem (i : Fin 24) : σ i ∈ T ↔ i.val < 10 := by
      have hf3_iff (x : Fin 24) : f x = 3 ↔ x ∉ T := by
        dsimp [f]
        split_ifs with a1 a2 a3
        · subst a1; simp [hv0T]
        · subst a2; simp [hu0T]
        · simp [a3]
        · simp [a3]
      have hg3_iff : ∀ j : Fin 24, g j = 3 ↔ ¬ j.val < 10 := by decide
      exact not_iff_not.mp (by rw [← hf3_iff (σ i), hσ i, hg3_iff i])
    let G := H0.comap σ.toEmbedding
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
    have hadj01 : G.Adj 0 1 := by
      change H0.Adj (σ 0) (σ 1)
      rw [hσ0, hσ1]
      exact hadj_vu0
    have hno0M8 : ∀ x ∈ M8, ¬ G.Adj 0 x := by
      intro x hx hadj
      obtain ⟨hx2, hx10⟩ := (Finset.mem_filter.mp hx).2
      change H0.Adj (σ 0) (σ x) at hadj
      rw [hσ0] at hadj
      have hxT : σ x ∈ T := (hσ_mem x).mpr hx10
      have hx_in : σ x ∈ T.filter (H0.Adj v0) := Finset.mem_filter.mpr ⟨hxT, hadj⟩
      rw [hu0_eq, Finset.mem_singleton, ← hσ1] at hx_in
      have hxeq : x = 1 := σ.injective hx_in
      subst hxeq
      omega
    have hdegL_map (v : Fin 24) :
        (L.filter (G.Adj v)).map σ.toEmbedding = T.filter (H0.Adj (σ v)) := by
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
    have hdegL : ∀ v ∈ L, 1 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4 := by
      intro v hv
      rw [← Finset.card_map σ.toEmbedding, hdegL_map v]
      exact hdeg0 (σ v) ((hσ_mem v).mpr (Finset.mem_filter.mp hv).2)
    have hdegL0 : (L.filter (G.Adj 0)).card = 1 := by
      rw [← Finset.card_map σ.toEmbedding, hdegL_map 0, hσ0, hv0_1]
    obtain ⟨hdeg_tot, hcrossL, hdegR, hcrossR⟩ := common_lr_bounds G hK4 hI5 noTriL outR
    have hdegR0 : 5 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8 := by
      have h0L : (0 : Fin 24) ∈ L := by decide
      have hc0 := hcrossL 0 h0L
      have ht0 := hdeg_tot 0
      dsimp only [L, R] at hc0 ht0 hdegL0 ⊢
      omega
    let embM8 : Fin 8 ↪ Fin 24 := (Fin.natAddEmb 2).trans (Fin.castAddEmb 14)
    have hmapM8 : Finset.univ.map embM8 = M8 := by
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, M8, Finset.mem_filter, embM8,
        Function.Embedding.trans_apply]
      constructor
      · rintro ⟨i, rfl⟩
        change 2 ≤ 2 + i.val ∧ 2 + i.val < 10
        omega
      · rintro ⟨h2', h10'⟩
        refine ⟨⟨v.val - 2, by omega⟩, Fin.ext ?_⟩
        change 2 + (v.val - 2) = v.val
        omega
    let Q8 := G.comap embM8
    let eqM8 : Q8 ↪g G := SimpleGraph.Embedding.comap embM8 G
    let eqM8c : Q8ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv eqM8
    have hM8_sub_L : M8 ⊆ L := by decide
    have hQ8Tri : Q8.CliqueFree 3 := by
      intro t ht
      apply noTriL (t.map embM8)
      · calc t.map embM8
            ⊆ Finset.univ.map embM8 := Finset.map_subset_map.mpr (Finset.subset_univ _)
          _ = M8 := hmapM8
          _ ⊆ L := hM8_sub_L
      · exact map_clique eqM8 ht
    have hQ8Ind : Q8ᶜ.CliqueFree 4 := by
      intro t ht
      have hm := map_clique eqM8c ht
      apply hI5 _ (hm.insert (a := (0 : Fin 24)) ?_)
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      have hxM8 : embM8 i ∈ M8 := by
        rw [← hmapM8]; exact Finset.mem_map_of_mem embM8 (Finset.mem_univ i)
      have hne0 : (0 : Fin 24) ≠ embM8 i := by
        intro heq
        have := (Finset.mem_filter.mp hxM8).2
        rw [← heq] at this
        omega
      exact (G.compl_adj 0 (embM8 i)).mpr ⟨hne0, hno0M8 (embM8 i) hxM8⟩
    have hQ8deg_eq (i : Fin 8) : (M8.filter (G.Adj (embM8 i))).card = Q8.degree i := by
      rw [← Q8.card_neighborFinset_eq_degree]
      have hm : (Q8.neighborFinset i).map embM8 = M8.filter (G.Adj (embM8 i)) := by
        ext v
        simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Q8,
          SimpleGraph.comap_adj]
        constructor
        · rintro ⟨j, hij, rfl⟩
          rw [← hmapM8]
          exact ⟨Finset.mem_map_of_mem embM8 (Finset.mem_univ j), hij⟩
        · rintro ⟨hvM, hadj⟩
          rw [← hmapM8] at hvM
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvM
          exact ⟨j, hadj, rfl⟩
      rw [← hm, Finset.card_map]
    have hdegM8 : ∀ x ∈ M8, 2 ≤ (M8.filter (G.Adj x)).card ∧ (M8.filter (G.Adj x)).card ≤ 3 := by
      intro x hx
      rw [← hmapM8] at hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      rw [hQ8deg_eq i]
      have ha := degree_lt Q8 hQ8Tri hQ8Ind i
      have hb := nonneighbors_lt six_works Q8 hQ8Tri hQ8Ind i
      rw [Q8.degree_compl, Fintype.card_fin] at hb
      omega
    have hsumM8_eq : (∑ x ∈ M8, (M8.filter (G.Adj x)).card) = ∑ i : Fin 8, Q8.degree i := by
      rw [← hmapM8, Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => hQ8deg_eq i
    have hsumM8_bounds :
        20 ≤ ∑ x ∈ M8, (M8.filter (G.Adj x)).card ∧ ∑ x ∈ M8, (M8.filter (G.Adj x)).card ≤ 24 := by
      refine ⟨?_, ?_⟩
      · rw [hsumM8_eq]
        exact eight_degree_sum_ge_twenty Q8 hQ8Tri hQ8Ind
      · have hc8 : M8.card = 8 := by decide
        calc ∑ x ∈ M8, (M8.filter (G.Adj x)).card
            ≤ ∑ _x ∈ M8, 3 := Finset.sum_le_sum fun x hx => (hdegM8 x hx).2
          _ = 24 := by rw [Finset.sum_const, hc8]; rfl
    exact @h1 G _ hK4 hI5 noTriL outR hadj01 hno0M8 hdegL hdegR0 hcrossL hdegM8 hsumM8_bounds
      hdegR hcrossR
  · push Not at hex1
    have hmin2_0 : ∀ v ∈ T, 2 ≤ (T.filter (H0.Adj v)).card ∧ (T.filter (H0.Adj v)).card ≤ 4 := by
      intro v hv
      have hd := hdeg0 v hv
      have hn1 := hex1 v hv
      omega
    obtain ⟨v0, hv0T, hv0_or⟩ := hex_low
    have hv0_2 : (T.filter (H0.Adj v0)).card = 2 := hv0_or.resolve_left (hex1 v0 hv0T)
    obtain ⟨u1, u2, hu12_ne, hu12_eq⟩ := Finset.card_eq_two.mp hv0_2
    have hu1_mem : u1 ∈ T.filter (H0.Adj v0) := by rw [hu12_eq]; simp
    have hu2_mem : u2 ∈ T.filter (H0.Adj v0) := by rw [hu12_eq]; simp
    obtain ⟨hu1T, hadj_vu1⟩ := Finset.mem_filter.mp hu1_mem
    obtain ⟨hu2T, hadj_vu2⟩ := Finset.mem_filter.mp hu2_mem
    have hv_u1_ne : v0 ≠ u1 := hadj_vu1.ne
    have hv_u2_ne : v0 ≠ u2 := hadj_vu2.ne
    let f : Fin 24 → Fin 4 := fun x =>
      if x = v0 then 0 else if x = u1 ∨ x = u2 then 1 else if x ∈ T then 2 else 3
    let g : Fin 24 → Fin 4 := fun i =>
      if i.val = 0 then 0 else if i.val = 1 ∨ i.val = 2 then 1 else if i.val < 10 then 2 else 3
    have hcounts : ∀ a : Fin 4, (Finset.univ.filter fun x => f x = a).card =
        (Finset.univ.filter fun i => g i = a).card := by
      intro a
      fin_cases a
      · change (Finset.univ.filter fun x => f x = 0).card =
          (Finset.univ.filter fun i => g i = 0).card
        have hf0 : (Finset.univ.filter fun x => f x = 0) = {v0} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
          split_ifs with h1' h2' h3' <;> simp_all
        have hg0 : (Finset.univ.filter fun i => g i = 0).card = 1 := by decide
        rw [hf0, Finset.card_singleton, hg0]
      · change (Finset.univ.filter fun x => f x = 1).card =
          (Finset.univ.filter fun i => g i = 1).card
        have hf1 : (Finset.univ.filter fun x => f x = 1) = {u1, u2} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, f]
          split_ifs with h1' h2' h3'
          · subst h1'
            exact ⟨fun h => (by cases h), fun h => False.elim (h.elim hv_u1_ne hv_u2_ne)⟩
          · simp [h2']
          · simp [h2']
          · simp [h2']
        have hg1 : (Finset.univ.filter fun i => g i = 1).card = 2 := by decide
        rw [hf1, Finset.card_insert_of_notMem (by simp [hu12_ne]), Finset.card_singleton, hg1]
      · change (Finset.univ.filter fun x => f x = 2).card =
          (Finset.univ.filter fun i => g i = 2).card
        have hf2 : (Finset.univ.filter fun x => f x = 2) = ((T.erase v0).erase u1).erase u2 := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, f]
          split_ifs with h1' h2' h3'
          · subst h1'; simp
          · rcases h2' with rfl | rfl <;> simp
          · push Not at h2'
            exact ⟨fun _ => ⟨h2'.2, h2'.1, h1', h3'⟩, fun _ => rfl⟩
          · exact ⟨fun h => (by cases h), fun hh => (h3' hh.2.2.2).elim⟩
        have hu1_er : u1 ∈ T.erase v0 := Finset.mem_erase.mpr ⟨hv_u1_ne.symm, hu1T⟩
        have hu2_er : u2 ∈ (T.erase v0).erase u1 :=
          Finset.mem_erase.mpr ⟨hu12_ne.symm, Finset.mem_erase.mpr ⟨hv_u2_ne.symm, hu2T⟩⟩
        have hcf2 : (((T.erase v0).erase u1).erase u2).card = 7 := by
          rw [Finset.card_erase_of_mem hu2_er, Finset.card_erase_of_mem hu1_er,
            Finset.card_erase_of_mem hv0T, hT]
        have hg2 : (Finset.univ.filter fun i => g i = 2).card = 7 := by decide
        rw [hf2, hcf2, hg2]
      · change (Finset.univ.filter fun x => f x = 3).card =
          (Finset.univ.filter fun i => g i = 3).card
        have hf3 : (Finset.univ.filter fun x => f x = 3) = Finset.univ \ T := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, f]
          split_ifs with h1' h2' h3'
          · subst h1'; simp [hv0T]
          · rcases h2' with rfl | rfl <;> simp [hu1T, hu2T]
          · simp [h3']
          · simp [h3']
        have hg3 : (Finset.univ.filter fun i => g i = 3).card = 14 := by decide
        rw [hf3, hTc_card, hg3]
    obtain ⟨σ, hσ⟩ := align_colors f g hcounts
    have hσ0 : σ 0 = v0 := by
      have h := hσ 0
      change f (σ 0) = 0 at h
      dsimp [f] at h
      split_ifs at h with h1' h2' h3'
      · exact h1'
      all_goals cases h
    have hσ1_mem : σ 1 = u1 ∨ σ 1 = u2 := by
      have h := hσ 1
      change f (σ 1) = 1 at h
      dsimp [f] at h
      split_ifs at h with h1' h2' h3'
      · cases h
      · exact h2'
      all_goals cases h
    have hσ2_mem : σ 2 = u1 ∨ σ 2 = u2 := by
      have h := hσ 2
      change f (σ 2) = 1 at h
      dsimp [f] at h
      split_ifs at h with h1' h2' h3'
      · cases h
      · exact h2'
      all_goals cases h
    have hσ_mem (i : Fin 24) : σ i ∈ T ↔ i.val < 10 := by
      have hf3_iff (x : Fin 24) : f x = 3 ↔ x ∉ T := by
        dsimp [f]
        split_ifs with a1 a2 a3
        · subst a1; simp [hv0T]
        · rcases a2 with ha2 | ha2 <;> rw [ha2] <;> simp [hu1T, hu2T]
        · simp [a3]
        · simp [a3]
      have hg3_iff : ∀ j : Fin 24, g j = 3 ↔ ¬ j.val < 10 := by decide
      exact not_iff_not.mp (by rw [← hf3_iff (σ i), hσ i, hg3_iff i])
    let G := H0.comap σ.toEmbedding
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
    have hadj01 : G.Adj 0 1 := by
      change H0.Adj (σ 0) (σ 1)
      rw [hσ0]
      rcases hσ1_mem with h | h <;> rw [h]
      · exact hadj_vu1
      · exact hadj_vu2
    have hadj02 : G.Adj 0 2 := by
      change H0.Adj (σ 0) (σ 2)
      rw [hσ0]
      rcases hσ2_mem with h | h <;> rw [h]
      · exact hadj_vu1
      · exact hadj_vu2
    have hnadj12 : ¬ G.Adj 1 2 := by
      intro hadj12
      apply noTriL {0, 1, 2} (by decide)
      refine ⟨?_, by decide⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hadj01
      · exact hadj02
      · exact hadj01.symm
      · exact (hxy rfl).elim
      · exact hadj12
      · exact hadj02.symm
      · exact hadj12.symm
      · exact (hxy rfl).elim
    have hno0M7 : ∀ x ∈ M7, ¬ G.Adj 0 x := by
      intro x hx hadj
      obtain ⟨hx3, hx10⟩ := (Finset.mem_filter.mp hx).2
      change H0.Adj (σ 0) (σ x) at hadj
      rw [hσ0] at hadj
      have hxT : σ x ∈ T := (hσ_mem x).mpr hx10
      have hx_in : σ x ∈ T.filter (H0.Adj v0) := Finset.mem_filter.mpr ⟨hxT, hadj⟩
      rw [hu12_eq, Finset.mem_insert, Finset.mem_singleton] at hx_in
      have hfx := hσ x
      have hgx : g x = 2 := by
        dsimp [g]
        split_ifs <;> omega
      rw [hgx] at hfx
      have hne_v0 : σ x ≠ v0 := by
        rcases hx_in with h | h <;> rw [h]
        · exact hv_u1_ne.symm
        · exact hv_u2_ne.symm
      have hfx1 : f (σ x) = 1 := by
        dsimp [f]
        rw [if_neg hne_v0, if_pos hx_in]
      rw [hfx1] at hfx
      cases hfx
    have hdegL_map (v : Fin 24) :
        (L.filter (G.Adj v)).map σ.toEmbedding = T.filter (H0.Adj (σ v)) := by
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
    have hdegL : ∀ v ∈ L, 2 ≤ (L.filter (G.Adj v)).card ∧ (L.filter (G.Adj v)).card ≤ 4 := by
      intro v hv
      rw [← Finset.card_map σ.toEmbedding, hdegL_map v]
      exact hmin2_0 (σ v) ((hσ_mem v).mpr (Finset.mem_filter.mp hv).2)
    have hdegL0 : (L.filter (G.Adj 0)).card = 2 := by
      rw [← Finset.card_map σ.toEmbedding, hdegL_map 0, hσ0, hv0_2]
    obtain ⟨hdeg_tot, hcrossL0, hdegR, hcrossR⟩ := common_lr_bounds G hK4 hI5 noTriL outR
    have hcrossL : ∀ v ∈ L,
        2 ≤ (R.filter (G.Adj v)).card ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 6 ≤ G.degree v := by
      intro v hv
      have hdL := hdegL v hv
      have hc := hcrossL0 v hv
      have ht := hdeg_tot v
      refine ⟨?_, hc.1, hc.2⟩
      dsimp only [L, R] at hdL hc ht ⊢
      omega
    have hdegR0 : 4 ≤ (R.filter (G.Adj 0)).card ∧ (R.filter (G.Adj 0)).card ≤ 8 := by
      have h0L : (0 : Fin 24) ∈ L := by decide
      have hc0 := hcrossL0 0 h0L
      have ht0 := hdeg_tot 0
      dsimp only [L, R] at hc0 ht0 hdegL0 ⊢
      omega
    let embM7 : Fin 7 ↪ Fin 24 := (Fin.natAddEmb 3).trans (Fin.castAddEmb 14)
    have hmapM7 : Finset.univ.map embM7 = M7 := by
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, M7, Finset.mem_filter, embM7,
        Function.Embedding.trans_apply]
      constructor
      · rintro ⟨i, rfl⟩
        change 3 ≤ 3 + i.val ∧ 3 + i.val < 10
        omega
      · rintro ⟨h3', h10'⟩
        refine ⟨⟨v.val - 3, by omega⟩, Fin.ext ?_⟩
        change 3 + (v.val - 3) = v.val
        omega
    let Q7 := G.comap embM7
    let eqM7 : Q7 ↪g G := SimpleGraph.Embedding.comap embM7 G
    let eqM7c : Q7ᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv eqM7
    have hM7_sub_L : M7 ⊆ L := by decide
    have hQ7Tri : Q7.CliqueFree 3 := by
      intro t ht
      apply noTriL (t.map embM7)
      · calc t.map embM7
            ⊆ Finset.univ.map embM7 := Finset.map_subset_map.mpr (Finset.subset_univ _)
          _ = M7 := hmapM7
          _ ⊆ L := hM7_sub_L
      · exact map_clique eqM7 ht
    have hQ7Ind : Q7ᶜ.CliqueFree 4 := by
      intro t ht
      have hm := map_clique eqM7c ht
      apply hI5 _ (hm.insert (a := (0 : Fin 24)) ?_)
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      have hxM7 : embM7 i ∈ M7 := by
        rw [← hmapM7]; exact Finset.mem_map_of_mem embM7 (Finset.mem_univ i)
      have hne0 : (0 : Fin 24) ≠ embM7 i := by
        intro heq
        have := (Finset.mem_filter.mp hxM7).2
        rw [← heq] at this
        omega
      exact (G.compl_adj 0 (embM7 i)).mpr ⟨hne0, hno0M7 (embM7 i) hxM7⟩
    have hQ7deg_eq (i : Fin 7) : (M7.filter (G.Adj (embM7 i))).card = Q7.degree i := by
      rw [← Q7.card_neighborFinset_eq_degree]
      have hm : (Q7.neighborFinset i).map embM7 = M7.filter (G.Adj (embM7 i)) := by
        ext v
        simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Q7,
          SimpleGraph.comap_adj]
        constructor
        · rintro ⟨j, hij, rfl⟩
          rw [← hmapM7]
          exact ⟨Finset.mem_map_of_mem embM7 (Finset.mem_univ j), hij⟩
        · rintro ⟨hvM, hadj⟩
          rw [← hmapM7] at hvM
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvM
          exact ⟨j, hadj, rfl⟩
      rw [← hm, Finset.card_map]
    have hdegM7 : ∀ x ∈ M7, 1 ≤ (M7.filter (G.Adj x)).card ∧ (M7.filter (G.Adj x)).card ≤ 3 := by
      intro x hx
      rw [← hmapM7] at hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      rw [hQ7deg_eq i]
      have ha := degree_lt Q7 hQ7Tri hQ7Ind i
      have hb := nonneighbors_lt six_works Q7 hQ7Tri hQ7Ind i
      rw [Q7.degree_compl, Fintype.card_fin] at hb
      omega
    have hsumM7_le20 : ∑ x ∈ M7, (M7.filter (G.Adj x)).card ≤ 20 := by
      have heq7 : (∑ x ∈ M7, (M7.filter (G.Adj x)).card) = ∑ i : Fin 7, Q7.degree i := by
        rw [← hmapM7, Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ => hQ7deg_eq i
      have hle21 : ∑ x ∈ M7, (M7.filter (G.Adj x)).card ≤ 21 := by
        have hc7 : M7.card = 7 := by decide
        calc ∑ x ∈ M7, (M7.filter (G.Adj x)).card
            ≤ ∑ _x ∈ M7, 3 := Finset.sum_le_sum fun x hx => (hdegM7 x hx).2
          _ = 21 := by rw [Finset.sum_const, hc7]; rfl
      have heven7 : ∑ x ∈ M7, (M7.filter (G.Adj x)).card = 2 * Q7.edgeFinset.card := by
        rw [heq7]
        exact Q7.sum_degrees_eq_twice_card_edges
      omega
    have hd1_M7_le3 : (M7.filter (G.Adj 1)).card ≤ 3 := by
      have hsub : insert (0 : Fin 24) (M7.filter (G.Adj 1)) ⊆ L.filter (G.Adj 1) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨by decide, hadj01.symm⟩
        · obtain ⟨hxM, hadj⟩ := Finset.mem_filter.mp hx'
          exact Finset.mem_filter.mpr ⟨hM7_sub_L hxM, hadj⟩
      have h0not : (0 : Fin 24) ∉ M7.filter (G.Adj 1) := by
        intro h0m
        have h0M : (0 : Fin 24) ∈ M7 := (Finset.mem_filter.mp h0m).1
        revert h0M; decide
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h0not] at hle
      have hd1 := (hdegL 1 (by decide)).2
      omega
    have hd2_M7_le3 : (M7.filter (G.Adj 2)).card ≤ 3 := by
      have hsub : insert (0 : Fin 24) (M7.filter (G.Adj 2)) ⊆ L.filter (G.Adj 2) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨by decide, hadj02.symm⟩
        · obtain ⟨hxM, hadj⟩ := Finset.mem_filter.mp hx'
          exact Finset.mem_filter.mpr ⟨hM7_sub_L hxM, hadj⟩
      have h0not : (0 : Fin 24) ∉ M7.filter (G.Adj 2) := by
        intro h0m
        have h0M : (0 : Fin 24) ∈ M7 := (Finset.mem_filter.mp h0m).1
        revert h0M; decide
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h0not] at hle
      have hd2 := (hdegL 2 (by decide)).2
      omega
    have hL_part : ({0, 1, 2} : Finset (Fin 24)) ∪ M7 = L := by decide
    have hL_dis : Disjoint ({0, 1, 2} : Finset (Fin 24)) M7 := by decide
    have hsumL_M7 : ∑ x ∈ M7, (L.filter (G.Adj x)).card ≤ 26 := by
      have hsplit_x : ∀ x ∈ M7, (L.filter (G.Adj x)).card =
          (({1, 2} : Finset (Fin 24)).filter (G.Adj x)).card + (M7.filter (G.Adj x)).card := by
        intro x hx
        rw [← hL_part, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hL_dis)]
        have hno0 : ¬ G.Adj x 0 := fun h => hno0M7 x hx h.symm
        have hf012 : (({0, 1, 2} : Finset (Fin 24)).filter (G.Adj x)) =
            ({1, 2} : Finset (Fin 24)).filter (G.Adj x) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hadj⟩
            · exact (hno0 hadj).elim
            · exact ⟨Or.inl rfl, hadj⟩
            · exact ⟨Or.inr rfl, hadj⟩
          · rintro ⟨rfl | rfl, hadj⟩
            · exact ⟨Or.inr (Or.inl rfl), hadj⟩
            · exact ⟨Or.inr (Or.inr rfl), hadj⟩
        rw [hf012]
      have hsum_split : ∑ x ∈ M7, (L.filter (G.Adj x)).card =
          (∑ x ∈ M7, (({1, 2} : Finset (Fin 24)).filter (G.Adj x)).card) +
          ∑ x ∈ M7, (M7.filter (G.Adj x)).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hsplit_x
      have hbip := bip_sum_comm G ({1, 2} : Finset (Fin 24)) M7
      have h12 : ∑ a ∈ ({1, 2} : Finset (Fin 24)), (M7.filter (G.Adj a)).card =
          (M7.filter (G.Adj 1)).card + (M7.filter (G.Adj 2)).card := by
        rw [Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hle36 : ∑ v ∈ L, (L.filter (G.Adj v)).card ≤ 36 := by
      have hsum_u : ∑ v ∈ L, (L.filter (G.Adj v)).card =
          (L.filter (G.Adj 0)).card + (L.filter (G.Adj 1)).card + (L.filter (G.Adj 2)).card +
          ∑ x ∈ M7, (L.filter (G.Adj x)).card := by
        rw [← hL_part, Finset.sum_union hL_dis, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        omega
      have hd1 := (hdegL 1 (by decide)).2
      have hd2 := (hdegL 2 (by decide)).2
      omega
    have hge20 : 20 ≤ ∑ v ∈ L, (L.filter (G.Adj v)).card := by
      have hcL : L.card = 10 := by decide
      calc 20 = ∑ _v ∈ L, 2 := by rw [Finset.sum_const, hcL]; rfl
        _ ≤ ∑ v ∈ L, (L.filter (G.Adj v)).card := Finset.sum_le_sum fun v hv => (hdegL v hv).1
    let embL : Fin 10 ↪ Fin 24 := Fin.castAddEmb 14
    have hmapL : Finset.univ.map embL = L := by
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, L, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩; exact i.isLt
      · intro hv; exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
    let Q := G.comap embL
    have hQdeg_eq (i : Fin 10) : (L.filter (G.Adj (embL i))).card = Q.degree i := by
      rw [← Q.card_neighborFinset_eq_degree]
      have hm : (Q.neighborFinset i).map embL = L.filter (G.Adj (embL i)) := by
        ext v
        simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Q,
          SimpleGraph.comap_adj]
        constructor
        · rintro ⟨j, hij, rfl⟩
          rw [← hmapL]; exact ⟨Finset.mem_map_of_mem embL (Finset.mem_univ j), hij⟩
        · rintro ⟨hvL, hadj⟩
          rw [← hmapL] at hvL
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hvL
          exact ⟨j, hadj, rfl⟩
      rw [← hm, Finset.card_map]
    have hevenL : ∑ v ∈ L, (L.filter (G.Adj v)).card = 2 * Q.edgeFinset.card := by
      have hsumL_eq : (∑ v ∈ L, (L.filter (G.Adj v)).card) = ∑ i : Fin 10, Q.degree i := by
        rw [← hmapL, Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ => hQdeg_eq i
      rw [hsumL_eq]
      exact Q.sum_degrees_eq_twice_card_edges
    let s := ∑ v ∈ L, (L.filter (G.Adj v)).card
    have hcases : (s = 20 ∨ s = 22 ∨ s = 24 ∨ s = 26 ∨ s = 28) ∨ s = 30 ∨
        (s = 32 ∨ s = 34 ∨ s = 36) := by
      dsimp only [s]
      omega
    rcases hcases with hc2 | hc3 | hc4
    · exact @h2 G _ hK4 hI5 noTriL outR hadj01 hadj02 hnadj12 hno0M7 hdegL hdegR0 hcrossL
        hdegM7 hdegR hcrossR hc2
    · exact @h3 G _ hK4 hI5 noTriL outR hadj01 hadj02 hnadj12 hno0M7 hdegL hdegR0 hcrossL
        hdegM7 hdegR hcrossR hc3
    · exact @h4 G _ hK4 hI5 noTriL outR hadj01 hadj02 hnadj12 hno0M7 hdegL hdegR0 hcrossL
        hdegM7 hdegR hcrossR hc4

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1
