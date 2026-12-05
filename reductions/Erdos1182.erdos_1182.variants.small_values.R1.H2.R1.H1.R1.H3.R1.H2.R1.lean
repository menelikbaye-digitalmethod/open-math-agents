import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Reduction of the order-ten, max-degree-8 triangle-free host step (Erdos1182 H3.R1.H2) on Fin 19:
1. Eliminates independence number >= 9 directly via star-embedding at pattern vertex 0 (4 holes)
   and triangle-free pigeonhole on the 10-vertex complement.
2. Proves R(3, 3) <= 6, R(3, 4) <= 9, R(3, 5) <= 14, and R(3, 6) <= 19 (via handshaking parity on
   5-regular 19-vertex graphs), eliminating independence number <= 5 completely.
3. Normalizes vertex labels modulo Sym(19) into four pairwise-disjoint regimes H1..H4 corresponding
   to max-degree 8 (with vertex 0 pinned to neighborhood {1..8} and disjoint independent 4-set
   {9..12}) and independence numbers 8, 7, and 6 under max-degree <= 7.
-/

section
namespace Erdos1182OrderTenSplit

open SimpleGraph Finset
open scoped Classical

private lemma embed_of_indep_ten (C : SimpleGraph (Fin 19))
    (S : Finset (Fin 19)) (hcard : 10 ≤ S.card) (hind : C.IsIndepSet (S : Set (Fin 19))) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ C.Adj (f i) (f j) := by
  obtain ⟨A, hAS, hA10⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin 10 ≃ A := Fintype.equivOfCardEq (by simp [hA10])
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j _ _ hadj
  exact hind (hAS (e i).2) (hAS (e j).2) hadj.ne hadj

private lemma embed_star_at_zero (C : SimpleGraph (Fin 19))
    (S : Finset (Fin 19)) (hS9 : S.card = 9) (hind : C.IsIndepSet (S : Set (Fin 19)))
    (y : Fin 19) (hy : y ∉ S) (hfew : (S.filter (C.Adj y)).card ≤ 4) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ C.Adj (f i) (f j) := by
  let holes : Finset {i : Fin 10 // i ≠ (0 : Fin 10)} :=
    Finset.univ.filter fun i =>
      (618970019714747783169716278 : ℕ).testBit
        ((min (0 : Fin 10) i.1).val * 10 + (max (0 : Fin 10) i.1).val)
  have hholes : holes.card = 4 := by decide
  let e : {i : Fin 10 // i ≠ (0 : Fin 10)} ≃ S := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp [hS9])
  let contacts : Finset {i : Fin 10 // i ≠ (0 : Fin 10)} :=
    Finset.univ.filter fun i => C.Adj y (e i).1
  have hbound : contacts.card ≤ (S.filter (C.Adj y)).card := by
    apply Finset.card_le_card_of_injOn (fun i : {i : Fin 10 // i ≠ (0 : Fin 10)} => (e i).1)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(e i).2, (Finset.mem_filter.mp hi).2⟩
    · exact (Subtype.val_injective.comp e.injective).injOn
  obtain ⟨sel, hsel_sub, hsel_card⟩ :=
    Finset.exists_subset_card_eq (hbound.trans (hfew.trans hholes.symm.le))
  obtain ⟨perm, hperm⟩ := Equiv.Perm.exists_map_finset_eq contacts sel hsel_card.symm
  let put : Fin 10 → Fin 19 := fun i => if h : i = 0 then y else (e (perm.symm ⟨i, h⟩)).1
  have hinj : Function.Injective put := by
    intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · simp only [put, dif_pos hi, dif_neg hj] at hij
      exact (hy (hij ▸ (e _).2)).elim
    · simp only [put, dif_neg hi, dif_pos hj] at hij
      exact (hy (hij.symm ▸ (e _).2)).elim
    · simp only [put, dif_neg hi, dif_neg hj] at hij
      exact congrArg Subtype.val (perm.symm.injective (e.injective (Subtype.ext hij)))
  refine ⟨⟨put, hinj⟩, ?_⟩
  intro i j hij hbit hadj
  change C.Adj (put i) (put j) at hadj
  have allowed : ∀ k : {k : Fin 10 // k ≠ (0 : Fin 10)}, C.Adj y (e (perm.symm k)).1 →
      (618970019714747783169716278 : ℕ).testBit
        ((min (0 : Fin 10) k.1).val * 10 + (max (0 : Fin 10) k.1).val) = true := by
    intro k hk
    have hmem_c : perm.symm k ∈ contacts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    have hmem_s : k ∈ sel := hperm ▸ Finset.mem_map.mpr ⟨perm.symm k, hmem_c, perm.apply_symm_apply k⟩
    exact (Finset.mem_filter.mp (hsel_sub hmem_s)).2
  by_cases hi : i = 0
  · subst hi
    have hj : j ≠ 0 := hij.ne'
    simp only [put, dif_pos rfl, dif_neg hj] at hadj
    have htrue := allowed ⟨j, hj⟩ hadj
    simp only [min_eq_left hij.le, max_eq_right hij.le] at htrue
    exact Bool.noConfusion (hbit.symm.trans htrue)
  · by_cases hj : j = 0
    · subst hj
      simp only [put, dif_neg hi, dif_pos rfl] at hadj
      have htrue := allowed ⟨i, hi⟩ hadj.symm
      simp only [min_eq_right hij.le, max_eq_left hij.le] at htrue
      exact Bool.noConfusion (hbit.symm.trans htrue)
    · simp only [put, dif_neg hi, dif_neg hj] at hadj
      exact hind (e _).2 (e _).2 hadj.ne hadj

private lemma embed_of_indep_nine (C : SimpleGraph (Fin 19)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 19)) (hS9 : S.card = 9) (hind : C.IsIndepSet (S : Set (Fin 19))) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ C.Adj (f i) (f j) := by
  by_cases hstar : ∃ y ∉ S, (S.filter (C.Adj y)).card ≤ 4
  · obtain ⟨y, hy, hfew⟩ := hstar
    exact embed_star_at_zero C S hS9 hind y hy hfew
  · push Not at hstar
    have hcompl_ind : C.IsIndepSet ((Sᶜ : Finset (Fin 19)) : Set (Fin 19)) := by
      intro x hx y hy hne hadj
      have hdis : Disjoint (S.filter (C.Adj x)) (S.filter (C.Adj y)) := by
        refine Finset.disjoint_left.mpr fun z hzx hzy => ?_
        exact C.isIndepSet_neighborSet_of_triangleFree ht z
          (Finset.mem_filter.mp hzx).2.symm (Finset.mem_filter.mp hzy).2.symm hne hadj
      have hsub : S.filter (C.Adj x) ∪ S.filter (C.Adj y) ⊆ S :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsum := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis, hS9] at hsum
      have hx5 := hstar x (Finset.mem_compl.mp hx)
      have hy5 := hstar y (Finset.mem_compl.mp hy)
      omega
    apply embed_of_indep_ten C Sᶜ _ hcompl_ind
    rw [Finset.card_compl, Fintype.card_fin, hS9]

private lemma ramsey_step {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) {U : Finset V} {k m : ℕ}
    (hk : 1 ≤ k) (hcard : k + m ≤ U.card)
    (prev : ∀ W : Finset V, m ≤ W.card → ∃ I ⊆ W, I.card = k - 1 ∧ C.IsIndepSet (I : Set V)) :
    ∃ I ⊆ U, I.card = k ∧ C.IsIndepSet (I : Set V) := by
  by_cases hhigh : ∃ u ∈ U, k ≤ (U.filter (C.Adj u)).card
  · obtain ⟨u, _, hdeg⟩ := hhigh
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hdeg
    refine ⟨I, hIsub.trans (Finset.filter_subset _ _), hIcard, ?_⟩
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht u
      (Finset.mem_filter.mp (hIsub hx)).2 (Finset.mem_filter.mp (hIsub hy)).2 hne hadj
  · push Not at hhigh
    obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    let W := (U.erase u).filter fun x => ¬ C.Adj u x
    have hpart : (U.erase u).filter (C.Adj u) ∪ W = U.erase u := by
      ext x
      simp only [W, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdis : Disjoint ((U.erase u).filter (C.Adj u)) W :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsum : ((U.erase u).filter (C.Adj u)).card + W.card = (U.erase u).card := by
      rw [← Finset.card_union_of_disjoint hdis, hpart]
    have hsub_deg : (U.erase u).filter (C.Adj u) ⊆ U.filter (C.Adj u) :=
      Finset.filter_subset_filter _ (Finset.erase_subset u U)
    have hdeg_lt : ((U.erase u).filter (C.Adj u)).card < k :=
      (Finset.card_le_card hsub_deg).trans_lt (hhigh u hu)
    have herase : (U.erase u).card + 1 = U.card := Finset.card_erase_add_one hu
    have hWcard : m ≤ W.card := by omega
    obtain ⟨J, hJW, hJcard, hJind⟩ := prev W hWcard
    have huJ : u ∉ J := by
      intro huJ
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hJW huJ)).1).1 rfl
    refine ⟨insert u J, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact hu
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hJW hxJ)).1
    · rw [Finset.card_insert_of_notMem huJ, hJcard, Nat.sub_add_cancel hk]
    · intro x hx y hy hne hadj
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact hne rfl
        · exact (Finset.mem_filter.mp (hJW hyJ)).2 hadj
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact (Finset.mem_filter.mp (hJW hxJ)).2 hadj.symm
        · exact hJind hxJ hyJ hne hadj

private lemma exists_indep_one {V : Type*} [DecidableEq V] (C : SimpleGraph V) :
    ∀ W : Finset V, 1 ≤ W.card → ∃ I ⊆ W, I.card = 1 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  refine ⟨{w}, Finset.singleton_subset_iff.mpr hw, Finset.card_singleton w, ?_⟩
  intro x hx y hy hne _
  rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
  exact (hne (hx.trans hy.symm)).elim

private lemma exists_indep_two {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 3 ≤ W.card → ∃ I ⊆ W, I.card = 2 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 2 + 1 ≤ W.card by omega) (exists_indep_one C)

private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 6 ≤ W.card → ∃ I ⊆ W, I.card = 3 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 3 + 3 ≤ W.card by omega) (exists_indep_two C ht)

private lemma exists_indep_four {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 9 ≤ W.card → ∃ I ⊆ W, I.card = 4 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨U, hUW, hU9⟩ := Finset.exists_subset_card_eq hW
  let e : Fin 9 ≃ U := Fintype.equivOfCardEq (by simp [hU9])
  let emb : Fin 9 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let G : SimpleGraph (Fin 9) := C.comap emb
  have hGt : G.CliqueFree 3 := by
    intro S hS
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
    exact C.isIndepSet_neighborSet_of_triangleFree ht (emb a) hab hac
      (emb.injective.ne (SimpleGraph.Adj.ne hbc)) hbc
  by_cases hdeg4 : ∃ v : Fin 9, 4 ≤ G.degree v
  · obtain ⟨v, hv⟩ := hdeg4
    have hncard : 4 ≤ (G.neighborFinset v).card := by rwa [G.card_neighborFinset_eq_degree v]
    obtain ⟨J, hJn, hJ4⟩ := Finset.exists_subset_card_eq hncard
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hva : C.Adj (emb v) (emb a) := (G.mem_neighborFinset v a).mp (hJn ha)
      have hvb : C.Adj (emb v) (emb b) := (G.mem_neighborFinset v b).mp (hJn hb)
      exact C.isIndepSet_neighborSet_of_triangleFree ht (emb v) hva hvb hne hadj
  · push Not at hdeg4
    have hnot_all3 : ¬ ∀ v : Fin 9, G.degree v = 3 := by
      intro hall3
      have hs := G.sum_degrees_eq_twice_card_edges
      simp only [hall3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      omega
    push Not at hnot_all3
    obtain ⟨v, hv_ne3⟩ := hnot_all3
    have hv_le2 : G.degree v ≤ 2 := by
      have hv_lt4 := hdeg4 v
      omega
    let Z : Finset (Fin 9) := (insert v (G.neighborFinset v))ᶜ
    have hvn : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
    have hZ6 : 6 ≤ Z.card := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hvn, Fintype.card_fin,
        G.card_neighborFinset_eq_degree v]
      omega
    obtain ⟨K, hKZ, hK3, hKind⟩ := exists_indep_three G hGt Z hZ6
    have hvK : v ∉ K := fun h => (Finset.mem_compl.mp (hKZ h)) (Finset.mem_insert_self _ _)
    let J : Finset (Fin 9) := insert v K
    have hJ4 : J.card = 4 := by rw [Finset.card_insert_of_notMem hvK, hK3]
    have hJind : G.IsIndepSet (J : Set (Fin 9)) := by
      intro a ha b hb hne hadj
      rcases Finset.mem_insert.mp ha with hav | haK
      · subst a
        rcases Finset.mem_insert.mp hb with hbv | hbK
        · exact hne hbv.symm
        · exact (Finset.mem_compl.mp (hKZ hbK))
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hadj))
      · rcases Finset.mem_insert.mp hb with hbv | hbK
        · subst b
          exact (Finset.mem_compl.mp (hKZ haK))
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hadj.symm))
        · exact hKind haK hbK hne hadj
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hJind ha hb (fun h => hne (congrArg emb h)) hadj

private lemma exists_indep_five {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 14 ≤ W.card → ∃ I ⊆ W, I.card = 5 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 5 + 9 ≤ W.card by omega) (exists_indep_four C ht)

private lemma exists_indep_six_nineteen (C : SimpleGraph (Fin 19)) (ht : C.CliqueFree 3) :
    ∃ I : Finset (Fin 19), I.card = 6 ∧ C.IsIndepSet (I : Set (Fin 19)) := by
  by_cases hdeg6 : ∃ v : Fin 19, 6 ≤ C.degree v
  · obtain ⟨v, hv⟩ := hdeg6
    have hncard : 6 ≤ (C.neighborFinset v).card := by rwa [C.card_neighborFinset_eq_degree v]
    obtain ⟨I, hIn, hI6⟩ := Finset.exists_subset_card_eq hncard
    refine ⟨I, hI6, ?_⟩
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht v
      ((C.mem_neighborFinset v x).mp (hIn hx)) ((C.mem_neighborFinset v y).mp (hIn hy)) hne hadj
  · push Not at hdeg6
    have hnot_all5 : ¬ ∀ v : Fin 19, C.degree v = 5 := by
      intro hall5
      have hs := C.sum_degrees_eq_twice_card_edges
      simp only [hall5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      omega
    push Not at hnot_all5
    obtain ⟨v, hv_ne5⟩ := hnot_all5
    have hv_le4 : C.degree v ≤ 4 := by
      have hv_lt6 := hdeg6 v
      omega
    let Z : Finset (Fin 19) := (insert v (C.neighborFinset v))ᶜ
    have hvn : v ∉ C.neighborFinset v := C.notMem_neighborFinset_self v
    have hZ14 : 14 ≤ Z.card := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hvn, Fintype.card_fin,
        C.card_neighborFinset_eq_degree v]
      omega
    obtain ⟨K, hKZ, hK5, hKind⟩ := exists_indep_five C ht Z hZ14
    have hvK : v ∉ K := fun h => (Finset.mem_compl.mp (hKZ h)) (Finset.mem_insert_self _ _)
    refine ⟨insert v K, by rw [Finset.card_insert_of_notMem hvK, hK5], ?_⟩
    intro a ha b hb hne hadj
    rcases Finset.mem_insert.mp ha with hav | haK
    · subst a
      rcases Finset.mem_insert.mp hb with hbv | hbK
      · exact hne hbv.symm
      · exact (Finset.mem_compl.mp (hKZ hbK))
          (Finset.mem_insert_of_mem ((C.mem_neighborFinset v b).mpr hadj))
    · rcases Finset.mem_insert.mp hb with hbv | hbK
      · subst b
        exact (Finset.mem_compl.mp (hKZ haK))
          (Finset.mem_insert_of_mem ((C.mem_neighborFinset v a).mpr hadj.symm))
      · exact hKind haK hbK hne hadj

private lemma relabel_found {C : SimpleGraph (Fin 19)} (σ : Equiv.Perm (Fin 19))
    (h : ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ (C.comap σ).Adj (f i) (f j)) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ C.Adj (f i) (f j) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans σ.toEmbedding, fun i j hij hbit hadj => hf i j hij hbit hadj⟩

private lemma perm_from_disjoint_sets {a b : ℕ} (hab : a + b ≤ 19)
    (A B : Finset (Fin 19)) (hA : A.card = a) (hB : B.card = b) (hdis : Disjoint A B) :
    ∃ σ : Equiv.Perm (Fin 19),
      (∀ i : Fin 19, i.val < a → σ i ∈ A) ∧
      (∀ i : Fin 19, a ≤ i.val → i.val < a + b → σ i ∈ B) := by
  let P1 : Finset (Fin 19) := Finset.univ.filter fun i : Fin 19 => i.val < a
  let P2 : Finset (Fin 19) := Finset.univ.filter fun i : Fin 19 => a ≤ i.val ∧ i.val < a + b
  have hP1 : P1.card = a := by
    let emb1 : Fin a ↪ Fin 19 :=
      ⟨fun k => ⟨k.val, by omega⟩, fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P1 = Finset.map emb1 Finset.univ := by
      ext x
      simp only [P1, emb1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hP2 : P2.card = b := by
    let emb2 : Fin b ↪ Fin 19 :=
      ⟨fun k => ⟨a + k.val, by omega⟩,
        fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P2 = Finset.map emb2 Finset.univ := by
      ext x
      simp only [P2, emb2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun ⟨hlo, hhi⟩ => ⟨⟨x.val - a, by omega⟩, ?_⟩, ?_⟩
      · apply Fin.ext
        change a + (x.val - a) = x.val
        omega
      · rintro ⟨k, rfl⟩
        exact ⟨by change a ≤ a + k.val; omega, by change a + k.val < a + b; omega⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hPdis : Disjoint P1 P2 := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  let Rsrc : Finset (Fin 19) := (P1 ∪ P2)ᶜ
  let Rdst : Finset (Fin 19) := (A ∪ B)ᶜ
  have hRcard : Rsrc.card = Rdst.card := by
    rw [Finset.card_compl, Finset.card_compl, Finset.card_union_of_disjoint hPdis,
      Finset.card_union_of_disjoint hdis, hP1, hP2, hA, hB]
  let e1 : P1 ≃ A := Fintype.equivOfCardEq (by simp [hP1, hA])
  let e2 : P2 ≃ B := Fintype.equivOfCardEq (by simp [hP2, hB])
  let e3 : Rsrc ≃ Rdst := Fintype.equivOfCardEq (by simp [hRcard])
  let toF : Fin 19 → Fin 19 := fun x =>
    if hx1 : x ∈ P1 then (e1 ⟨x, hx1⟩).1
    else if hx2 : x ∈ P2 then (e2 ⟨x, hx2⟩).1
    else (e3 ⟨x, Finset.mem_compl.mpr (by simp [Finset.mem_union, hx1, hx2])⟩).1
  have hinj : Function.Injective toF := by
    intro x y hxy
    by_cases hx1 : x ∈ P1 <;> by_cases hy1 : y ∈ P1
    · simp only [toF, dif_pos hx1, dif_pos hy1] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · by_cases hy2 : y ∈ P2
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_pos hy2] at hxy
        exact (Finset.disjoint_left.mp hdis (hxy ▸ (e1 _).2) (e2 _).2).elim
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_neg hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_left B (hxy ▸ (e1 _).2))).elim
    · by_cases hx2 : x ∈ P2
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_pos hy1] at hxy
        exact (Finset.disjoint_left.mp hdis (e1 _).2 (hxy ▸ (e2 _).2)).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_pos hy1] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_left B (hxy.symm ▸ (e1 _).2))).elim
    · by_cases hx2 : x ∈ P2 <;> by_cases hy2 : y ∈ P2
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_right A (hxy ▸ (e2 _).2))).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact ((Finset.mem_compl.mp (hxy ▸ (e2 _).2 |> fun _ => (e3 _).2))
          (Finset.mem_union_right A (hxy.symm ▸ (e2 _).2))).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact congrArg Subtype.val (e3.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective toF ⟨hinj, Finite.surjective_of_injective hinj⟩, ?_, ?_⟩
  · intro i hi
    have hmem : i ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    change toF i ∈ A
    simp only [toF, dif_pos hmem]
    exact (e1 _).2
  · intro i hlo hhi
    have hn1 : i ∉ P1 := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hmem2 : i ∈ P2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩
    change toF i ∈ B
    simp only [toF, dif_neg hn1, dif_pos hmem2]
    exact (e2 _).2

private lemma comap_cliqueFree {C : SimpleGraph (Fin 19)} (ht : C.CliqueFree 3)
    (σ : Equiv.Perm (Fin 19)) : (C.comap σ).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact C.isIndepSet_neighborSet_of_triangleFree ht (σ a) hab hac
    (σ.injective.ne (SimpleGraph.Adj.ne hbc)) hbc

private lemma comap_degree {C : SimpleGraph (Fin 19)} (σ : Equiv.Perm (Fin 19)) (v : Fin 19) :
    (C.comap σ).degree v = C.degree (σ v) := by
  let iso : C.comap σ ≃g C := ⟨σ, fun {_ _} => Iff.rfl⟩
  exact (iso.degree_eq v).symm

private lemma comap_no_indep {C : SimpleGraph (Fin 19)} {k : ℕ}
    (hno : ∀ I : Finset (Fin 19), I.card = k → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (σ : Equiv.Perm (Fin 19)) :
    ∀ I : Finset (Fin 19), I.card = k → ¬ (C.comap σ).IsIndepSet (I : Set (Fin 19)) := by
  intro I hI hind
  apply hno (I.map σ.toEmbedding) (by rw [Finset.card_map, hI])
  intro x hx y hy hne hadj
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact hind hu hw (fun h => hne (congrArg σ h)) hadj

end Erdos1182OrderTenSplit
end

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-- Regime 1: Maximum degree 8 attained, normalized so `{0..7}` is the 8-element neighborhood
of a degree-8 vertex (hence independent), `{8..11}` is a disjoint independent 4-set, and no
independent 9-set exists. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 8) →
    (∃ v, C.degree v = 8 ∧ ∀ i : Fin 19, i.val < 8 → C.Adj v i) →
    (∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 8 ≤ i.val → i.val < 12 → 8 ≤ j.val → j.val < 12 → ¬ C.Adj i j) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Regime 2: Maximum degree at most 7 with independence number 8, normalized so `{0..7}` is an
independent 8-set, `{8..11}` is a disjoint independent 4-set, and no independent 9-set exists. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 8 ≤ i.val → i.val < 12 → 8 ≤ j.val → j.val < 12 → ¬ C.Adj i j) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Regime 3: Maximum degree at most 7 with independence number 7, normalized so `{0..6}` is an
independent 7-set, `{7..10}` is a disjoint independent 4-set, and no independent 8-set exists. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 19), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Regime 4: Independence number exactly 6 (hence maximum degree at most 6), normalized so
`{0..5}` is an independent 6-set, `{6..9}` is a disjoint independent 4-set, and no independent
7-set exists. -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 6) →
    (∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 6 ≤ i.val → i.val < 10 → 6 ≤ j.val → j.val < 10 → ¬ C.Adj i j) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 C ht hdeg8
  open Erdos1182OrderTenSplit in
  by_cases hind9 : ∃ I : Finset (Fin 19), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 19))
  · obtain ⟨I, hI9, hIind⟩ := hind9
    exact embed_of_indep_nine C ht I hI9 hIind
  · push Not at hind9
    by_cases hhas8 : ∃ v : Fin 19, C.degree v = 8
    · obtain ⟨v₀, hv₀⟩ := hhas8
      let A := C.neighborFinset v₀
      have hAcard : A.card = 8 := (C.card_neighborFinset_eq_degree v₀).trans hv₀
      have hAind : C.IsIndepSet (A : Set (Fin 19)) := by
        simpa [A] using C.isIndepSet_neighborSet_of_triangleFree ht v₀
      have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 19)).card := by
        rw [Finset.card_compl, Fintype.card_fin, hAcard]
        decide
      obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
      have hdis : Disjoint A B :=
        Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
      obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 8 + 4 ≤ 19) A B hAcard hBcard hdis
      apply relabel_found σ
      apply h1 (C.comap σ) (comap_cliqueFree ht σ)
        (fun v => (comap_degree σ v).le.trans (hdeg8 (σ v)))
        ⟨σ.symm v₀, ?_, ?_⟩
        (comap_no_indep hind9 σ)
      · intro i j hi hj hadj
        exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
      · intro i j hi1 hi2 hj1 hj2 hadj
        exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
      · exact (comap_degree (C := C) σ (σ.symm v₀)).trans (by rw [Equiv.apply_symm_apply]; exact hv₀)
      · intro i hi
        have hmem : σ i ∈ A := hσA i hi
        have hadj : C.Adj v₀ (σ i) := (C.mem_neighborFinset v₀ (σ i)).mp hmem
        change C.Adj (σ (σ.symm v₀)) (σ i)
        rwa [Equiv.apply_symm_apply]
    · have hdeg7 : ∀ v : Fin 19, C.degree v ≤ 7 := by
        intro v
        have h8 := hdeg8 v
        have hne : C.degree v ≠ 8 := fun heq => hhas8 ⟨v, heq⟩
        omega
      by_cases hind8 : ∃ I : Finset (Fin 19), I.card = 8 ∧ C.IsIndepSet (I : Set (Fin 19))
      · obtain ⟨A, hAcard, hAind⟩ := hind8
        have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 19)).card := by
          rw [Finset.card_compl, Fintype.card_fin, hAcard]
          decide
        obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
        have hdis : Disjoint A B :=
          Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
        obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 8 + 4 ≤ 19) A B hAcard hBcard hdis
        apply relabel_found σ
        apply h2 (C.comap σ) (comap_cliqueFree ht σ)
          (fun v => (comap_degree σ v).le.trans (hdeg7 (σ v)))
          (comap_no_indep hind9 σ)
        · intro i j hi hj hadj
          exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
        · intro i j hi1 hi2 hj1 hj2 hadj
          exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
      · push Not at hind8
        by_cases hind7 : ∃ I : Finset (Fin 19), I.card = 7 ∧ C.IsIndepSet (I : Set (Fin 19))
        · obtain ⟨A, hAcard, hAind⟩ := hind7
          have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 19)).card := by
            rw [Finset.card_compl, Fintype.card_fin, hAcard]
            decide
          obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
          have hdis : Disjoint A B :=
            Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
          obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 7 + 4 ≤ 19) A B hAcard hBcard hdis
          apply relabel_found σ
          apply h3 (C.comap σ) (comap_cliqueFree ht σ)
            (fun v => (comap_degree σ v).le.trans (hdeg7 (σ v)))
            (comap_no_indep hind8 σ)
          · intro i j hi hj hadj
            exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
          · intro i j hi1 hi2 hj1 hj2 hadj
            exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
        · push Not at hind7
          have hdeg6 : ∀ v : Fin 19, C.degree v ≤ 6 := by
            intro v
            by_contra hgt
            have h7 : 7 ≤ (C.neighborFinset v).card := by
              rw [C.card_neighborFinset_eq_degree v]
              omega
            obtain ⟨I, hIn, hI7⟩ := Finset.exists_subset_card_eq h7
            have hIind : C.IsIndepSet (I : Set (Fin 19)) := by
              intro x hx y hy hne hadj
              exact C.isIndepSet_neighborSet_of_triangleFree ht v
                ((C.mem_neighborFinset v x).mp (hIn hx))
                ((C.mem_neighborFinset v y).mp (hIn hy)) hne hadj
            exact hind7 I hI7 hIind
          obtain ⟨A, hAcard, hAind⟩ := exists_indep_six_nineteen C ht
          have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 19)).card := by
            rw [Finset.card_compl, Fintype.card_fin, hAcard]
            decide
          obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
          have hdis : Disjoint A B :=
            Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
          obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 6 + 4 ≤ 19) A B hAcard hBcard hdis
          apply relabel_found σ
          apply h4 (C.comap σ) (comap_cliqueFree ht σ)
            (fun v => (comap_degree σ v).le.trans (hdeg6 (σ v)))
            (comap_no_indep hind7 σ)
          · intro i j hi hj hadj
            exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
          · intro i j hi1 hi2 hj1 hj2 hadj
            exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1
