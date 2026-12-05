import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1

-- Reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1
-- Credit: @Goodideax
-- Eliminates alpha(C) >= 8 directly via star-embedding at vertex 2 and pigeonhole on the complement,
-- proves R(3,3) <= 6, R(3,4) <= 9, R(3,5) <= 14 to extract secondary independent sets and force
-- min-degree >= 3 in the alpha(C) = 5 case, and normalizes vertex labels into three disjoint regimes.

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

private lemma indep_of_subset {V : Type*} {C : SimpleGraph V} {S T : Finset V}
    (hS : C.IsIndepSet (S : Set V)) (hTS : T ⊆ S) : C.IsIndepSet (T : Set V) :=
  fun _ hx _ hy hne hadj => hS (hTS hx) (hTS hy) hne hadj

private lemma embed_of_indep_nine (C : SimpleGraph (Fin 17))
    (S : Finset (Fin 17)) (hcard : 9 ≤ S.card) (hind : C.IsIndepSet (S : Set (Fin 17))) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  obtain ⟨A, hAS, hA9⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin 9 ≃ A := Fintype.equivOfCardEq (by simp [hA9])
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j _ _ hadj
  exact hind (hAS (e i).2) (hAS (e j).2) hadj.ne hadj

private lemma embed_star_at_two (C : SimpleGraph (Fin 17))
    (S : Finset (Fin 17)) (hS8 : S.card = 8) (hind : C.IsIndepSet (S : Set (Fin 17)))
    (y : Fin 17) (hy : y ∉ S) (hfew : (S.filter (C.Adj y)).card ≤ 4) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  let holes : Finset {i : Fin 9 // i ≠ (2 : Fin 9)} :=
    Finset.univ.filter fun i =>
      (2251801971660822 : ℕ).testBit ((min (2 : Fin 9) i.1).val * 9 + (max (2 : Fin 9) i.1).val)
  have hholes : holes.card = 4 := by decide
  let e : {i : Fin 9 // i ≠ (2 : Fin 9)} ≃ S := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp [hS8])
  let contacts : Finset {i : Fin 9 // i ≠ (2 : Fin 9)} :=
    Finset.univ.filter fun i => C.Adj y (e i).1
  have hbound : contacts.card ≤ (S.filter (C.Adj y)).card := by
    apply Finset.card_le_card_of_injOn (fun i : {i : Fin 9 // i ≠ (2 : Fin 9)} => (e i).1)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(e i).2, (Finset.mem_filter.mp hi).2⟩
    · exact (Subtype.val_injective.comp e.injective).injOn
  obtain ⟨sel, hsel_sub, hsel_card⟩ :=
    Finset.exists_subset_card_eq (hbound.trans (hfew.trans hholes.symm.le))
  obtain ⟨perm, hperm⟩ := Equiv.Perm.exists_map_finset_eq contacts sel hsel_card.symm
  let put : Fin 9 → Fin 17 := fun i => if h : i = 2 then y else (e (perm.symm ⟨i, h⟩)).1
  have hinj : Function.Injective put := by
    intro i j hij
    by_cases hi : i = 2 <;> by_cases hj : j = 2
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
  have allowed : ∀ k : {k : Fin 9 // k ≠ (2 : Fin 9)}, C.Adj y (e (perm.symm k)).1 →
      (2251801971660822 : ℕ).testBit ((min (2 : Fin 9) k.1).val * 9 + (max (2 : Fin 9) k.1).val) = true := by
    intro k hk
    have hmem_c : perm.symm k ∈ contacts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    have hmem_s : k ∈ sel := hperm ▸ Finset.mem_map.mpr ⟨perm.symm k, hmem_c, perm.apply_symm_apply k⟩
    exact (Finset.mem_filter.mp (hsel_sub hmem_s)).2
  by_cases hi : i = 2
  · subst hi
    have hj : j ≠ 2 := hij.ne'
    simp only [put, dif_pos rfl, dif_neg hj] at hadj
    have htrue := allowed ⟨j, hj⟩ hadj
    simp only [min_eq_left hij.le, max_eq_right hij.le] at htrue
    exact Bool.noConfusion (hbit.symm.trans htrue)
  · by_cases hj : j = 2
    · subst hj
      simp only [put, dif_neg hi, dif_pos rfl] at hadj
      have htrue := allowed ⟨i, hi⟩ hadj.symm
      simp only [min_eq_right hij.le, max_eq_left hij.le] at htrue
      exact Bool.noConfusion (hbit.symm.trans htrue)
    · simp only [put, dif_neg hi, dif_neg hj] at hadj
      exact hind (e _).2 (e _).2 hadj.ne hadj

private lemma embed_of_indep_eight (C : SimpleGraph (Fin 17)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 17)) (hS8 : S.card = 8) (hind : C.IsIndepSet (S : Set (Fin 17))) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  by_cases hstar : ∃ y ∉ S, (S.filter (C.Adj y)).card ≤ 4
  · obtain ⟨y, hy, hfew⟩ := hstar
    exact embed_star_at_two C S hS8 hind y hy hfew
  · push Not at hstar
    have hcompl_ind : C.IsIndepSet ((Sᶜ : Finset (Fin 17)) : Set (Fin 17)) := by
      intro x hx y hy hne hadj
      have hdis : Disjoint (S.filter (C.Adj x)) (S.filter (C.Adj y)) := by
        refine Finset.disjoint_left.mpr fun z hzx hzy => ?_
        exact C.isIndepSet_neighborSet_of_triangleFree ht z
          (Finset.mem_filter.mp hzx).2.symm (Finset.mem_filter.mp hzy).2.symm hne hadj
      have hsub : S.filter (C.Adj x) ∪ S.filter (C.Adj y) ⊆ S :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsum := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis, hS8] at hsum
      have hx5 := hstar x (Finset.mem_compl.mp hx)
      have hy5 := hstar y (Finset.mem_compl.mp hy)
      omega
    apply embed_of_indep_nine C Sᶜ _ hcompl_ind
    rw [Finset.card_compl, Fintype.card_fin, hS8]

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

private lemma indep_six_of_deg_le_two (C : SimpleGraph (Fin 17)) (ht : C.CliqueFree 3)
    (v : Fin 17) (hv : C.degree v ≤ 2) :
    ∃ S : Finset (Fin 17), S.card = 6 ∧ C.IsIndepSet (S : Set (Fin 17)) := by
  let W : Finset (Fin 17) := (insert v (C.neighborFinset v))ᶜ
  have hvn : v ∉ C.neighborFinset v := C.notMem_neighborFinset_self v
  have hncard : (C.neighborFinset v).card = C.degree v := C.card_neighborFinset_eq_degree v
  have hWcard : 14 ≤ W.card := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hvn, Fintype.card_fin, hncard]
    omega
  obtain ⟨I, hIW, hI5, hIind⟩ := exists_indep_five C ht W hWcard
  have hvI : v ∉ I := fun h => (Finset.mem_compl.mp (hIW h)) (Finset.mem_insert_self _ _)
  refine ⟨insert v I, by rw [Finset.card_insert_of_notMem hvI, hI5], ?_⟩
  intro x hx y hy hne hadj
  rcases Finset.mem_insert.mp hx with hxv | hxI
  · subst x
    rcases Finset.mem_insert.mp hy with hyv | hyI
    · exact hne hyv.symm
    · exact (Finset.mem_compl.mp (hIW hyI))
        (Finset.mem_insert_of_mem ((C.mem_neighborFinset v y).mpr hadj))
  · rcases Finset.mem_insert.mp hy with hyv | hyI
    · subst y
      exact (Finset.mem_compl.mp (hIW hxI))
        (Finset.mem_insert_of_mem ((C.mem_neighborFinset v x).mpr hadj.symm))
    · exact hIind hxI hyI hne hadj

private lemma relabel_found {C : SimpleGraph (Fin 17)} (σ : Equiv.Perm (Fin 17))
    (h : ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false →
      ¬ (C.comap σ).Adj (f i) (f j)) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans σ.toEmbedding, fun i j hij hbit hadj => hf i j hij hbit hadj⟩

private lemma perm_from_disjoint_sets {a b : ℕ} (hab : a + b ≤ 17)
    (A B : Finset (Fin 17)) (hA : A.card = a) (hB : B.card = b) (hdis : Disjoint A B) :
    ∃ σ : Equiv.Perm (Fin 17),
      (∀ i : Fin 17, i.val < a → σ i ∈ A) ∧
      (∀ i : Fin 17, a ≤ i.val → i.val < a + b → σ i ∈ B) := by
  let P1 : Finset (Fin 17) := Finset.univ.filter fun i : Fin 17 => i.val < a
  let P2 : Finset (Fin 17) := Finset.univ.filter fun i : Fin 17 => a ≤ i.val ∧ i.val < a + b
  have hP1 : P1.card = a := by
    let emb1 : Fin a ↪ Fin 17 :=
      ⟨fun k => ⟨k.val, by omega⟩, fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P1 = Finset.map emb1 Finset.univ := by
      ext x
      simp only [P1, emb1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hP2 : P2.card = b := by
    let emb2 : Fin b ↪ Fin 17 :=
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
  let Rsrc : Finset (Fin 17) := (P1 ∪ P2)ᶜ
  let Rdst : Finset (Fin 17) := (A ∪ B)ᶜ
  have hRcard : Rsrc.card = Rdst.card := by
    rw [Finset.card_compl, Finset.card_compl, Finset.card_union_of_disjoint hPdis,
      Finset.card_union_of_disjoint hdis, hP1, hP2, hA, hB]
  let e1 : P1 ≃ A := Fintype.equivOfCardEq (by simp [hP1, hA])
  let e2 : P2 ≃ B := Fintype.equivOfCardEq (by simp [hP2, hB])
  let e3 : Rsrc ≃ Rdst := Fintype.equivOfCardEq (by simp [hRcard])
  let toF : Fin 17 → Fin 17 := fun x =>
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
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_right A (hxy.symm ▸ (e2 _).2))).elim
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

private lemma comap_cliqueFree {C : SimpleGraph (Fin 17)} (ht : C.CliqueFree 3)
    (σ : Equiv.Perm (Fin 17)) : (C.comap σ).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact C.isIndepSet_neighborSet_of_triangleFree ht (σ a) hab hac
    (σ.injective.ne (SimpleGraph.Adj.ne hbc)) hbc

private lemma comap_degree {C : SimpleGraph (Fin 17)} (σ : Equiv.Perm (Fin 17)) (v : Fin 17) :
    (C.comap σ).degree v = C.degree (σ v) := by
  let iso : C.comap σ ≃g C := ⟨σ, fun {_ _} => Iff.rfl⟩
  exact (iso.degree_eq v).symm

private lemma comap_no_indep {C : SimpleGraph (Fin 17)} {k : ℕ}
    (hno : ∀ I : Finset (Fin 17), I.card = k → ¬ C.IsIndepSet (I : Set (Fin 17)))
    (σ : Equiv.Perm (Fin 17)) :
    ∀ I : Finset (Fin 17), I.card = k → ¬ (C.comap σ).IsIndepSet (I : Set (Fin 17)) := by
  intro I hI hind
  apply hno (I.map σ.toEmbedding) (by rw [Finset.card_map, hI])
  intro x hx y hy hne hadj
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact hind hu hw (fun h => hne (congrArg σ h)) hadj

/-- Regime 1: Maximum degree 7, normalized so `{0..6}` is an independent 7-set, `{7..10}` is a
disjoint independent 4-set, and no independent 8-set exists. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 17), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 17))) →
    (∀ i j : Fin 17, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 17, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Regime 2: Maximum degree at most 6 with an independent 6-set `{0..5}`, a disjoint independent
4-set `{6..9}`, and no independent 8-set. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 6) →
    (∀ I : Finset (Fin 17), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 17))) →
    (∀ i j : Fin 17, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 17, 6 ≤ i.val → i.val < 10 → 6 ≤ j.val → j.val < 10 → ¬ C.Adj i j) →
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Regime 3: Ramsey `(3,6)`-critical host (`3 ≤ deg ≤ 5` everywhere, no independent 6-set),
normalized so `{0..4}` is a maximum independent 5-set and `{5..7}` is a disjoint independent 3-set. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ v, 3 ≤ C.degree v ∧ C.degree v ≤ 5) →
    (∀ I : Finset (Fin 17), I.card = 6 → ¬ C.IsIndepSet (I : Set (Fin 17))) →
    (∀ i j : Fin 17, i.val < 5 → j.val < 5 → ¬ C.Adj i j) →
    (∀ i j : Fin 17, 5 ≤ i.val → i.val < 8 → 5 ≤ j.val → j.val < 8 → ¬ C.Adj i j) →
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 C ht hdeg7
  by_cases hind8 : ∃ I : Finset (Fin 17), I.card = 8 ∧ C.IsIndepSet (I : Set (Fin 17))
  · obtain ⟨I, hI8, hIind⟩ := hind8
    exact embed_of_indep_eight C ht I hI8 hIind
  push Not at hind8
  by_cases hhas7 : ∃ v : Fin 17, C.degree v = 7
  · obtain ⟨v₀, hv₀⟩ := hhas7
    let A := C.neighborFinset v₀
    have hAcard : A.card = 7 := (C.card_neighborFinset_eq_degree v₀).trans hv₀
    have hAind : C.IsIndepSet (A : Set (Fin 17)) := by
      simpa [A] using C.isIndepSet_neighborSet_of_triangleFree ht v₀
    have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 17)).card := by
      rw [Finset.card_compl, Fintype.card_fin, hAcard]
      decide
    obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
    have hdis : Disjoint A B :=
      Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
    obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 7 + 4 ≤ 17) A B hAcard hBcard hdis
    apply relabel_found σ
    apply h1 (C.comap σ) (comap_cliqueFree ht σ)
      (fun v => (comap_degree σ v).le.trans (hdeg7 (σ v)))
      (comap_no_indep hind8 σ)
    · intro i j hi hj hadj
      exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
    · intro i j hi1 hi2 hj1 hj2 hadj
      exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
  · have hdeg6 : ∀ v : Fin 17, C.degree v ≤ 6 := by
      intro v
      have h7 := hdeg7 v
      have hne : C.degree v ≠ 7 := fun heq => hhas7 ⟨v, heq⟩
      omega
    by_cases hind6 : ∃ I : Finset (Fin 17), I.card = 6 ∧ C.IsIndepSet (I : Set (Fin 17))
    · obtain ⟨A, hAcard, hAind⟩ := hind6
      have hAc_card : 9 ≤ (Aᶜ : Finset (Fin 17)).card := by
        rw [Finset.card_compl, Fintype.card_fin, hAcard]
        decide
      obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_four C ht Aᶜ hAc_card
      have hdis : Disjoint A B :=
        Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
      obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 6 + 4 ≤ 17) A B hAcard hBcard hdis
      apply relabel_found σ
      apply h2 (C.comap σ) (comap_cliqueFree ht σ)
        (fun v => (comap_degree σ v).le.trans (hdeg6 (σ v)))
        (comap_no_indep hind8 σ)
      · intro i j hi hj hadj
        exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
      · intro i j hi1 hi2 hj1 hj2 hadj
        exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
    · push Not at hind6
      have hdeg35 : ∀ v : Fin 17, 3 ≤ C.degree v ∧ C.degree v ≤ 5 := by
        intro v
        constructor
        · by_contra hlt
          obtain ⟨S, hS6, hSind⟩ := indep_six_of_deg_le_two C ht v (by omega)
          exact hind6 S hS6 hSind
        · by_contra hgt
          have h6 : C.degree v = 6 := by have := hdeg6 v; omega
          have hncard : (C.neighborFinset v).card = 6 :=
            (C.card_neighborFinset_eq_degree v).trans h6
          have hnind : C.IsIndepSet ((C.neighborFinset v : Finset (Fin 17)) : Set (Fin 17)) := by
            simpa using C.isIndepSet_neighborSet_of_triangleFree ht v
          exact hind6 (C.neighborFinset v) hncard hnind
      obtain ⟨A, _, hAcard, hAind⟩ :=
        exists_indep_five C ht Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; decide)
      have hAc_card : 6 ≤ (Aᶜ : Finset (Fin 17)).card := by
        rw [Finset.card_compl, Fintype.card_fin, hAcard]
        decide
      obtain ⟨B, hBAc, hBcard, hBind⟩ := exists_indep_three C ht Aᶜ hAc_card
      have hdis : Disjoint A B :=
        Finset.disjoint_left.mpr fun x hxA hxB => (Finset.mem_compl.mp (hBAc hxB)) hxA
      obtain ⟨σ, hσA, hσB⟩ := perm_from_disjoint_sets (by decide : 5 + 3 ≤ 17) A B hAcard hBcard hdis
      apply relabel_found σ
      apply h3 (C.comap σ) (comap_cliqueFree ht σ)
        (fun v => by
          have hd := comap_degree (C := C) σ v
          exact ⟨hd.symm ▸ (hdeg35 (σ v)).1, hd.le.trans (hdeg35 (σ v)).2⟩)
        (comap_no_indep hind6 σ)
      · intro i j hi hj hadj
        exact hAind (hσA i hi) (hσA j hj) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj
      · intro i j hi1 hi2 hj1 hj2 hadj
        exact hBind (hσB i hi1 hi2) (hσB j hj1 hj2) (σ.injective.ne (SimpleGraph.Adj.ne hadj)) hadj

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1
