import OMAStatements.S_oeis_a296625

/-!
# Disproof of Gus Wiseman's conjecture for OEIS A296625

We refute `OMA.S_oeis_a296625.main` at `n = 7` by establishing exact counting bijections from
Littlewood-Richardson skew tableaux (`totalLRMultiplicity 7`) and Young-diagram domino tilings
(`totalDominoTilings 14`) to computable backtracking evaluators, and verifying `660 ≠ 650` via
`decide +kernel`.
-/

namespace OEISA296625

open OMA.S_oeis_a296625

section Helpers

lemma ncard_biUnion_finset_eq {α β : Type*} [DecidableEq β]
    (B : Finset β) (F : β → Set α) (hFin : ∀ b ∈ B, (F b).Finite)
    (hDisj : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 → Disjoint (F b1) (F b2)) :
    (⋃ b ∈ B, F b).ncard = ∑ b ∈ B, (F b).ncard := by
  classical
  induction B using Finset.induction with
  | empty => simp
  | @insert b s hb ih =>
    have hbFin : (F b).Finite := hFin b (Finset.mem_insert_self b s)
    have hsFin : (⋃ c ∈ s, F c).Finite :=
      Set.Finite.biUnion s.finite_toSet fun c hc => hFin c (Finset.mem_insert_of_mem hc)
    have hDisjbs : Disjoint (F b) (⋃ c ∈ s, F c) := by
      rw [Set.disjoint_iUnion₂_right]
      intro c hc
      exact hDisj b (Finset.mem_insert_self b s) c (Finset.mem_insert_of_mem hc)
        (fun h => hb (h ▸ hc))
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hDisjbs hbFin hsFin,
      Finset.sum_insert hb, ih]
    · intro c hc; exact hFin c (Finset.mem_insert_of_mem hc)
    · intro c1 hc1 c2 hc2 hne
      exact hDisj c1 (Finset.mem_insert_of_mem hc1) c2 (Finset.mem_insert_of_mem hc2) hne

lemma ncard_eq_sum_fibers {α β : Type*} [DecidableEq β]
    (A : Set α) (hA : A.Finite) (f : α → β) (B : Finset β)
    (hf : ∀ x ∈ A, f x ∈ B) :
    A.ncard = ∑ b ∈ B, {x ∈ A | f x = b}.ncard := by
  have hEq : A = ⋃ b ∈ B, {x ∈ A | f x = b} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hx; exact ⟨f x, hf x hx, hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩; exact hx
  nth_rw 1 [hEq]
  apply ncard_biUnion_finset_eq
  · intro b _; exact hA.subset fun x hx => hx.1
  · intro b1 _ b2 _ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hne (hx1.2.symm.trans hx2.2)

lemma sum_finset_of_nodup {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup) (f : α → ℕ) :
    ∑ x ∈ L.toFinset, f x = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hL.1), List.map_cons, List.sum_cons,
      ih hL.2]

lemma sum_ico_eq_range_map (lo k : ℕ) (g : ℕ → ℕ) :
    ∑ v ∈ Finset.Ico lo (lo + k), g v = ((List.range k).map fun d => g (lo + d)).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega), List.range_succ, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton, ih]

end Helpers

section Partitions

def ValidPart (m : ℕ) (w : List ℕ) : Prop :=
  w.SortedGE ∧ (∀ x ∈ w, 0 < x) ∧ w.sum = m

def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, rem, maxP + 1 =>
    (if maxP + 1 ≤ rem then
      (partsAux fuel (rem - (maxP + 1)) (maxP + 1)).map ((maxP + 1) :: ·)
    else []) ++ partsAux fuel rem maxP

def partsList (n : ℕ) : List (List ℕ) :=
  partsAux (2 * n + 2) n n

lemma mem_partsAux (fuel rem maxP : ℕ) (hfuel : rem + maxP + 1 ≤ fuel) (w : List ℕ) :
    w ∈ partsAux fuel rem maxP ↔ w.SortedGE ∧ (∀ x ∈ w, 0 < x ∧ x ≤ maxP) ∧ w.sum = rem := by
  induction fuel generalizing rem maxP w with
  | zero => omega
  | succ f ih =>
    cases rem with
    | zero =>
      simp only [partsAux, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by rw [List.sortedGE_iff_pairwise]; simp, by simp, rfl⟩
      · rintro ⟨_, hpos, hsum⟩
        cases w with
        | nil => rfl
        | cons h t =>
          have h1 := (hpos h List.mem_cons_self).1
          simp only [List.sum_cons] at hsum
          omega
    | succ r =>
      cases maxP with
      | zero =>
        simp only [partsAux, List.not_mem_nil, false_iff]
        rintro ⟨_, hpos, hsum⟩
        cases w with
        | nil => simp at hsum
        | cons h t =>
          have hh := hpos h List.mem_cons_self
          omega
      | succ p =>
        simp only [partsAux, List.mem_append, Nat.succ_eq_add_one]
        constructor
        · rintro (hmem | hmem)
          · split_ifs at hmem with huse
            · rw [List.mem_map] at hmem
              rcases hmem with ⟨t, ht, rfl⟩
              rw [ih (r + 1 - (p + 1)) (p + 1) (by omega)] at ht
              rcases ht with ⟨htS, htPos, htSum⟩
              refine ⟨?_, ?_, ?_⟩
              · rw [List.sortedGE_iff_pairwise] at htS ⊢
                exact List.Pairwise.cons (fun x hx => (htPos x hx).2) htS
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · omega
                · exact htPos x hx
              · simp only [List.sum_cons, htSum]
                omega
            · simp at hmem
          · rw [ih (r + 1) p (by omega)] at hmem
            rcases hmem with ⟨hwS, hwPos, hwSum⟩
            exact ⟨hwS, fun x hx => ⟨(hwPos x hx).1, by have := (hwPos x hx).2; omega⟩, hwSum⟩
        · rintro ⟨hwS, hwPos, hwSum⟩
          cases w with
          | nil => simp at hwSum
          | cons h t =>
            have hh := hwPos h List.mem_cons_self
            have hle : h ≤ p + 1 := hh.2
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · left
              have huse : p + 1 ≤ r + 1 := by
                have := Nat.le_add_right (p + 1) t.sum
                simpa [List.sum_cons] using this.trans_eq hwSum
              rw [if_pos huse, List.mem_map]
              refine ⟨t, ?_, rfl⟩
              rw [ih (r + 1 - (p + 1)) (p + 1) (by omega)]
              rw [List.sortedGE_iff_pairwise] at hwS
              rcases List.pairwise_cons.mp hwS with ⟨htle, htS⟩
              refine ⟨List.sortedGE_iff_pairwise.mpr htS, ?_, ?_⟩
              · intro x hx
                exact ⟨(hwPos x (List.mem_cons_of_mem (p + 1) hx)).1, htle x hx⟩
              · simp only [List.sum_cons] at hwSum
                omega
            · right
              rw [ih (r + 1) p (by omega)]
              refine ⟨hwS, ?_, hwSum⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨hh.1, by omega⟩
              · rw [List.sortedGE_iff_pairwise] at hwS
                have hxle := (List.pairwise_cons.mp hwS).1 x hx
                exact ⟨(hwPos x (List.mem_cons_of_mem h hx)).1, by omega⟩

lemma nodup_partsAux (fuel rem maxP : ℕ) (hfuel : rem + maxP + 1 ≤ fuel) :
    (partsAux fuel rem maxP).Nodup := by
  induction fuel generalizing rem maxP with
  | zero => omega
  | succ f ih =>
    cases rem with
    | zero => simp [partsAux]
    | succ r =>
      cases maxP with
      | zero => simp [partsAux]
      | succ p =>
        simp only [partsAux, List.nodup_append, Nat.succ_eq_add_one]
        refine ⟨?_, ih (r + 1) p (by omega), ?_⟩
        · split_ifs with huse
          · exact (ih (r + 1 - (p + 1)) (p + 1) (by omega)).map
              (fun a b hab => (List.cons.inj hab).2)
          · exact List.nodup_nil
        · intro w hw1 w2 hw2
          split_ifs at hw1 with huse
          · rw [List.mem_map] at hw1
            rcases hw1 with ⟨t, _, rfl⟩
            change w2 ∈ partsAux f (r + 1) p at hw2
            rw [mem_partsAux f (r + 1) p (by omega)] at hw2
            rintro rfl
            have hp := (hw2.2.1 (p + 1) List.mem_cons_self).2
            omega
          · simp at hw1

lemma mem_partsList_iff (n : ℕ) (w : List ℕ) :
    w ∈ partsList n ↔ ValidPart n w := by
  unfold partsList ValidPart
  rw [mem_partsAux (2 * n + 2) n n (by omega)]
  constructor
  · rintro ⟨hwS, hwPos, hwSum⟩
    exact ⟨hwS, fun x hx => (hwPos x hx).1, hwSum⟩
  · rintro ⟨hwS, hwPos, hwSum⟩
    refine ⟨hwS, fun x hx => ⟨hwPos x hx, ?_⟩, hwSum⟩
    exact hwSum ▸ List.le_sum_of_mem hx

lemma nodup_partsList (n : ℕ) : (partsList n).Nodup :=
  nodup_partsAux (2 * n + 2) n n (by omega)

lemma card_cellsOfRowLens (w : List ℕ) :
    (YoungDiagram.cellsOfRowLens w).card = w.sum := by
  induction w with
  | nil => simp [YoungDiagram.cellsOfRowLens]
  | cons a t ih =>
    rw [YoungDiagram.cellsOfRowLens, Finset.card_union_of_disjoint]
    · simp [Finset.card_map, ih, List.sum_cons]
    · rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ hi hj
      simp only [Finset.mem_product, Finset.mem_singleton] at hi
      simp only [Finset.mem_map] at hj
      rcases hj with ⟨⟨a', b'⟩, _, hj'⟩
      simp at hj'
      omega

lemma card_ofRowLens (w : List ℕ) (hw : w.SortedGE) :
    (YoungDiagram.ofRowLens w hw).card = w.sum :=
  card_cellsOfRowLens w

lemma rowLen_ofRowLens_getD {w : List ℕ} (hw : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = w.getD i 0 := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    rw [YoungDiagram.rowLen, Nat.find_eq_zero]
    rw [YoungDiagram.mem_ofRowLens]
    rintro ⟨hlt, _⟩
    exact hi hlt

lemma mem_ofRowLens_getD {w : List ℕ} (hw : w.SortedGE) {i j : ℕ} :
    (i, j) ∈ YoungDiagram.ofRowLens w hw ↔ j < w.getD i 0 := by
  rw [YoungDiagram.mem_ofRowLens]
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact ⟨fun ⟨hlt, _⟩ => absurd hlt hi, fun h => absurd h (Nat.not_lt_zero _)⟩

lemma rowLens_mem_partsList {ν : YoungDiagram} {m : ℕ} (hν : ν.card = m) :
    ν.rowLens ∈ partsList m := by
  rw [mem_partsList_iff]
  refine ⟨ν.rowLens_sorted, ν.pos_of_mem_rowLens, ?_⟩
  rw [← card_ofRowLens ν.rowLens ν.rowLens_sorted, YoungDiagram.ofRowLens_to_rowLens_eq_self, hν]

lemma youngDiagram_finite_card (m : ℕ) :
    {ν : YoungDiagram | ν.card = m}.Finite := by
  let f : {ν : YoungDiagram // ν.card = m} → {w // w ∈ partsList m} :=
    fun ν => ⟨ν.1.rowLens, rowLens_mem_partsList ν.2⟩
  have hf : Function.Injective f := by
    intro ν1 ν2 h
    apply Subtype.ext
    have hrl : ν1.1.rowLens = ν2.1.rowLens := congrArg Subtype.val h
    rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ν1.1),
      ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ν2.1)]
    congr 1
  have hFinSub : Finite {ν : YoungDiagram // ν.card = m} := Finite.of_injective f hf
  exact Set.finite_coe_iff.mp hFinSub

end Partitions

section DominoTilings

def cellsOfList (w : List ℕ) : List (ℕ × ℕ) :=
  (List.range w.length).flatMap fun i =>
    (List.range (w.getD i 0)).map fun j => (i, j)

def countTilingsList : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 1
  | 0, _ :: _ => 0
  | fuel + 1, (i, j) :: rest =>
    (if (i, j + 1) ∈ rest then countTilingsList fuel (rest.erase (i, j + 1)) else 0) +
    (if (i + 1, j) ∈ rest then countTilingsList fuel (rest.erase (i + 1, j)) else 0)

def totalDomFast (m : ℕ) : ℕ :=
  ((partsList m).map fun nu => countTilingsList m (cellsOfList nu)).sum

def lexLt (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

lemma pairwise_lexLt_cellsOfList (w : List ℕ) : (cellsOfList w).Pairwise lexLt := by
  unfold cellsOfList
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp ?_
    intro j1 j2 hj
    exact Or.inr ⟨rfl, hj⟩
  · refine List.pairwise_lt_range.imp ?_
    intro i1 i2 hi p1 hp1 p2 hp2
    rw [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨j1, _, rfl⟩
    rcases hp2 with ⟨j2, _, rfl⟩
    exact Or.inl hi

lemma mem_cellsOfList_iff (w : List ℕ) (hw : w.SortedGE) (c : ℕ × ℕ) :
    c ∈ cellsOfList w ↔ c ∈ (YoungDiagram.ofRowLens w hw).cells := by
  rcases c with ⟨i, j⟩
  rw [YoungDiagram.mem_cells, mem_ofRowLens_getD]
  unfold cellsOfList
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i', _, j', hj', rfl, rfl⟩
    exact hj'
  · intro hj
    refine ⟨i, ?_, j, hj, rfl, rfl⟩
    by_contra hnot
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hnot)] at hj
    omega

lemma length_cellsOfList (w : List ℕ) : (cellsOfList w).length = w.sum := by
  unfold cellsOfList
  have h1 : ∀ k : ℕ, ((List.range k).flatMap fun i =>
      (List.range (w.getD i 0)).map fun j => (i, j)).length =
      ((List.range k).map fun i => w.getD i 0).sum := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        List.length_map, List.length_range, ih, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
  rw [h1]
  have h2 : (List.range w.length).map (fun i => w.getD i 0) = w := by
    apply List.ext_getElem
    · simp
    · intro i _ hi2
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi2]
  rw [h2]

def IsDominoSet (S : Finset (ℕ × ℕ)) (D : Finset (Finset (ℕ × ℕ))) : Prop :=
  (∀ d ∈ D, IsDomino d) ∧
  (D : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id ∧
  D.biUnion id = S

lemma isDomino_nonempty {d : Finset (ℕ × ℕ)} (hd : IsDomino d) : d.Nonempty := by
  rcases hd with ⟨i, j, rfl | rfl⟩ <;> exact ⟨(i, j), by simp⟩

lemma finite_dominoSet (S : Finset (ℕ × ℕ)) :
    {D : Finset (Finset (ℕ × ℕ)) | IsDominoSet S D}.Finite := by
  refine (S.powerset.powerset.finite_toSet).subset ?_
  intro D hD
  simp only [Finset.mem_coe, Finset.mem_powerset]
  intro d hd
  rw [Finset.mem_powerset, ← hD.2.2]
  exact Finset.subset_biUnion_of_mem id hd

lemma ncard_dominoSet_insert_step (i j : ℕ) (q : ℕ × ℕ) (rest : List (ℕ × ℕ))
    (hfresh : (i, j) ∉ rest) (hnodup : rest.Nodup) (hq : q ∈ rest)
    (hdom : IsDomino ({(i, j), q} : Finset (ℕ × ℕ))) :
    {D : Finset (Finset (ℕ × ℕ)) |
      IsDominoSet (insert (i, j) rest.toFinset) D ∧ {(i, j), q} ∈ D}.ncard =
    {D' : Finset (Finset (ℕ × ℕ)) |
      IsDominoSet (rest.erase q).toFinset D'}.ncard := by
  let d : Finset (ℕ × ℕ) := {(i, j), q}
  have hdisj_d : Disjoint d (rest.erase q).toFinset := by
    rw [Finset.disjoint_left]
    intro x hx hxrest
    rw [List.mem_toFinset] at hxrest
    simp only [d, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hfresh (List.erase_subset hxrest)
    · exact (List.Nodup.not_mem_erase hnodup) hxrest
  have hunion : d ∪ (rest.erase q).toFinset = insert (i, j) rest.toFinset := by
    ext x
    simp only [d, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
    constructor
    · rintro ((rfl | rfl) | hx)
      · exact Or.inl rfl
      · exact Or.inr hq
      · exact Or.inr (List.erase_subset hx)
    · rintro (rfl | hx)
      · exact Or.inl (Or.inl rfl)
      · by_cases hxq : x = q
        · exact Or.inl (Or.inr hxq)
        · exact Or.inr ((List.mem_erase_of_ne hxq).mpr hx)
  refine Set.ncard_congr (fun D _ => D.erase d) ?_ ?_ ?_
  · intro D ⟨⟨hdDom, hdDisj, hdUnion⟩, hdIn⟩
    refine ⟨fun e he => hdDom e (Finset.erase_subset _ _ he), ?_, ?_⟩
    · exact hdDisj.subset (by simp)
    · have hbu : insert d (D.erase d) = D := Finset.insert_erase hdIn
      have h1 : d ∪ (D.erase d).biUnion id = insert (i, j) rest.toFinset := by
        change id d ∪ (D.erase d).biUnion id = insert (i, j) rest.toFinset
        rw [← Finset.biUnion_insert, hbu, hdUnion]
      have hdisj2 : Disjoint d ((D.erase d).biUnion id) := by
        rw [Finset.disjoint_biUnion_right]
        intro e he
        exact hdDisj hdIn (Finset.erase_subset _ _ he) (Finset.ne_of_mem_erase he).symm
      ext x
      have hx1 : x ∈ d ∨ x ∈ (D.erase d).biUnion id ↔ x ∈ insert (i, j) rest.toFinset := by
        simpa [Finset.mem_union] using Finset.ext_iff.mp h1 x
      have hx2 : x ∈ d ∨ x ∈ (rest.erase q).toFinset ↔ x ∈ insert (i, j) rest.toFinset := by
        simpa [Finset.mem_union] using Finset.ext_iff.mp hunion x
      have hxdisj1 : x ∈ d → x ∉ (D.erase d).biUnion id :=
        fun a b => Finset.disjoint_left.mp hdisj2 a b
      have hxdisj2 : x ∈ d → x ∉ (rest.erase q).toFinset :=
        fun a b => Finset.disjoint_left.mp hdisj_d a b
      tauto
  · intro D1 D2 h1 h2 heq
    have hs1 := Finset.insert_erase h1.2
    have hs2 := Finset.insert_erase h2.2
    rw [← hs1, ← hs2, heq]
  · intro D' ⟨hdDom', hdDisj', hdUnion'⟩
    have hdNotIn : d ∉ D' := by
      intro hdIn
      have hsub : d ⊆ (rest.erase q).toFinset := hdUnion' ▸ Finset.subset_biUnion_of_mem id hdIn
      have hij : (i, j) ∈ d := by simp [d]
      exact (Finset.disjoint_left.mp hdisj_d hij) (hsub hij)
    refine ⟨insert d D', ⟨⟨?_, ?_, ?_⟩, Finset.mem_insert_self _ _⟩, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hdom
      · exact hdDom' e he
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hdNotIn]
      refine ⟨hdDisj', fun e he => ?_⟩
      change Disjoint d e
      refine Finset.disjoint_left.mpr fun x hxd hxe => ?_
      have hsub : e ⊆ (rest.erase q).toFinset :=
        hdUnion' ▸ Finset.subset_biUnion_of_mem id he
      exact Finset.disjoint_left.mp hdisj_d hxd (hsub hxe)
    · rw [Finset.biUnion_insert]
      change d ∪ D'.biUnion id = insert (i, j) rest.toFinset
      rw [hdUnion', hunion]
    · exact Finset.erase_insert hdNotIn

lemma ncard_dominoSet_eq (fuel : ℕ) (cs : List (ℕ × ℕ))
    (hlen : cs.length ≤ fuel) (hsort : cs.Pairwise lexLt) :
    {D : Finset (Finset (ℕ × ℕ)) | IsDominoSet cs.toFinset D}.ncard =
      countTilingsList fuel cs := by
  induction fuel generalizing cs with
  | zero =>
    have hcs : cs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hcs
    have hSet : {D : Finset (Finset (ℕ × ℕ)) | IsDominoSet (∅ : Finset (ℕ × ℕ)) D} = {∅} := by
      ext D
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hD
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        have hsub : d ⊆ ∅ := hD.2.2 ▸ Finset.subset_biUnion_of_mem id hd
        rcases isDomino_nonempty (hD.1 d hd) with ⟨x, hx⟩
        exact Finset.notMem_empty x (hsub hx)
      · rintro rfl
        exact ⟨by simp, by simp, by simp⟩
    simp [countTilingsList, hSet]
  | succ f ih =>
    cases cs with
    | nil =>
      have hSet : {D : Finset (Finset (ℕ × ℕ)) | IsDominoSet (∅ : Finset (ℕ × ℕ)) D} = {∅} := by
        ext D
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hD
          rw [Finset.eq_empty_iff_forall_notMem]
          intro d hd
          have hsub : d ⊆ ∅ := hD.2.2 ▸ Finset.subset_biUnion_of_mem id hd
          rcases isDomino_nonempty (hD.1 d hd) with ⟨x, hx⟩
          exact Finset.notMem_empty x (hsub hx)
        · rintro rfl
          exact ⟨by simp, by simp, by simp⟩
      simp [countTilingsList, hSet]
    | cons p rest =>
      rcases p with ⟨i, j⟩
      rcases List.pairwise_cons.mp hsort with ⟨hlex, hsortRest⟩
      have hnodupRest : rest.Nodup :=
        hsortRest.imp (fun {a b} hab h => by subst h; rcases hab with h1 | ⟨_, h2⟩ <;> omega)
      have hfresh : (i, j) ∉ rest := by
        intro hm
        rcases hlex _ hm with h1 | ⟨_, h2⟩ <;> omega
      let dH : Finset (ℕ × ℕ) := {(i, j), (i, j + 1)}
      let dV : Finset (ℕ × ℕ) := {(i, j), (i + 1, j)}
      have hdH_dom : IsDomino dH := ⟨i, j, Or.inr rfl⟩
      have hdV_dom : IsDomino dV := ⟨i, j, Or.inl rfl⟩
      have hneHV : dH ≠ dV := by
        intro heq
        have hm : (i, j + 1) ∈ dV := heq ▸ by simp [dH]
        simp only [dV, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
        omega
      let SH := {D : Finset (Finset (ℕ × ℕ)) |
        IsDominoSet (insert (i, j) rest.toFinset) D ∧ dH ∈ D}
      let SV := {D : Finset (Finset (ℕ × ℕ)) |
        IsDominoSet (insert (i, j) rest.toFinset) D ∧ dV ∈ D}
      have hSplit : {D : Finset (Finset (ℕ × ℕ)) |
          IsDominoSet ((i, j) :: rest).toFinset D} = SH ∪ SV := by
        ext D
        rw [List.toFinset_cons]
        simp only [Set.mem_ofPred_eq, Set.mem_union, SH, SV]
        constructor
        · intro hD
          have hij : (i, j) ∈ D.biUnion id := by rw [hD.2.2]; exact Finset.mem_insert_self _ _
          rw [Finset.mem_biUnion] at hij
          rcases hij with ⟨d, hdD, hijd⟩
          have hdsub : d ⊆ insert (i, j) rest.toFinset :=
            hD.2.2 ▸ Finset.subset_biUnion_of_mem id hdD
          rcases hD.1 d hdD with ⟨a, b, rfl | rfl⟩
          · dsimp at hijd
            rw [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hijd
            rcases hijd with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · right
              have hdeq : ({(a, b), (a + 1, b)} : Finset (ℕ × ℕ)) = dV := by
                rw [← h1, ← h2]
              exact ⟨hD, hdeq ▸ hdD⟩
            · exfalso
              have hm : (a, b) ∈ insert (i, j) rest.toFinset := hdsub (by simp)
              simp only [Finset.mem_insert, List.mem_toFinset, Prod.mk.injEq] at hm
              rcases hm with ⟨h3, _⟩ | hm
              · omega
              · rcases hlex _ hm with hl | ⟨hl, _⟩ <;> omega
          · dsimp at hijd
            rw [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hijd
            rcases hijd with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have hdeq : ({(a, b), (a, b + 1)} : Finset (ℕ × ℕ)) = dH := by
                rw [← h1, ← h2]
              exact ⟨hD, hdeq ▸ hdD⟩
            · exfalso
              have hm : (a, b) ∈ insert (i, j) rest.toFinset := hdsub (by simp)
              simp only [Finset.mem_insert, List.mem_toFinset, Prod.mk.injEq] at hm
              rcases hm with ⟨_, h3⟩ | hm
              · omega
              · rcases hlex _ hm with hl | ⟨_, hl⟩ <;> omega
        · rintro (⟨hD, _⟩ | ⟨hD, _⟩) <;> exact hD
      have hDisjHV : Disjoint SH SV := by
        rw [Set.disjoint_left]
        intro D h1 h2
        have hdis := h1.1.2.1 h1.2 h2.2 hneHV
        have hij1 : (i, j) ∈ dH := by simp [dH]
        have hij2 : (i, j) ∈ dV := by simp [dV]
        exact (Finset.disjoint_left.mp hdis hij1) hij2
      have hFinS := finite_dominoSet (insert (i, j) rest.toFinset)
      have hFinH : SH.Finite := hFinS.subset (fun _ h => h.1)
      have hFinV : SV.Finite := hFinS.subset (fun _ h => h.1)
      rw [hSplit, Set.ncard_union_eq hDisjHV hFinH hFinV]
      simp only [countTilingsList]
      congr 1
      · by_cases hH : (i, j + 1) ∈ rest
        · rw [if_pos hH, ncard_dominoSet_insert_step i j (i, j + 1) rest hfresh hnodupRest hH hdH_dom]
          refine ih (rest.erase (i, j + 1)) ?_ (hsortRest.sublist List.erase_sublist)
          have hsub : (rest.erase (i, j + 1)).length ≤ rest.length := List.length_erase_le
          simp only [List.length_cons] at hlen
          omega
        · rw [if_neg hH]
          have hSH : SH = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro D ⟨hD, hdIn⟩
            have hsub : dH ⊆ insert (i, j) rest.toFinset :=
              hD.2.2 ▸ Finset.subset_biUnion_of_mem id hdIn
            have hm : (i, j + 1) ∈ insert (i, j) rest.toFinset := hsub (by simp [dH])
            simp only [Finset.mem_insert, List.mem_toFinset, Prod.mk.injEq] at hm
            rcases hm with ⟨_, hbad⟩ | hm
            · omega
            · exact hH hm
          rw [hSH, Set.ncard_empty]
      · by_cases hV : (i + 1, j) ∈ rest
        · rw [if_pos hV, ncard_dominoSet_insert_step i j (i + 1, j) rest hfresh hnodupRest hV hdV_dom]
          refine ih (rest.erase (i + 1, j)) ?_ (hsortRest.sublist List.erase_sublist)
          have hsub : (rest.erase (i + 1, j)).length ≤ rest.length := List.length_erase_le
          simp only [List.length_cons] at hlen
          omega
        · rw [if_neg hV]
          have hSV : SV = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro D ⟨hD, hdIn⟩
            have hsub : dV ⊆ insert (i, j) rest.toFinset :=
              hD.2.2 ▸ Finset.subset_biUnion_of_mem id hdIn
            have hm : (i + 1, j) ∈ insert (i, j) rest.toFinset := hsub (by simp [dV])
            simp only [Finset.mem_insert, List.mem_toFinset, Prod.mk.injEq] at hm
            rcases hm with ⟨hbad, _⟩ | hm
            · omega
            · exact hV hm
          rw [hSV, Set.ncard_empty]

theorem totalDominoTilings_eq (m : ℕ) : totalDominoTilings m = totalDomFast m := by
  unfold totalDominoTilings totalDomFast
  have hFinAll : {p : YoungDiagram × Finset (Finset (ℕ × ℕ)) |
      p.1.card = m ∧ IsDominoTiling p.1 p.2}.Finite := by
    let g : {p : YoungDiagram × Finset (Finset (ℕ × ℕ)) //
        p.1.card = m ∧ IsDominoTiling p.1 p.2} →
        Σ ν : {ν : YoungDiagram // ν.card = m},
          {D : Finset (Finset (ℕ × ℕ)) // IsDominoSet ν.1.cells D} :=
      fun p => ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩
    have hg : Function.Injective g := by
      intro p1 p2 h
      apply Subtype.ext
      ext1
      · exact congrArg (fun x => x.1.1) h
      · simpa using congrArg (fun x => x.2.1) h
    have : Finite {ν : YoungDiagram // ν.card = m} :=
      Set.finite_coe_iff.mp (youngDiagram_finite_card m)
    have : ∀ ν : {ν : YoungDiagram // ν.card = m},
        Finite {D : Finset (Finset (ℕ × ℕ)) // IsDominoSet ν.1.cells D} :=
      fun ν => Set.finite_coe_iff.mp (finite_dominoSet ν.1.cells)
    exact Set.finite_coe_iff.mp (Finite.of_injective g hg)
  rw [ncard_eq_sum_fibers _ hFinAll (fun p => p.1.rowLens) (partsList m).toFinset
    (fun p hp => List.mem_toFinset.mpr (rowLens_mem_partsList hp.1))]
  rw [sum_finset_of_nodup (partsList m) (nodup_partsList m)]
  congr 1
  apply List.map_congr_left
  intro w hw
  have hvp := (mem_partsList_iff m w).mp hw
  have hFib : {x ∈ {p : YoungDiagram × Finset (Finset (ℕ × ℕ)) |
        p.1.card = m ∧ IsDominoTiling p.1 p.2} | x.1.rowLens = w}.ncard =
      {D : Finset (Finset (ℕ × ℕ)) | IsDominoSet (cellsOfList w).toFinset D}.ncard := by
    refine Set.ncard_congr (fun p _ => p.2) ?_ ?_ ?_
    · rintro ⟨ν, D⟩ ⟨⟨_, hDom⟩, rfl⟩
      have hcells : (cellsOfList ν.rowLens).toFinset = ν.cells := by
        ext c
        rw [List.mem_toFinset, mem_cellsOfList_iff _ ν.rowLens_sorted,
          YoungDiagram.ofRowLens_to_rowLens_eq_self, YoungDiagram.mem_cells]
      rwa [hcells]
    · rintro ⟨ν1, D1⟩ ⟨ν2, D2⟩ ⟨_, rfl⟩ ⟨_, h2⟩ heq
      have hν : ν1 = ν2 := by
        rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ν1),
          ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ν2)]
        congr 1; exact h2.symm
      exact Prod.ext hν heq
    · intro D hD
      let ν := YoungDiagram.ofRowLens w hvp.1
      have hrl : ν.rowLens = w := YoungDiagram.rowLens_ofRowLens_eq_self hvp.2.1
      have hcells : (cellsOfList w).toFinset = ν.cells := by
        ext c
        rw [List.mem_toFinset, mem_cellsOfList_iff w hvp.1, YoungDiagram.mem_cells]
      have hcard : ν.card = m := by rw [card_ofRowLens w hvp.1, hvp.2.2]
      exact ⟨(ν, D), ⟨⟨hcard, ⟨hD.1, hD.2.1, hD.2.2.trans hcells⟩⟩, hrl⟩, rfl⟩
  rw [hFib]
  apply ncard_dominoSet_eq m (cellsOfList w)
  · rw [length_cellsOfList, hvp.2.2]
  · exact pairwise_lexLt_cellsOfList w

end DominoTilings

section LRTableaux

def listLe (lam mu : List ℕ) : Bool :=
  (List.range lam.length).all fun i => lam.getD i 0 ≤ mu.getD i 0

def skewCellsList (lam mu : List ℕ) : List (ℕ × ℕ) :=
  (List.range mu.length).flatMap fun i =>
    let a := lam.getD i 0
    let b := mu.getD i 0
    ((List.range (b - a)).map fun t => (i, a + t)).reverse

def lookupGrid (g : List ((ℕ × ℕ) × ℕ)) (p : ℕ × ℕ) : Option ℕ :=
  match g.find? (fun x => x.1 == p) with
  | some (_, v) => some v
  | none => none

def incrCnt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c :: cs, 0 => (c + 1) :: cs
  | c :: cs, k + 1 => c :: incrCnt cs k

def btLR (lam : List ℕ) : ℕ → List (ℕ × ℕ) → List ℕ → List ((ℕ × ℕ) × ℕ) → ℕ
  | _, [], cnt, _ => if cnt == lam then 1 else 0
  | 0, _ :: _, _, _ => 0
  | fuel + 1, (i, j) :: rest, cnt, pref =>
    let hi := match lookupGrid pref (i, j + 1) with | some v => v | none => lam.length - 1
    let lo := if i = 0 then 0 else
      match lookupGrid pref (i - 1, j) with | some v => v + 1 | none => 0
    if hi < lo then 0 else
      ((List.range (hi - lo + 1)).map fun d =>
        let v := lo + d
        if cnt.getD v 0 < lam.getD v 0 ∧ (v = 0 ∨ cnt.getD v 0 < cnt.getD (v - 1) 0) then
          btLR lam fuel rest (incrCnt cnt v) (((i, j), v) :: pref)
        else 0).sum

def countLRFast (lam mu : List ℕ) : ℕ :=
  if listLe lam mu then
    let cs := skewCellsList lam mu
    btLR lam cs.length cs (List.replicate lam.length 0) []
  else 0

def totalLRFast (n : ℕ) : ℕ :=
  let ps := partsList n
  let qs := partsList (2 * n)
  (ps.map fun lam => (qs.map fun mu => countLRFast lam mu).sum).sum

def revRowLt (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 < a.2)

lemma listLe_iff {lam mu : List ℕ} (hlam : lam.SortedGE) (hmu : mu.SortedGE) :
    listLe lam mu = true ↔ YoungDiagram.ofRowLens lam hlam ≤ YoungDiagram.ofRowLens mu hmu := by
  unfold listLe
  rw [List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  constructor
  · intro h c hc
    rw [mem_ofRowLens_getD] at hc ⊢
    by_cases hi : c.1 < lam.length
    · exact Nat.lt_of_lt_of_le hc (h c.1 hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)] at hc
      omega
  · intro h i _
    by_cases h0 : lam.getD i 0 = 0
    · rw [h0]; exact Nat.zero_le _
    · have hc : (i, lam.getD i 0 - 1) ∈ YoungDiagram.ofRowLens lam hlam := by
        rw [mem_ofRowLens_getD]; omega
      have hc' := h hc
      rw [mem_ofRowLens_getD] at hc'
      omega

lemma mem_skewCellsList_iff {lam mu : List ℕ} (hlam : lam.SortedGE) (hmu : mu.SortedGE)
    (c : ℕ × ℕ) :
    c ∈ skewCellsList lam mu ↔
      c ∈ (YoungDiagram.ofRowLens mu hmu).cells \ (YoungDiagram.ofRowLens lam hlam).cells := by
  rcases c with ⟨i, j⟩
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    mem_ofRowLens_getD, mem_ofRowLens_getD]
  unfold skewCellsList
  simp only [List.mem_flatMap, List.mem_range, List.mem_reverse, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', _, t, ht, rfl, rfl⟩
    omega
  · rintro ⟨hjmu, hjlam⟩
    refine ⟨i, ?_, j - lam.getD i 0, by omega, rfl, by omega⟩
    by_contra hnot
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hnot)] at hjmu
    omega

lemma pairwise_revRowLt_skewCellsList (lam mu : List ℕ) :
    (skewCellsList lam mu).Pairwise revRowLt := by
  unfold skewCellsList
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    rw [List.pairwise_reverse, List.pairwise_map]
    refine List.pairwise_lt_range.imp ?_
    intro t1 t2 ht
    exact Or.inr ⟨rfl, by omega⟩
  · refine List.pairwise_lt_range.imp ?_
    intro i1 i2 hi p1 hp1 p2 hp2
    rw [List.mem_reverse, List.mem_map] at hp1 hp2
    rcases hp1 with ⟨t1, _, rfl⟩
    rcases hp2 with ⟨t2, _, rfl⟩
    exact Or.inl hi

lemma nodup_skewCellsList (lam mu : List ℕ) : (skewCellsList lam mu).Nodup :=
  (pairwise_revRowLt_skewCellsList lam mu).imp
    (fun {a b} hab h => by subst h; rcases hab with h1 | ⟨_, h2⟩ <;> omega)

lemma length_incrCnt (cnt : List ℕ) (v : ℕ) : (incrCnt cnt v).length = cnt.length := by
  induction cnt generalizing v with
  | nil => simp [incrCnt]
  | cons c cs ih =>
    cases v with
    | zero => simp [incrCnt]
    | succ v => simp [incrCnt, ih]

lemma getD_incrCnt (cnt : List ℕ) (v k : ℕ) (hv : v < cnt.length) :
    (incrCnt cnt v).getD k 0 = cnt.getD k 0 + if k = v then 1 else 0 := by
  induction cnt generalizing v k with
  | nil => simp at hv
  | cons c cs ih =>
    cases v with
    | zero =>
      cases k with
      | zero => simp [incrCnt]
      | succ k => simp [incrCnt]
    | succ v =>
      cases k with
      | zero => simp [incrCnt]
      | succ k =>
        simp only [incrCnt, List.getD_cons_succ, Nat.succ.injEq]
        exact ih v k (by simpa using hv)

lemma lookupGrid_eq_some_iff {g : List ((ℕ × ℕ) × ℕ)} (hg : (g.map Prod.fst).Nodup)
    (p : ℕ × ℕ) (v : ℕ) :
    lookupGrid g p = some v ↔ (p, v) ∈ g := by
  unfold lookupGrid
  induction g with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨q, w⟩
    simp only [List.map_cons, List.nodup_cons] at hg
    simp only [List.find?_cons]
    by_cases hqp : q = p
    · subst hqp
      simp only [beq_self_eq_true, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · intro h; cases h; exact Or.inl rfl
      · rintro (rfl | hm)
        · rfl
        · exact absurd (List.mem_map.mpr ⟨(_, v), hm, rfl⟩) hg.1
    · have hbeq : (q == p) = false := beq_false_of_ne hqp
      rw [hbeq]
      simp only [List.mem_cons, Prod.mk.injEq]
      rw [ih hg.2]
      constructor
      · exact Or.inr
      · rintro (⟨h1, _⟩ | hm)
        · exact absurd h1.symm hqp
        · exact hm

lemma lookupGrid_eq_none_iff (g : List ((ℕ × ℕ) × ℕ)) (p : ℕ × ℕ) :
    lookupGrid g p = none ↔ p ∉ g.map Prod.fst := by
  unfold lookupGrid
  rw [List.mem_map]
  induction g with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨q, w⟩
    simp only [List.find?_cons]
    by_cases hqp : q = p
    · subst hqp
      simp
    · have hbeq : (q == p) = false := beq_false_of_ne hqp
      rw [hbeq, ih]
      simp [hqp]

def PrefInv (lam mu : List ℕ) (rem : List (ℕ × ℕ)) (pref : List ((ℕ × ℕ) × ℕ))
    (cnt : List ℕ) : Prop :=
  pref.reverse.map Prod.fst ++ rem = skewCellsList lam mu ∧
  cnt.length = lam.length ∧
  (∀ k : ℕ, cnt.getD k 0 = (pref.filter fun x => x.2 == k).length) ∧
  (∀ i j v, ((i, j), v) ∈ pref → ∀ v', ((i, j + 1), v') ∈ pref → v ≤ v') ∧
  (∀ i j v, ((i + 1, j), v) ∈ pref → ∀ v', ((i, j), v') ∈ pref → v' < v) ∧
  (∀ k : ℕ, cnt.getD k 0 ≤ lam.getD k 0) ∧
  (∀ suff, suff <:+ pref → ∀ k : ℕ,
    (suff.filter fun x => x.2 == k + 1).length ≤ (suff.filter fun x => x.2 == k).length)

lemma prefInv_keys_nodup {lam mu : List ℕ} {rem : List (ℕ × ℕ)} {pref : List ((ℕ × ℕ) × ℕ)}
    {cnt : List ℕ} (h : PrefInv lam mu rem pref cnt) :
    (pref.map Prod.fst).Nodup := by
  have hnd := nodup_skewCellsList lam mu
  rw [← h.1, List.nodup_append] at hnd
  have hrev : (pref.reverse.map Prod.fst) = (pref.map Prod.fst).reverse := by simp [List.map_reverse]
  rw [hrev, List.nodup_reverse] at hnd
  exact hnd.1

lemma prefInv_mem_lt {lam mu : List ℕ} {c : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    {pref : List ((ℕ × ℕ) × ℕ)} {cnt : List ℕ}
    (h : PrefInv lam mu (c :: rest) pref cnt)
    {c' : ℕ × ℕ} (hc' : c' ∈ pref.map Prod.fst) : revRowLt c' c := by
  have hp := pairwise_revRowLt_skewCellsList lam mu
  rw [← h.1, List.pairwise_append] at hp
  have hrev : c' ∈ pref.reverse.map Prod.fst := by
    rw [List.map_reverse, List.mem_reverse]; exact hc'
  exact hp.2.2 c' hrev c List.mem_cons_self

lemma prefInv_keys_disjoint_rem {lam mu : List ℕ} {rem : List (ℕ × ℕ)}
    {pref : List ((ℕ × ℕ) × ℕ)} {cnt : List ℕ}
    (h : PrefInv lam mu rem pref cnt) :
    ∀ c ∈ rem, c ∉ pref.map Prod.fst := by
  have hnd := nodup_skewCellsList lam mu
  rw [← h.1, List.nodup_append] at hnd
  intro c hcrem hcpre
  have hrev : c ∈ pref.reverse.map Prod.fst := by
    rw [List.map_reverse, List.mem_reverse]; exact hcpre
  exact hnd.2.2 c hrev c hcrem rfl

lemma prefInv_precedes_in_pref {lam mu : List ℕ} {c : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    {pref : List ((ℕ × ℕ) × ℕ)} {cnt : List ℕ}
    (h : PrefInv lam mu (c :: rest) pref cnt)
    {c' : ℕ × ℕ} (hc' : c' ∈ skewCellsList lam mu) (hlt : revRowLt c' c) :
    c' ∈ pref.map Prod.fst := by
  have hc'mem : c' ∈ pref.reverse.map Prod.fst ++ (c :: rest) := h.1 ▸ hc'
  rw [List.mem_append] at hc'mem
  rcases hc'mem with h1 | h2
  · rw [List.map_reverse, List.mem_reverse] at h1; exact h1
  · exfalso
    have hp := pairwise_revRowLt_skewCellsList lam mu
    rw [← h.1] at hp
    have hp2 := (List.pairwise_append.mp hp).2.1
    rcases List.mem_cons.mp h2 with rfl | hrest
    · rcases hlt with h1 | ⟨_, h2⟩ <;> omega
    · have hclt : revRowLt c c' := (List.pairwise_cons.mp hp2).1 c' hrest
      rcases hlt with h1 | ⟨h1, h2⟩ <;> rcases hclt with h3 | ⟨h3, h4⟩ <;> omega

lemma prefInv_init (lam mu : List ℕ) :
    PrefInv lam mu (skewCellsList lam mu) [] (List.replicate lam.length 0) := by
  refine ⟨rfl, List.length_replicate, ?_, by simp, by simp, ?_, ?_⟩
  · intro k
    by_cases hk : k < lam.length <;> simp [hk]
  · intro k
    by_cases hk : k < lam.length <;> simp [hk]
  · intro suff hsuf k
    rw [List.suffix_nil.mp hsuf]
    simp

lemma prefInv_step {lam mu : List ℕ} {i j : ℕ} {rest : List (ℕ × ℕ)}
    {pref : List ((ℕ × ℕ) × ℕ)} {cnt : List ℕ} {v : ℕ}
    (h : PrefInv lam mu ((i, j) :: rest) pref cnt)
    (hhi : ∀ v', ((i, j + 1), v') ∈ pref → v ≤ v')
    (hlo : i = 0 ∨ ∀ v', ((i - 1, j), v') ∈ pref → v' < v)
    (hcnt : cnt.getD v 0 < lam.getD v 0)
    (hyam : v = 0 ∨ cnt.getD v 0 < cnt.getD (v - 1) 0) :
    PrefInv lam mu rest (((i, j), v) :: pref) (incrCnt cnt v) := by
  have hvlen : v < lam.length := by
    by_contra hnot
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hnot)] at hcnt
    omega
  have hvcnt : v < cnt.length := h.2.1.symm ▸ hvlen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [List.reverse_cons, List.map_append, List.append_assoc] using h.1
  · rw [length_incrCnt, h.2.1]
  · intro k
    by_cases hkv : k = v
    · subst hkv
      rw [getD_incrCnt cnt k k hvcnt, if_pos rfl, h.2.2.1 k,
        List.filter_cons_of_pos (by simp), List.length_cons]
    · rw [getD_incrCnt cnt v k hvcnt, if_neg hkv, Nat.add_zero, h.2.2.1 k,
        List.filter_cons_of_neg (by simp [Ne.symm hkv])]
  · intro i' j' v1 hm1 v2 hm2
    rcases List.mem_cons.mp hm1 with h1 | hm1'
    · simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨rfl, rfl⟩, rfl⟩
      rcases List.mem_cons.mp hm2 with h2 | hm2'
      · simp only [Prod.mk.injEq] at h2; omega
      · exact hhi v2 hm2'
    · rcases List.mem_cons.mp hm2 with h2 | hm2'
      · simp only [Prod.mk.injEq] at h2
        rcases h2 with ⟨⟨h2a, h2b⟩, rfl⟩
        have hlt := prefInv_mem_lt h (List.mem_map.mpr ⟨((i', j'), v1), hm1', rfl⟩)
        dsimp only at hlt
        rcases hlt with hlt1 | ⟨_, hlt2⟩ <;> omega
      · exact h.2.2.2.1 i' j' v1 hm1' v2 hm2'
  · intro i' j' v1 hm1 v2 hm2
    rcases List.mem_cons.mp hm1 with h1 | hm1'
    · simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨h1a, rfl⟩, rfl⟩
      rcases List.mem_cons.mp hm2 with h2 | hm2'
      · simp only [Prod.mk.injEq] at h2; omega
      · rcases hlo with hi0 | hlo'
        · omega
        · have heq : i' = i - 1 := by omega
          subst heq
          exact hlo' v2 hm2'
    · rcases List.mem_cons.mp hm2 with h2 | hm2'
      · simp only [Prod.mk.injEq] at h2
        rcases h2 with ⟨⟨rfl, rfl⟩, rfl⟩
        have hlt := prefInv_mem_lt h (List.mem_map.mpr ⟨((i' + 1, j'), v1), hm1', rfl⟩)
        dsimp only at hlt
        rcases hlt with hlt1 | ⟨_, hlt2⟩ <;> omega
      · exact h.2.2.2.2.1 i' j' v1 hm1' v2 hm2'
  · intro k
    rw [getD_incrCnt cnt v k hvcnt]
    split_ifs with hkv
    · subst hkv; omega
    · exact Nat.le_of_lt_succ (Nat.lt_succ_of_le (h.2.2.2.2.2.1 k))
  · intro suff hsuf k
    rw [List.suffix_cons_iff] at hsuf
    rcases hsuf with rfl | hsuf
    · have hsuff0 := h.2.2.2.2.2.2 pref (List.suffix_refl _) k
      simp only [List.filter_cons]
      split_ifs with h1 h2
      · simp only [beq_iff_eq] at h1 h2
        omega
      · simp only [beq_iff_eq] at h1
        subst h1
        rcases hyam with h0 | hlt
        · omega
        · rw [List.length_cons, ← h.2.2.1 k, ← h.2.2.1 (k + 1)]
          exact hlt
      · simp only [List.length_cons]
        omega
      · exact hsuff0
    · exact h.2.2.2.2.2.2 suff hsuf k

lemma dropWhile_not_eq_filter {α : Type*} (L : List α) (q : α → Bool)
    (hmono : L.Pairwise fun a b => q a = true → q b = true) :
    L.dropWhile (fun x => !q x) = L.filter q := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rcases List.pairwise_cons.mp hmono with ⟨ha, ht⟩
    by_cases hqa : q a = true
    · have hnot : (!q a) = false := by simp [hqa]
      rw [List.dropWhile_cons_of_neg (by simp [hnot]), List.filter_cons_of_pos hqa]
      congr 1
      exact (List.filter_eq_self.mpr fun x hx => by simpa using ha x hx hqa).symm
    · have hqaF : q a = false := Bool.eq_false_iff.mpr hqa
      rw [List.dropWhile_cons_of_pos (by simp [hqaF]), List.filter_cons_of_neg hqa, ih ht]

lemma btLR_base_of_rem_nil {lam mu : List ℕ}
    (hlam : lam.SortedGE) (hmu : mu.SortedGE) (hle : listLe lam mu = true)
    (pref : List ((ℕ × ℕ) × ℕ)) (cnt : List ℕ) (hinv : PrefInv lam mu [] pref cnt) :
    {T : ℕ × ℕ → ℕ | IsLRTableau (YoungDiagram.ofRowLens lam hlam) (YoungDiagram.ofRowLens mu hmu) T ∧
      ∀ x ∈ pref, T x.1 = x.2}.ncard =
    if cnt == lam then 1 else 0 := by
  let ydLam := YoungDiagram.ofRowLens lam hlam
  let ydMu := YoungDiagram.ofRowLens mu hmu
  let S := ydMu.cells \ ydLam.cells
  have hS_pref : ∀ c : ℕ × ℕ, c ∈ S ↔ c ∈ pref.map Prod.fst := by
    intro c
    rw [← mem_skewCellsList_iff hlam hmu c, ← hinv.1, List.append_nil, List.map_reverse,
      List.mem_reverse]
  have hndKeys := prefInv_keys_nodup hinv
  let T0 : ℕ × ℕ → ℕ := fun c => (lookupGrid pref c).getD 0
  have hT0_agree : ∀ x ∈ pref, T0 x.1 = x.2 := by
    intro ⟨c, v⟩ hx
    have hl := (lookupGrid_eq_some_iff hndKeys c v).mpr hx
    simp [T0, hl]
  have hT0_zero : ∀ c, c ∉ S → T0 c = 0 := by
    intro c hc
    have hc' : c ∉ pref.map Prod.fst := (hS_pref c).not.mp hc
    rw [show T0 c = (lookupGrid pref c).getD 0 from rfl,
      (lookupGrid_eq_none_iff pref c).mpr hc']
    rfl
  have hcount_T : ∀ (T : ℕ × ℕ → ℕ), (∀ c, c ∉ S → T c = 0) → (∀ x ∈ pref, T x.1 = x.2) →
      ∀ k : ℕ, (S.filter fun c => T c = k).card = cnt.getD k 0 := by
    intro T _ hTag k
    rw [hinv.2.2.1 k]
    let L := (pref.filter fun x => x.2 == k).map Prod.fst
    have hLnd : L.Nodup := hndKeys.sublist (List.filter_sublist.map Prod.fst)
    have hLlen : L.length = (pref.filter fun x => x.2 == k).length := List.length_map _
    rw [← hLlen, ← List.toFinset_card_of_nodup hLnd]
    congr 1
    ext c
    simp only [L, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq, Finset.mem_filter]
    constructor
    · rintro ⟨hcS, hTc⟩
      obtain ⟨x, hxmem, rfl⟩ := List.mem_map.mp ((hS_pref c).mp hcS)
      exact ⟨x, ⟨hxmem, (hTag x hxmem).symm.trans hTc⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hS_pref _).mpr (List.mem_map.mpr ⟨x, hx.1, rfl⟩), (hTag x hx.1).trans hx.2⟩
  have hUnique : ∀ T : ℕ × ℕ → ℕ,
      (IsLRTableau ydLam ydMu T ∧ ∀ x ∈ pref, T x.1 = x.2) → T = T0 := by
    intro T ⟨hLR, hTag⟩
    funext c
    by_cases hcS : c ∈ S
    · obtain ⟨⟨c', v⟩, hmem, rfl⟩ := List.mem_map.mp ((hS_pref c).mp hcS)
      rw [hTag _ hmem, hT0_agree _ hmem]
    · rw [hLR.2.1 c hcS, hT0_zero c hcS]
  by_cases hceq : cnt == lam
  · rw [if_pos hceq]
    have hcl : cnt = lam := beq_iff_eq.mp hceq
    have hT0_LR : IsLRTableau ydLam ydMu T0 := by
      refine ⟨(listLe_iff hlam hmu).mp hle, hT0_zero, ?_, ?_, ?_, ?_⟩
      · intro i j1 j2 hj1 hj2 hlt
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
        subst hd
        have hstep : ∀ t : ℕ, (i, j1 + t) ∈ S → T0 (i, j1) ≤ T0 (i, j1 + t) := by
          intro t ht
          induction t with
          | zero => simp
          | succ t ih =>
            have hmid : (i, j1 + t) ∈ S := by
              rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hj1 ht ⊢
              exact ⟨ydMu.up_left_mem le_rfl (by omega) ht.1,
                fun hm => hj1.2 (ydLam.up_left_mem le_rfl (by omega) hm)⟩
            have hih := ih hmid
            obtain ⟨⟨c1, v1⟩, hm1, he1⟩ := List.mem_map.mp ((hS_pref (i, j1 + t)).mp hmid)
            obtain ⟨⟨c2, v2⟩, hm2, he2⟩ := List.mem_map.mp ((hS_pref (i, j1 + t + 1)).mp ht)
            dsimp at he1 he2; subst he1 he2
            have hle12 := hinv.2.2.2.1 i (j1 + t) v1 hm1 v2 hm2
            have hT1 := hT0_agree _ hm1
            have hT2 := hT0_agree _ hm2
            dsimp at hT1 hT2
            rw [Nat.add_assoc] at hT2
            omega
        exact hstep (d + 1) (by rw [← Nat.add_assoc]; exact hj2)
      · intro i1 i2 j hi1 hi2 hlt
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
        subst hd
        have hstep : ∀ t : ℕ, (i1 + t + 1, j) ∈ S → T0 (i1, j) < T0 (i1 + t + 1, j) := by
          intro t ht
          induction t with
          | zero =>
            obtain ⟨⟨c1, v1⟩, hm1, he1⟩ := List.mem_map.mp ((hS_pref (i1, j)).mp hi1)
            obtain ⟨⟨c2, v2⟩, hm2, he2⟩ := List.mem_map.mp ((hS_pref (i1 + 1, j)).mp (by simpa using ht))
            dsimp at he1 he2; subst he1 he2
            have hlt12 := hinv.2.2.2.2.1 i1 j v2 hm2 v1 hm1
            have hT1 := hT0_agree _ hm1
            have hT2 := hT0_agree _ hm2
            dsimp at hT1 hT2
            rw [Nat.add_zero]
            omega
          | succ t ih =>
            have hmid : (i1 + t + 1, j) ∈ S := by
              rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hi1 ht ⊢
              exact ⟨ydMu.up_left_mem (by omega) le_rfl ht.1,
                fun hm => hi1.2 (ydLam.up_left_mem (by omega) le_rfl hm)⟩
            have hih := ih hmid
            obtain ⟨⟨c1, v1⟩, hm1, he1⟩ := List.mem_map.mp ((hS_pref (i1 + t + 1, j)).mp hmid)
            obtain ⟨⟨c2, v2⟩, hm2, he2⟩ := List.mem_map.mp ((hS_pref (i1 + t + 1 + 1, j)).mp (by
              have heq0 : i1 + t + 1 + 1 = i1 + (t + 1) + 1 := by omega
              rwa [heq0]))
            dsimp at he1 he2; subst he1 he2
            have hlt12 := hinv.2.2.2.2.1 (i1 + t + 1) j v2 hm2 v1 hm1
            have hT1 := hT0_agree _ hm1
            have hT2 := hT0_agree _ hm2
            dsimp at hT1 hT2
            have heqIdx : i1 + (t + 1) + 1 = i1 + t + 1 + 1 := by omega
            rw [← heqIdx] at hT2
            omega
        exact hstep d hi2
      · intro k
        rw [hcount_T T0 hT0_zero hT0_agree k, hcl, rowLen_ofRowLens_getD]
      · intro i0 j0 k
        let P : ℕ × ℕ → Bool := fun c => decide (c.1 < i0 ∨ (c.1 = i0 ∧ j0 ≤ c.2))
        have hP_mono : ∀ x y : ℕ × ℕ, revRowLt x y → P y = true → P x = true := by
          intro x y hxy hy
          simp only [P, decide_eq_true_eq] at hy ⊢
          rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hy with h3 | ⟨h3, h4⟩
          · left; omega
          · left; omega
          · left; omega
          · right; omega
        have hp_skew := pairwise_revRowLt_skewCellsList lam mu
        rw [← hinv.1, List.append_nil, List.map_reverse, List.pairwise_reverse] at hp_skew
        have hmonoPref : pref.Pairwise (fun a b => P a.1 = true → P b.1 = true) :=
          (List.pairwise_map.mp hp_skew).imp (fun {a b} hab ha => hP_mono b.1 a.1 hab ha)
        have hdrop := dropWhile_not_eq_filter pref (fun x => P x.1) hmonoPref
        let suff := pref.dropWhile (fun x => !P x.1)
        have hsuff_cnt : ∀ m : ℕ,
            ((S.filter fun c => c.1 < i0 ∨ (c.1 = i0 ∧ j0 ≤ c.2)).filter fun c => T0 c = m).card =
            (suff.filter fun x => x.2 == m).length := by
          intro m
          have hLnd : ((suff.filter fun x => x.2 == m).map Prod.fst).Nodup :=
            hndKeys.sublist ((List.filter_sublist.trans (List.dropWhile_suffix _).sublist).map Prod.fst)
          rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hLnd]
          congr 1
          ext c
          simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq,
            Finset.mem_filter, suff, hdrop]
          constructor
          · rintro ⟨⟨hcS, hPc⟩, hTc⟩
            obtain ⟨x, hxmem, rfl⟩ := List.mem_map.mp ((hS_pref c).mp hcS)
            exact ⟨x, ⟨⟨hxmem, by simpa [P] using hPc⟩, (hT0_agree x hxmem).symm.trans hTc⟩, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            refine ⟨⟨(hS_pref _).mpr (List.mem_map.mpr ⟨x, hx.1.1, rfl⟩), ?_⟩,
              (hT0_agree x hx.1.1).trans hx.2⟩
            simpa [P] using hx.1.2
        dsimp only
        rw [hsuff_cnt (k + 1), hsuff_cnt k]
        exact hinv.2.2.2.2.2.2 suff (List.dropWhile_suffix _) k
    have hSing : {T : ℕ × ℕ → ℕ | IsLRTableau ydLam ydMu T ∧ ∀ x ∈ pref, T x.1 = x.2} = {T0} := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hT => hUnique T hT, fun hT => hT ▸ ⟨hT0_LR, hT0_agree⟩⟩
    rw [hSing, Set.ncard_singleton]
  · rw [if_neg hceq]
    have hEmpty : {T : ℕ × ℕ → ℕ | IsLRTableau ydLam ydMu T ∧ ∀ x ∈ pref, T x.1 = x.2} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro T ⟨hLR, hTag⟩
      apply hceq
      rw [beq_iff_eq]
      apply List.ext_getElem hinv.2.1
      intro k hk1 hk2
      rw [← List.getD_eq_getElem _ 0 hk1, ← List.getD_eq_getElem _ 0 hk2]
      rw [← hcount_T T hLR.2.1 hTag k, hLR.2.2.2.2.1 k, rowLen_ofRowLens_getD]
    rw [hEmpty, Set.ncard_empty]

lemma finite_lrTableau (lam mu : List ℕ) (hlam : lam.SortedGE) (hmu : mu.SortedGE) :
    {T : ℕ × ℕ → ℕ |
      IsLRTableau (YoungDiagram.ofRowLens lam hlam) (YoungDiagram.ofRowLens mu hmu) T}.Finite := by
  let S := (YoungDiagram.ofRowLens mu hmu).cells \ (YoungDiagram.ofRowLens lam hlam).cells
  let embed : {T : ℕ × ℕ → ℕ //
        IsLRTableau (YoungDiagram.ofRowLens lam hlam) (YoungDiagram.ofRowLens mu hmu) T} →
      (S → Fin (lam.length + 1)) := fun T c =>
    if hc : T.1 c.1 < lam.length + 1 then ⟨T.1 c.1, hc⟩ else 0
  have hemb : Function.Injective embed := by
    intro T1 T2 heq
    apply Subtype.ext
    funext c
    by_cases hc : c ∈ S
    · have hc1 : T1.1 c < lam.length + 1 := by
        have hcnt := T1.2.2.2.2.2.1 (T1.1 c)
        have hpos : 0 < (S.filter fun x => T1.1 x = T1.1 c).card :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
        rw [hcnt, rowLen_ofRowLens_getD] at hpos
        by_contra hnot
        rw [List.getD_eq_default _ _ (by omega)] at hpos
        omega
      have hc2 : T2.1 c < lam.length + 1 := by
        have hcnt := T2.2.2.2.2.2.1 (T2.1 c)
        have hpos : 0 < (S.filter fun x => T2.1 x = T2.1 c).card :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
        rw [hcnt, rowLen_ofRowLens_getD] at hpos
        by_contra hnot
        rw [List.getD_eq_default _ _ (by omega)] at hpos
        omega
      have hfn := congrFun heq ⟨c, hc⟩
      simp only [embed, dif_pos hc1, dif_pos hc2, Fin.mk.injEq] at hfn
      exact hfn
    · rw [T1.2.2.1 c hc, T2.2.2.1 c hc]
  exact Set.finite_coe_iff.mp (Finite.of_injective embed hemb)

lemma ncard_lr_eq {lam mu : List ℕ}
    (hlam : lam.SortedGE) (hmu : mu.SortedGE) (hle : listLe lam mu = true)
    (fuel : ℕ) (rem : List (ℕ × ℕ)) (pref : List ((ℕ × ℕ) × ℕ)) (cnt : List ℕ)
    (hlen : rem.length ≤ fuel) (hinv : PrefInv lam mu rem pref cnt) :
    {T : ℕ × ℕ → ℕ |
      IsLRTableau (YoungDiagram.ofRowLens lam hlam) (YoungDiagram.ofRowLens mu hmu) T ∧
        ∀ x ∈ pref, T x.1 = x.2}.ncard =
      btLR lam fuel rem cnt pref := by
  let ydLam := YoungDiagram.ofRowLens lam hlam
  let ydMu := YoungDiagram.ofRowLens mu hmu
  let S := ydMu.cells \ ydLam.cells
  induction fuel generalizing rem pref cnt with
  | zero =>
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hrem
    simpa [btLR] using btLR_base_of_rem_nil hlam hmu hle pref cnt hinv
  | succ f ih =>
    cases rem with
    | nil =>
      simpa [btLR] using btLR_base_of_rem_nil hlam hmu hle pref cnt hinv
    | cons p rest =>
      rcases p with ⟨i, j⟩
      let hi := match lookupGrid pref (i, j + 1) with | some v => v | none => lam.length - 1
      let lo := if i = 0 then 0 else
        match lookupGrid pref (i - 1, j) with | some v => v + 1 | none => 0
      have hndKeys := prefInv_keys_nodup hinv
      have hij_mem : (i, j) ∈ S := by
        rw [← mem_skewCellsList_iff hlam hmu, ← hinv.1]
        exact List.mem_append_right _ List.mem_cons_self
      have hij_not_pref : (i, j) ∉ pref.map Prod.fst :=
        prefInv_keys_disjoint_rem hinv (i, j) List.mem_cons_self
      have hvalid_props : ∀ T : ℕ × ℕ → ℕ,
          IsLRTableau ydLam ydMu T → (∀ x ∈ pref, T x.1 = x.2) →
          cnt.getD (T (i, j)) 0 < lam.getD (T (i, j)) 0 ∧
          lo ≤ T (i, j) ∧ T (i, j) ≤ hi ∧
          (T (i, j) = 0 ∨ cnt.getD (T (i, j)) 0 < cnt.getD (T (i, j) - 1) 0) := by
        intro T hLR hTag
        let v := T (i, j)
        have hcnt_lt : cnt.getD v 0 < lam.getD v 0 := by
          rw [hinv.2.2.1 v]
          let L := (pref.filter fun x => x.2 == v).map Prod.fst
          have hLnd : L.Nodup := hndKeys.sublist (List.filter_sublist.map Prod.fst)
          have hsub : L.toFinset ⊂ S.filter fun c => T c = v := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨(i, j), Finset.mem_filter.mpr ⟨hij_mem, rfl⟩, ?_⟩
              intro hm
              rw [List.mem_toFinset, List.mem_map] at hm
              rcases hm with ⟨x, hmw, hx⟩
              exact hij_not_pref (hx ▸ List.mem_map.mpr ⟨x, (List.mem_filter.mp hmw).1, rfl⟩)
            · intro c hc
              rw [List.mem_toFinset, List.mem_map] at hc
              rcases hc with ⟨x, hmw, rfl⟩
              have hmw' := List.mem_filter.mp hmw
              have hcS : x.1 ∈ S := by
                rw [← mem_skewCellsList_iff hlam hmu, ← hinv.1]
                refine List.mem_append_left _ ?_
                rw [List.map_reverse, List.mem_reverse]
                exact List.mem_map.mpr ⟨x, hmw'.1, rfl⟩
              refine Finset.mem_filter.mpr ⟨hcS, ?_⟩
              rw [hTag x hmw'.1]
              exact beq_iff_eq.mp hmw'.2
          have hcard := Finset.card_lt_card hsub
          rw [List.toFinset_card_of_nodup hLnd, List.length_map] at hcard
          rw [hLR.2.2.2.2.1 v, rowLen_ofRowLens_getD] at hcard
          exact hcard
        have hv_lt : v < lam.length := by
          by_contra hnot
          rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hnot)] at hcnt_lt
          omega
        have hle_hi : v ≤ hi := by
          dsimp [hi]
          cases hlg : lookupGrid pref (i, j + 1) with
          | none => dsimp only; exact Nat.le_sub_one_of_lt hv_lt
          | some vR =>
            have hmR : ((i, j + 1), vR) ∈ pref := (lookupGrid_eq_some_iff hndKeys _ _).mp hlg
            have hRS : (i, j + 1) ∈ S := by
              rw [← mem_skewCellsList_iff hlam hmu, ← hinv.1]
              refine List.mem_append_left _ ?_
              rw [List.map_reverse, List.mem_reverse]
              exact List.mem_map.mpr ⟨_, hmR, rfl⟩
            have hle' := hLR.2.2.1 i j (j + 1) hij_mem hRS (Nat.lt_succ_self j)
            rw [hTag _ hmR] at hle'
            exact hle'
        have hge_lo : lo ≤ v := by
          dsimp [lo]
          split_ifs with hi0
          · exact Nat.zero_le _
          · cases hlg : lookupGrid pref (i - 1, j) with
            | none => exact Nat.zero_le _
            | some vU =>
              have hmU : ((i - 1, j), vU) ∈ pref := (lookupGrid_eq_some_iff hndKeys _ _).mp hlg
              have hUS : (i - 1, j) ∈ S := by
                rw [← mem_skewCellsList_iff hlam hmu, ← hinv.1]
                refine List.mem_append_left _ ?_
                rw [List.map_reverse, List.mem_reverse]
                exact List.mem_map.mpr ⟨_, hmU, rfl⟩
              have hlt := hLR.2.2.2.1 (i - 1) i j hUS hij_mem (by omega)
              rw [hTag _ hmU] at hlt
              exact hlt
        have hyam : v = 0 ∨ cnt.getD v 0 < cnt.getD (v - 1) 0 := by
          cases hv0 : v with
          | zero => exact Or.inl rfl
          | succ u =>
            right
            have hy := hLR.2.2.2.2.2 i j u
            let pfx := S.filter fun c => c.1 < i ∨ (c.1 = i ∧ j ≤ c.2)
            have hpfx_eq : pfx = insert (i, j) (pref.map Prod.fst).toFinset := by
              ext c
              simp only [pfx, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
              constructor
              · rintro ⟨hcS, hcP⟩
                by_cases hceq : c = (i, j)
                · exact Or.inl hceq
                · right
                  apply prefInv_precedes_in_pref hinv ((mem_skewCellsList_iff hlam hmu c).mpr hcS)
                  rcases hcP with h1 | ⟨h1, h2⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨h1, lt_of_le_of_ne h2 (fun h => hceq (Prod.ext h1 h.symm))⟩
              · rintro (rfl | hcpre)
                · exact ⟨hij_mem, Or.inr ⟨rfl, le_rfl⟩⟩
                · refine ⟨?_, ?_⟩
                  · rw [← mem_skewCellsList_iff hlam hmu, ← hinv.1]
                    refine List.mem_append_left _ ?_
                    rw [List.map_reverse, List.mem_reverse]
                    exact hcpre
                  · rcases prefInv_mem_lt hinv hcpre with h1 | ⟨h1, h2⟩
                    · exact Or.inl h1
                    · exact Or.inr ⟨h1, h2.le⟩
            have hnotIn : (i, j) ∉ (pref.map Prod.fst).toFinset := by
              simpa using hij_not_pref
            have hcnt_sub : ∀ m : ℕ, (pfx.filter fun c => T c = m).card =
                cnt.getD m 0 + if T (i, j) = m then 1 else 0 := by
              intro m
              rw [hpfx_eq, Finset.filter_insert]
              have hpref_card : ((pref.map Prod.fst).toFinset.filter fun c => T c = m).card =
                  cnt.getD m 0 := by
                rw [hinv.2.2.1 m]
                let L := (pref.filter fun x => x.2 == m).map Prod.fst
                have hLnd : L.Nodup := hndKeys.sublist (List.filter_sublist.map Prod.fst)
                rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hLnd]
                congr 1
                ext c
                simp only [L, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq,
                  Finset.mem_filter]
                constructor
                · rintro ⟨hcpre, hTc⟩
                  obtain ⟨x, hm, rfl⟩ := hcpre
                  exact ⟨x, ⟨hm, (hTag x hm).symm.trans hTc⟩, rfl⟩
                · rintro ⟨x, hx, rfl⟩
                  exact ⟨⟨x, hx.1, rfl⟩, (hTag x hx.1).trans hx.2⟩
              split_ifs with hm
              · rw [Finset.card_insert_of_notMem, hpref_card]
                intro hbad; exact hnotIn (Finset.mem_filter.mp hbad).1
              · rw [hpref_card, Nat.add_zero]
            have h1 := hcnt_sub (u + 1)
            have h2 := hcnt_sub u
            have hTv : T (i, j) = u + 1 := hv0
            dsimp only [pfx, S] at h1 h2
            dsimp only at hy
            rw [hTv, if_pos rfl] at h1
            rw [hTv, if_neg (by omega)] at h2
            simp only [Nat.add_sub_cancel]
            omega
        exact ⟨hcnt_lt, hge_lo, hle_hi, hyam⟩
      let Ext := {T : ℕ × ℕ → ℕ | IsLRTableau ydLam ydMu T ∧ ∀ x ∈ pref, T x.1 = x.2}
      have hFinExt : Ext.Finite := (finite_lrTableau lam mu hlam hmu).subset (fun _ h => h.1)
      simp only [btLR]
      change Ext.ncard = if hi < lo then 0 else
        ((List.range (hi - lo + 1)).map fun d =>
          let v := lo + d
          if cnt.getD v 0 < lam.getD v 0 ∧ (v = 0 ∨ cnt.getD v 0 < cnt.getD (v - 1) 0) then
            btLR lam f rest (incrCnt cnt v) (((i, j), v) :: pref)
          else 0).sum
      by_cases hbad : hi < lo
      · rw [if_pos hbad]
        have hEmpty : Ext = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro T hT
          have hp := hvalid_props T hT.1 hT.2
          omega
        rw [hEmpty, Set.ncard_empty]
      · rw [if_neg hbad]
        have hlo_le : lo ≤ hi := Nat.le_of_not_lt hbad
        rw [ncard_eq_sum_fibers Ext hFinExt (fun T => T (i, j)) (Finset.Ico lo (hi + 1))
          (fun T hT => by
            have hp := hvalid_props T hT.1 hT.2
            exact Finset.mem_Ico.mpr ⟨hp.2.1, Nat.lt_succ_of_le hp.2.2.1⟩)]
        have hadd : hi + 1 = lo + (hi - lo + 1) := by omega
        rw [hadd, sum_ico_eq_range_map lo (hi - lo + 1)]
        congr 1
        apply List.map_congr_left
        intro d hdRange
        let v := lo + d
        by_cases hcond : cnt.getD v 0 < lam.getD v 0 ∧ (v = 0 ∨ cnt.getD v 0 < cnt.getD (v - 1) 0)
        · rw [if_pos hcond]
          have hFibEq : {T ∈ Ext | T (i, j) = v} =
              {T : ℕ × ℕ → ℕ | IsLRTableau ydLam ydMu T ∧ ∀ x ∈ ((i, j), v) :: pref, T x.1 = x.2} := by
            ext T
            simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, Ext]
            tauto
          rw [hFibEq]
          have hhi_v : ∀ v', ((i, j + 1), v') ∈ pref → v ≤ v' := by
            intro v' hm
            have hlg := (lookupGrid_eq_some_iff hndKeys (i, j + 1) v').mpr hm
            have hle_d : v ≤ hi := by
              have hlt := List.mem_range.mp hdRange
              omega
            dsimp [hi] at hle_d
            rw [hlg] at hle_d
            exact hle_d
          have hlo_v : i = 0 ∨ ∀ v', ((i - 1, j), v') ∈ pref → v' < v := by
            by_cases hi0 : i = 0
            · exact Or.inl hi0
            · right
              intro v' hm
              have hlg := (lookupGrid_eq_some_iff hndKeys (i - 1, j) v').mpr hm
              have hge_d : lo ≤ v := Nat.le_add_right lo d
              dsimp [lo] at hge_d
              rw [if_neg hi0, hlg] at hge_d
              exact hge_d
          exact ih rest (((i, j), v) :: pref) (incrCnt cnt v) (Nat.le_of_lt_succ hlen)
            (prefInv_step hinv hhi_v hlo_v hcond.1 hcond.2)
        · rw [if_neg hcond]
          have hFibEmpty : {T ∈ Ext | T (i, j) = v} = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro T ⟨hT, hTv⟩
            have hp := hvalid_props T hT.1 hT.2
            rw [hTv] at hp
            exact hcond ⟨hp.1, hp.2.2.2⟩
          rw [hFibEmpty, Set.ncard_empty]

theorem totalLRMultiplicity_eq (n : ℕ) : totalLRMultiplicity n = totalLRFast n := by
  unfold totalLRMultiplicity totalLRFast
  have hFinAll : {p : YoungDiagram × YoungDiagram × (ℕ × ℕ → ℕ) |
      p.1.card = n ∧ p.2.1.card = 2 * n ∧ IsLRTableau p.1 p.2.1 p.2.2}.Finite := by
    let g : {p : YoungDiagram × YoungDiagram × (ℕ × ℕ → ℕ) //
        p.1.card = n ∧ p.2.1.card = 2 * n ∧ IsLRTableau p.1 p.2.1 p.2.2} →
        Σ p1 : {ν : YoungDiagram // ν.card = n},
        Σ p2 : {ν : YoungDiagram // ν.card = 2 * n},
          {T : ℕ × ℕ → ℕ // IsLRTableau p1.1 p2.1 T} :=
      fun p => ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2.1, p.2.2.1⟩, ⟨p.1.2.2, p.2.2.2⟩⟩
    have hg : Function.Injective g := by
      intro a b h
      apply Subtype.ext
      ext1
      · exact congrArg (fun x => x.1.1) h
      · ext1
        · exact congrArg (fun x => x.2.1.1) h
        · simpa using congrArg (fun x => x.2.2.1) h
    have : Finite {ν : YoungDiagram // ν.card = n} :=
      Set.finite_coe_iff.mp (youngDiagram_finite_card n)
    have : Finite {ν : YoungDiagram // ν.card = 2 * n} :=
      Set.finite_coe_iff.mp (youngDiagram_finite_card (2 * n))
    have : ∀ (p1 : {ν : YoungDiagram // ν.card = n})
        (p2 : {ν : YoungDiagram // ν.card = 2 * n}),
        Finite {T : ℕ × ℕ → ℕ // IsLRTableau p1.1 p2.1 T} := by
      intro p1 p2
      have hFin := finite_lrTableau p1.1.rowLens p2.1.rowLens p1.1.rowLens_sorted p2.1.rowLens_sorted
      rw [YoungDiagram.ofRowLens_to_rowLens_eq_self, YoungDiagram.ofRowLens_to_rowLens_eq_self] at hFin
      exact Set.finite_coe_iff.mp hFin
    exact Set.finite_coe_iff.mp (Finite.of_injective g hg)
  rw [ncard_eq_sum_fibers _ hFinAll (fun p => p.1.rowLens) (partsList n).toFinset
    (fun p hp => List.mem_toFinset.mpr (rowLens_mem_partsList hp.1))]
  rw [sum_finset_of_nodup (partsList n) (nodup_partsList n)]
  congr 1
  apply List.map_congr_left
  intro lam hlamMem
  have hvpLam := (mem_partsList_iff n lam).mp hlamMem
  let FLam := {x ∈ {p : YoungDiagram × YoungDiagram × (ℕ × ℕ → ℕ) |
    p.1.card = n ∧ p.2.1.card = 2 * n ∧ IsLRTableau p.1 p.2.1 p.2.2} | x.1.rowLens = lam}
  have hFinFLam : FLam.Finite := hFinAll.subset (fun _ h => h.1)
  rw [ncard_eq_sum_fibers FLam hFinFLam (fun p => p.2.1.rowLens) (partsList (2 * n)).toFinset
    (fun p hp => List.mem_toFinset.mpr (rowLens_mem_partsList hp.1.2.1))]
  rw [sum_finset_of_nodup (partsList (2 * n)) (nodup_partsList (2 * n))]
  congr 1
  apply List.map_congr_left
  intro mu hmuMem
  have hvpMu := (mem_partsList_iff (2 * n) mu).mp hmuMem
  let ydLam := YoungDiagram.ofRowLens lam hvpLam.1
  let ydMu := YoungDiagram.ofRowLens mu hvpMu.1
  have hFib : {p ∈ FLam | p.2.1.rowLens = mu}.ncard =
      {T : ℕ × ℕ → ℕ | IsLRTableau ydLam ydMu T}.ncard := by
    refine Set.ncard_congr (fun p _ => p.2.2) ?_ ?_ ?_
    · rintro ⟨ν1, ν2, T⟩ ⟨⟨⟨_, _, hLR⟩, rfl⟩, rfl⟩
      simpa [ydLam, ydMu, YoungDiagram.ofRowLens_to_rowLens_eq_self] using hLR
    · rintro ⟨ν1, ν2, T1⟩ ⟨ν3, ν4, T2⟩ ⟨⟨_, rfl⟩, rfl⟩ ⟨⟨_, h3⟩, h4⟩ heq
      have h13 : ν1 = ν3 := by
        rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ν1),
          ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ν3)]
        congr 1; exact h3.symm
      have h24 : ν2 = ν4 := by
        rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ν2),
          ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := ν4)]
        congr 1; exact h4.symm
      exact Prod.ext h13 (Prod.ext h24 heq)
    · intro T hT
      have hrl1 : ydLam.rowLens = lam := YoungDiagram.rowLens_ofRowLens_eq_self hvpLam.2.1
      have hrl2 : ydMu.rowLens = mu := YoungDiagram.rowLens_ofRowLens_eq_self hvpMu.2.1
      have hc1 : ydLam.card = n := by rw [card_ofRowLens lam hvpLam.1, hvpLam.2.2]
      have hc2 : ydMu.card = 2 * n := by rw [card_ofRowLens mu hvpMu.1, hvpMu.2.2]
      exact ⟨(ydLam, ydMu, T), ⟨⟨⟨hc1, hc2, hT⟩, hrl1⟩, hrl2⟩, rfl⟩
  rw [hFib]
  unfold countLRFast
  by_cases hle : listLe lam mu = true
  · rw [if_pos hle]
    have hEqPref : {T : ℕ × ℕ → ℕ | IsLRTableau ydLam ydMu T} =
        {T : ℕ × ℕ → ℕ | IsLRTableau ydLam ydMu T ∧ ∀ x ∈ ([] : List ((ℕ × ℕ) × ℕ)), T x.1 = x.2} := by
      simp
    rw [hEqPref]
    exact ncard_lr_eq hvpLam.1 hvpMu.1 hle (skewCellsList lam mu).length
      (skewCellsList lam mu) [] (List.replicate lam.length 0) le_rfl (prefInv_init lam mu)
  · have hleF : listLe lam mu = false := Bool.eq_false_iff.mpr hle
    rw [if_neg hle]
    have hEmpty : {T : ℕ × ℕ → ℕ | IsLRTableau ydLam ydMu T} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro T hT
      have hle' := (listLe_iff hvpLam.1 hvpMu.1).mpr hT.1
      rw [hleF] at hle'
      simp at hle'
    rw [hEmpty, Set.ncard_empty]

end LRTableaux

theorem dom_14 : totalDomFast 14 = 650 := by decide +kernel

theorem lr_7 : totalLRFast 7 = 660 := by decide +kernel

end OEISA296625

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a296625.main) := by
  intro hm
  have h := hm 7
  rw [OEISA296625.totalLRMultiplicity_eq 7, OEISA296625.totalDominoTilings_eq 14,
    OEISA296625.lr_7, OEISA296625.dom_14] at h
  omega
