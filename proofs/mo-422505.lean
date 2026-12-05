import OMAStatements.S_mo_422505

namespace Proof_S_mo_422505

open OMA.S_mo_422505

/- The path construction of Hollom and Randall Shaw (arXiv:2511.13709, §§2, 3.2–3.3)
is used with one block for each initial segment of the natural numbers. -/
private inductive Vertex
  | base (k : ℕ)
  | left (n : ℕ) (i : Fin n)
  | right (n : ℕ) (i : Fin n)

private inductive Tile
  | inner (n : ℕ) (i : Fin n)
  | outer (n : ℕ) (j : Fin (n + 1))

private def tile : Tile → Set Vertex
  | .inner n i => fun
    | .base _ => False
    | .left m j | .right m j => m = n ∧ j.val = i.val
  | .outer n j => fun
    | .base k => k = j.val
    | .left m i => m = n ∧ i.val = j.val
    | .right m i => m = n ∧ i.val + 1 = j.val

private def graph : SimpleGraph Vertex where
  Adj x y := x ≠ y ∧ ∃ t : Tile, x ∈ tile t ∧ y ∈ tile t
  symm := ⟨by
    rintro x y ⟨hne, t, hx, hy⟩
    exact ⟨hne.symm, t, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem tile_clique (t : Tile) : graph.IsClique (tile t) :=
  fun _ hx _ hy hne => ⟨hne, t, hx, hy⟩

private def kind : Vertex → ℕ
  | .base _ => 0
  | .left _ _ => 1
  | .right _ _ => 2

private theorem tile_eq_of_kind {t : Tile} {x y : Vertex}
    (hx : x ∈ tile t) (hy : y ∈ tile t) (h : kind x = kind y) : x = y := by
  change tile t x at hx
  change tile t y at hy
  cases t <;> cases x <;> cases y <;> simp [tile, kind] at hx hy h
  all_goals
    first
    | exact congrArg Vertex.base (by omega)
    | obtain ⟨rfl, hx⟩ := hx
      obtain ⟨rfl, hy⟩ := hy
      first
      | exact congrArg (Vertex.left _) (Fin.ext (by omega))
      | exact congrArg (Vertex.right _) (Fin.ext (by omega))

private theorem clique_eq_of_kind {s : Set Vertex} (hs : graph.IsClique s)
    {x y : Vertex} (hx : x ∈ s) (hy : y ∈ s) (h : kind x = kind y) : x = y := by
  by_contra hne
  obtain ⟨_, t, hxt, hyt⟩ := hs hx hy hne
  exact hne (tile_eq_of_kind hxt hyt h)

private theorem base_left {k n : ℕ} {i : Fin n}
    (h : graph.Adj (.base k) (.left n i)) : k = i.val := by
  obtain ⟨_, t, hx, hy⟩ := h
  change tile t _ at hx
  change tile t _ at hy
  cases t <;> simp [tile] at hx hy
  omega

private theorem base_right {k n : ℕ} {i : Fin n}
    (h : graph.Adj (.base k) (.right n i)) : k = i.val + 1 := by
  obtain ⟨_, t, hx, hy⟩ := h
  change tile t _ at hx
  change tile t _ at hy
  cases t <;> simp [tile] at hx hy
  omega

private theorem left_right {n m : ℕ} {i : Fin n} {j : Fin m}
    (h : graph.Adj (.left n i) (.right m j)) :
    n = m ∧ (i.val = j.val ∨ i.val = j.val + 1) := by
  obtain ⟨_, t, hx, hy⟩ := h
  change tile t _ at hx
  change tile t _ at hy
  cases t <;> simp [tile] at hx hy <;> omega

private theorem clique_sub_tile {s : Set Vertex} (hs : graph.IsClique s) :
    ∃ t, s ⊆ tile t := by
  by_cases hl : ∃ (n : ℕ) (i : Fin n), Vertex.left n i ∈ s
  · obtain ⟨n, i, hi⟩ := hl
    by_cases hr : ∃ (m : ℕ) (j : Fin m), Vertex.right m j ∈ s
    · obtain ⟨m, j, hj⟩ := hr
      obtain ⟨rfl, hij | hij⟩ := left_right (hs hi hj (by simp))
      · refine ⟨.inner n i, ?_⟩
        intro x hx
        cases x with
        | base k =>
          have hki := base_left (hs hx hi (by simp))
          have hkj := base_right (hs hx hj (by simp))
          omega
        | left m l =>
          rw [clique_eq_of_kind hs hx hi rfl]
          exact ⟨rfl, rfl⟩
        | right m l =>
          rw [clique_eq_of_kind hs hx hj rfl]
          exact ⟨rfl, hij.symm⟩
      · refine ⟨.outer n i.castSucc, ?_⟩
        intro x hx
        cases x with
        | base k => exact base_left (i := i) (hs hx hi (by simp))
        | left m l =>
          rw [clique_eq_of_kind hs hx hi rfl]
          exact ⟨rfl, rfl⟩
        | right m l =>
          rw [clique_eq_of_kind hs hx hj rfl]
          exact ⟨rfl, hij.symm⟩
    · refine ⟨.outer n i.castSucc, ?_⟩
      intro x hx
      cases x with
      | base k => exact base_left (i := i) (hs hx hi (by simp))
      | left m j =>
        rw [clique_eq_of_kind hs hx hi rfl]
        exact ⟨rfl, rfl⟩
      | right m j => exact (hr ⟨m, j, hx⟩).elim
  · by_cases hr : ∃ (m : ℕ) (j : Fin m), Vertex.right m j ∈ s
    · obtain ⟨m, j, hj⟩ := hr
      refine ⟨.outer m j.succ, ?_⟩
      intro x hx
      cases x with
      | base k => exact base_right (hs hx hj (by simp))
      | left n i => exact (hl ⟨n, i, hx⟩).elim
      | right n i =>
        rw [clique_eq_of_kind hs hx hj rfl]
        exact ⟨rfl, rfl⟩
    · by_cases hb : ∃ k, Vertex.base k ∈ s
      · obtain ⟨k, hk⟩ := hb
        refine ⟨.outer k (Fin.last k), ?_⟩
        intro x hx
        cases x with
        | base l =>
          rw [clique_eq_of_kind hs hx hk rfl]
          rfl
        | left n i => exact (hl ⟨n, i, hx⟩).elim
        | right n i => exact (hr ⟨n, i, hx⟩).elim
      · refine ⟨.outer 0 0, ?_⟩
        intro x hx
        cases x with
        | base k => exact (hb ⟨k, hx⟩).elim
        | left n i => exact (hl ⟨n, i, hx⟩).elim
        | right n i => exact (hr ⟨n, i, hx⟩).elim

private def Covers (C : Set Tile) : Prop :=
  ∀ v : Vertex, ∃ t ∈ C, v ∈ tile t

private noncomputable def inners (C : Set Tile) (n : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => Tile.inner n i ∈ C

private noncomputable def outers (C : Set Tile) (n : ℕ) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun j => Tile.outer n j ∈ C

@[simp] private theorem mem_inners {C : Set Tile} {n : ℕ} {i : Fin n} :
    i ∈ inners C n ↔ Tile.inner n i ∈ C := by
  simp [inners]

@[simp] private theorem mem_outers {C : Set Tile} {n : ℕ} {j : Fin (n + 1)} :
    j ∈ outers C n ↔ Tile.outer n j ∈ C := by
  simp [outers]

private theorem outer_of_missing_inner {C : Set Tile} (hc : Covers C)
    {n : ℕ} {i : Fin n} (hi : i ∉ inners C n) :
    i.castSucc ∈ outers C n ∧ i.succ ∈ outers C n := by
  have missing : Tile.inner n i ∉ C := by simpa using hi
  constructor
  · obtain ⟨t, ht, hvt⟩ := hc (.left n i)
    rw [mem_outers]
    cases t with
    | inner m j =>
      change n = m ∧ i.val = j.val at hvt
      obtain ⟨rfl, h⟩ := hvt
      exact (missing ((Fin.ext h : i = j).symm ▸ ht)).elim
    | outer m j =>
      change n = m ∧ i.val = j.val at hvt
      obtain ⟨rfl, h⟩ := hvt
      exact (Fin.ext h : i.castSucc = j).symm ▸ ht
  · obtain ⟨t, ht, hvt⟩ := hc (.right n i)
    rw [mem_outers]
    cases t with
    | inner m j =>
      change n = m ∧ i.val = j.val at hvt
      obtain ⟨rfl, h⟩ := hvt
      exact (missing ((Fin.ext h : i = j).symm ▸ ht)).elim
    | outer m j =>
      change n = m ∧ i.val + 1 = j.val at hvt
      obtain ⟨rfl, h⟩ := hvt
      exact (Fin.ext h : i.succ = j).symm ▸ ht

/- A missing inner pair forces both adjacent outer tiles. Map it to the
right-hand outer tile. The first outer tile is outside the image. -/
private theorem active_bound {C : Set Tile} (hc : Covers C) {n : ℕ}
    (hactive : (outers C n).Nonempty) :
    n + 1 ≤ (inners C n).card + (outers C n).card := by
  classical
  let e := (outers C n).min' hactive
  have he : e ∈ outers C n := Finset.min'_mem _ _
  have hsub : ((Finset.univ \ inners C n).image Fin.succ) ⊆ (outers C n).erase e := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hleft, hright⟩ := outer_of_missing_inner hc (Finset.mem_sdiff.mp hi).2
    have hle : e ≤ i.castSucc := (outers C n).min'_le _ hleft
    refine Finset.mem_erase.mpr ⟨?_, hright⟩
    intro heq
    rw [← heq] at hle
    exact (Nat.not_succ_le_self i.val) hle
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Fin.succ_injective n),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_erase_of_mem he] at hcard
  have hi : (inners C n).card ≤ n := by
    simpa using Finset.card_le_univ (inners C n)
  have ho := Finset.card_pos.mpr hactive
  omega

private theorem block_bound {C : Set Tile} (hc : Covers C) (n : ℕ) :
    n ≤ (inners C n).card + (outers C n).card := by
  by_cases ha : (outers C n).Nonempty
  · have := active_bound hc ha
    omega
  · have hI : inners C n = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      by_contra hi
      exact ha ⟨i.castSucc, (outer_of_missing_inner hc hi).1⟩
    simp [hI]

private theorem active_above {C : Set Tile} (hc : Covers C) (k : ℕ) :
    ∃ n, k ≤ n ∧ (outers C n).Nonempty := by
  obtain ⟨t, ht, hv⟩ := hc (.base k)
  cases t with
  | inner n i => exact hv.elim
  | outer n j =>
    change k = j.val at hv
    exact ⟨n, by omega, j, mem_outers.mpr ht⟩

private def Tile.block : Tile → ℕ
  | .inner n _ | .outer n _ => n

private noncomputable def block (n : ℕ) (I : Finset (Fin n))
    (O : Finset (Fin (n + 1))) : Finset Tile := by
  classical
  exact I.image (Tile.inner n) ∪ O.image (Tile.outer n)

private theorem mem_block {n : ℕ} {I : Finset (Fin n)} {O : Finset (Fin (n + 1))}
    {t : Tile} (ht : t ∈ block n I O) :
    (∃ i ∈ I, Tile.inner n i = t) ∨ (∃ j ∈ O, Tile.outer n j = t) := by
  classical
  simpa only [block, Finset.mem_union, Finset.mem_image] using ht

private theorem inner_mem_block {n : ℕ} {I : Finset (Fin n)} {O : Finset (Fin (n + 1))}
    {i : Fin n} (hi : i ∈ I) : Tile.inner n i ∈ block n I O := by
  classical
  simp [block, Finset.mem_image_of_mem _ hi]

private theorem outer_mem_block {n : ℕ} {I : Finset (Fin n)} {O : Finset (Fin (n + 1))}
    {j : Fin (n + 1)} (hj : j ∈ O) : Tile.outer n j ∈ block n I O := by
  classical
  simp [block, Finset.mem_image_of_mem _ hj]

private theorem block_index {n : ℕ} {I : Finset (Fin n)} {O : Finset (Fin (n + 1))}
    {t : Tile} (ht : t ∈ block n I O) : t.block = n := by
  rcases mem_block ht with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩ <;> rfl

private theorem blocks_disjoint {n m : ℕ} (h : n ≠ m)
    (I : Finset (Fin n)) (O : Finset (Fin (n + 1)))
    (J : Finset (Fin m)) (P : Finset (Fin (m + 1))) :
    Disjoint (block n I O) (block m J P) :=
  Finset.disjoint_left.mpr fun _ ht hu => h ((block_index ht).symm.trans (block_index hu))

private theorem card_block (n : ℕ) (I : Finset (Fin n)) (O : Finset (Fin (n + 1))) :
    (block n I O).card = I.card + O.card := by
  classical
  have hdis : Disjoint (I.image (Tile.inner n)) (O.image (Tile.outer n)) := by
    rw [Finset.disjoint_left]
    intro t ht hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu
    cases hj
  rw [block, Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]

private noncomputable def used (C : Set Tile) (n : ℕ) : Finset Tile :=
  block n (inners C n) (outers C n)

private theorem used_mem {C : Set Tile} {n : ℕ} {t : Tile} (ht : t ∈ used C n) : t ∈ C := by
  rcases mem_block ht with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · exact mem_inners.mp hi
  · exact mem_outers.mp hj

private noncomputable def off (n : ℕ) : Finset Tile :=
  block n Finset.univ ∅

private noncomputable def on (n : ℕ) : Finset Tile :=
  block n ∅ Finset.univ

private theorem card_off (n : ℕ) : (off n).card = n := by
  simp [off, card_block]

private theorem card_on (n : ℕ) : (on n).card = n + 1 := by
  simp [on, card_block]

/- Turn off two active blocks and turn on a larger block. The latter
covers all base vertices that the removed tiles could have covered. -/
private theorem improve_tiles {C : Set Tile} (hc : Covers C) :
    ∃ A B : Finset Tile, (∀ t ∈ A, t ∈ C) ∧ B.card < A.card ∧
      ∀ t ∈ A, ∀ v ∈ tile t, ∃ u ∈ B, v ∈ tile u := by
  classical
  obtain ⟨a, _, ha⟩ := active_above hc 0
  obtain ⟨b, hab, hb⟩ := active_above hc (a + 1)
  let m := b + 1
  let A := (used C a ∪ used C b) ∪ used C m
  let B := (off a ∪ off b) ∪ on m
  have hindices {t : Tile} (ht : t ∈ A) :
      t.block = a ∨ t.block = b ∨ t.block = m := by
    change t ∈ (_ ∪ _) ∪ _ at ht
    rcases Finset.mem_union.mp ht with ht | ht
    · rcases Finset.mem_union.mp ht with ht | ht
      · exact Or.inl (block_index ht)
      · exact Or.inr (Or.inl (block_index ht))
    · exact Or.inr (Or.inr (block_index ht))
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro t ht
    change t ∈ (_ ∪ _) ∪ _ at ht
    simp only [Finset.mem_union] at ht
    rcases ht with (ht | ht) | ht
    all_goals exact used_mem ht
  · have hab' : a ≠ b := by omega
    have ham : a ≠ m := by dsimp [m]; omega
    have hbm : b ≠ m := by dsimp [m]; omega
    have hdis (n k : ℕ) (h : n ≠ k) : Disjoint (used C n) (used C k) :=
      blocks_disjoint h _ _ _ _
    have hA : A.card = (used C a).card + (used C b).card + (used C m).card := by
      dsimp only [A]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdis a m ham, hdis b m hbm⟩), Finset.card_union_of_disjoint (hdis a b hab')]
    have hB : B.card ≤ a + b + (m + 1) := by
      calc
        B.card ≤ (off a ∪ off b).card + (on m).card := Finset.card_union_le _ _
        _ ≤ (off a).card + (off b).card + (on m).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = a + b + (m + 1) := by rw [card_off, card_off, card_on]
    have hca := active_bound hc ha
    have hcb := active_bound hc hb
    have hcm := block_bound hc m
    rw [hA]
    simp only [used, card_block]
    omega
  · have hOff {n : ℕ} (hn : n = a ∨ n = b) {i : Fin n} :
        Tile.inner n i ∈ B := by
      have hi : Tile.inner n i ∈ off n := inner_mem_block (Finset.mem_univ _)
      change Tile.inner n i ∈ (_ ∪ _) ∪ _
      simp only [Finset.mem_union]
      rcases hn with h | h
      · exact Or.inl (Or.inl (by rw [← h]; exact hi))
      · exact Or.inl (Or.inr (by rw [← h]; exact hi))
    have hOn (j : Fin (m + 1)) : Tile.outer m j ∈ B := by
      have hj : Tile.outer m j ∈ on m := outer_mem_block (Finset.mem_univ _)
      exact Finset.mem_union_right _ hj
    intro t ht v hv
    cases v with
    | base k =>
      have hk : k ≤ t.block := by
        cases t with
        | inner n i => exact hv.elim
        | outer n j =>
          change k = j.val at hv
          change k ≤ n
          omega
      have hm : t.block ≤ m := by
        rcases hindices ht with h | h | h <;> dsimp [m] at * <;> omega
      let j : Fin (m + 1) := ⟨k, by omega⟩
      exact ⟨.outer m j, hOn j, rfl⟩
    | left n i =>
      have hn : n = t.block := by cases t <;> exact hv.1
      have hi : n = a ∨ n = b ∨ n = m := by simpa only [← hn] using hindices ht
      rcases hi with h | h | h
      · exact ⟨.inner n i, hOff (Or.inl h), rfl, rfl⟩
      · exact ⟨.inner n i, hOff (Or.inr h), rfl, rfl⟩
      · let j := (Fin.cast h i).castSucc
        exact ⟨.outer m j, hOn j, h, rfl⟩
    | right n i =>
      have hn : n = t.block := by cases t <;> exact hv.1
      have hi : n = a ∨ n = b ∨ n = m := by simpa only [← hn] using hindices ht
      rcases hi with h | h | h
      · exact ⟨.inner n i, hOff (Or.inl h), rfl, rfl⟩
      · exact ⟨.inner n i, hOff (Or.inr h), rfl, rfl⟩
      · let j := (Fin.cast h i).succ
        exact ⟨.outer m j, hOn j, h, rfl⟩

private theorem finite_replacement {V : Type} {G : SimpleGraph V} {C : Set (Set V)}
    (hc : IsStronglyMinimal G C) (A B : Finset (Set V))
    (hA : ∀ a ∈ A, a ∈ C) (hB : ∀ b ∈ B, G.IsClique b)
    (hcover : ∀ a ∈ A, ∀ v ∈ a, ∃ b ∈ B, v ∈ b) :
    A.card ≤ B.card := by
  classical
  let D := (C \ (A : Set (Set V))) ∪ (B : Set (Set V))
  have hD : IsCover G D := by
    constructor
    · intro d hd
      rcases hd with hd | hd
      · exact hc.1.1 d hd.1
      · exact hB d hd
    · apply Set.eq_univ_of_forall
      intro v
      have hv : v ∈ ⋃₀ C := hc.1.2.symm ▸ Set.mem_univ v
      obtain ⟨c, hC, hvc⟩ := Set.mem_sUnion.mp hv
      by_cases hca : c ∈ A
      · obtain ⟨b, hb, hvb⟩ := hcover c hca v hvc
        exact Set.mem_sUnion.mpr ⟨b, Or.inr hb, hvb⟩
      · exact Set.mem_sUnion.mpr ⟨c, Or.inl ⟨hC, hca⟩, hvc⟩
  have hleft : ((A \ B : Finset (Set V)) : Set (Set V)) ⊆ C \ D := by
    intro c hh
    obtain ⟨hca, hcb⟩ := Finset.mem_sdiff.mp hh
    exact ⟨hA c hca, fun hd => hd.elim (fun hr => hr.2 hca) hcb⟩
  have hright : D \ C ⊆ ((B \ A : Finset (Set V)) : Set (Set V)) := by
    intro c hc'
    have hcb : c ∈ B := hc'.1.elim (fun hr => (hc'.2 hr.1).elim) id
    exact Finset.mem_sdiff.mpr ⟨hcb, fun hca => hc'.2 (hA c hca)⟩
  have h := (Cardinal.mk_le_mk_of_subset hleft).trans
    ((hc.2 D hD).trans (Cardinal.mk_le_mk_of_subset hright))
  change Cardinal.mk ↥(A \ B) ≤ Cardinal.mk ↥(B \ A) at h
  rw [Cardinal.mk_coe_finset, Cardinal.mk_coe_finset] at h
  exact Finset.card_sdiff_le_card_sdiff_iff.mp (Nat.cast_le.mp h)

theorem exists_graph_without_strongly_minimal_cover :
    ∃ (V : Type) (G : SimpleGraph V), ¬ ∃ C : Set (Set V), IsStronglyMinimal G C := by
  classical
  refine ⟨Vertex, graph, ?_⟩
  rintro ⟨C, hc⟩
  let r (c : C) : Tile := (clique_sub_tile (hc.1.1 c.val c.property)).choose
  have hr (c : C) : c.val ⊆ tile (r c) :=
    (clique_sub_tile (hc.1.1 c.val c.property)).choose_spec
  have hcover : Covers (Set.range r) := by
    intro v
    have hv : v ∈ ⋃₀ C := hc.1.2.symm ▸ Set.mem_univ v
    obtain ⟨c, hC, hvc⟩ := Set.mem_sUnion.mp hv
    exact ⟨r ⟨c, hC⟩, ⟨⟨c, hC⟩, rfl⟩, hr ⟨c, hC⟩ hvc⟩
  obtain ⟨A, B, hA, hcard, hreplace⟩ := improve_tiles hcover
  let rep (t : A) : C := (hA t.val t.property).choose
  have hrep (t : A) : r (rep t) = t.val := (hA t.val t.property).choose_spec
  let f (t : A) : Set Vertex := (rep t).val
  have hf : Function.Injective f := by
    intro t u h
    apply Subtype.ext
    calc
      t.val = r (rep t) := (hrep t).symm
      _ = r (rep u) := congrArg r (Subtype.ext h)
      _ = u.val := hrep u
  let AA := A.attach.image f
  let BB := B.image tile
  have hAA : ∀ c ∈ AA, c ∈ C := by
    intro c h
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
    exact (rep t).property
  have hBB : ∀ b ∈ BB, graph.IsClique b := by
    intro b hb
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
    exact tile_clique t
  have hcover' : ∀ c ∈ AA, ∀ v ∈ c, ∃ b ∈ BB, v ∈ b := by
    intro c hh v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hh
    have hvt := hr (rep t) hv
    rw [hrep] at hvt
    obtain ⟨u, hu, hvu⟩ := hreplace t.val t.property v hvt
    exact ⟨tile u, Finset.mem_image_of_mem _ hu, hvu⟩
  have h := finite_replacement hc AA BB hAA hBB hcover'
  have hAAcard : AA.card = A.card := by
    simp only [AA, Finset.card_image_of_injective _ hf, Finset.card_attach]
  have hBBcard : BB.card ≤ B.card := Finset.card_image_le
  omega

end Proof_S_mo_422505

theorem OMA.solution : type_of% @OMA.S_mo_422505.main := by
  exact Proof_S_mo_422505.exists_graph_without_strongly_minimal_cover
