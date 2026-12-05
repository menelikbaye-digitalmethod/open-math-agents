import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2
import Mathlib

/-!
Reduction R1 of RamseyNumbers.ramsey_number_four_five.R2.H2 (disjoint cones over a 19-vertex core):
1. Proves the small Ramsey numbers R(3, 3) ≤ 6, R(3, 4) ≤ 9, R(3, 5) ≤ 14, and R(4, 4) ≤ 18
   from degree-complement bounds (adapted from RamseyNumbers.ramsey_number_four_five.R1).
2. Deduces that the 19-vertex core C has Cᶜ.CliqueFree 5, every page N i has size at most 13,
   and every vertex of Fin 19 lies in at least one page N i.
3. For any two disjoint cones X, Y in Fin 19, proves via R(4, 4) ≤ 18 on Xᶜ and R(3, 4) ≤ 9
   on X and Y that 2 ≤ X.card ≤ 8, 2 ≤ Y.card ≤ 8, and ∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3,
   orders X.card ≤ Y.card by symmetry, and splits into four disjoint cone-size regimes H1..H4.
-/

section
namespace R45BookCones
open RamseyNumbers SimpleGraph

private lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

private lemma nonneighbors_lt {n k m r : ℕ} (hr : IsGraphRamsey m r k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree r)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) :=
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i

private lemma six_works : IsGraphRamsey 6 3 3 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := degree_lt Gᶜ hc (by simpa using hG : Gᶜᶜ.CliqueFree 3) 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

private lemma nine_works : IsGraphRamsey 9 3 4 := by
  classical
  rintro G ⟨hG, hc⟩
  have hdegree (v : Fin 9) : G.degree v = 3 := by
    have hd := degree_lt G hG hc v
    have hdc := nonneighbors_lt six_works G hG hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

private lemma fourteen_works : IsGraphRamsey 14 3 5 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := nonneighbors_lt nine_works G hG hc 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

private lemma eighteen_works : IsGraphRamsey 18 4 4 := by
  classical
  rintro G ⟨ht, hi⟩
  have nine := (IsGraphRamsey.symm 9 3 4).mp nine_works
  have lo := nonneighbors_lt nine G ht hi 0
  have hi' := nonneighbors_lt nine Gᶜ hi (by simpa using ht : Gᶜᶜ.CliqueFree 4) 0
  rw [G.degree_compl, Fintype.card_fin] at lo
  rw [Gᶜ.degree_compl, G.degree_compl, Fintype.card_fin] at hi'
  omega

private lemma map_clique {n m k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (e : G ↪g H) {S : Finset (Fin n)} (hs : G.IsNClique k S) :
    H.IsNClique k (S.map e.toEmbedding) := by
  refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  exact e.map_adj_iff.mpr (hs.isClique hi hj (fun h => hxy (congrArg e h)))

lemma compl_cliqueFree_five {C : SimpleGraph (Fin 19)} {N : Fin 4 → Finset (Fin 19)}
    (hcov : ∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) :
    Cᶜ.CliqueFree 5 := by
  intro t ht
  have h := hcov t ht.isClique
  rw [ht.card_eq] at h
  omega

lemma page_card_le_thirteen {C : SimpleGraph (Fin 19)} {N : Fin 4 → Finset (Fin 19)}
    (hC5 : Cᶜ.CliqueFree 5)
    (hN : ∀ i t, C.IsNClique 3 t → ¬ t ⊆ N i) (i : Fin 4) :
    (N i).card ≤ 13 := by
  classical
  by_contra! hbig
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 14) (s := N i) (by simp; omega)
  let H := C.comap f
  let e : H ↪g C := SimpleGraph.Embedding.comap f C
  let ec : Hᶜ ↪g Cᶜ := SimpleGraph.Embedding.complEquiv e
  refine fourteen_works H ⟨?_, CliqueFree.comap ec.isContained hC5⟩
  intro s hs
  apply hN i (s.map f) (map_clique e hs)
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
  exact hf ⟨j, rfl⟩

lemma cover_all {C : SimpleGraph (Fin 19)} {N : Fin 4 → Finset (Fin 19)}
    (hcov : ∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4)
    (v : Fin 19) : ∃ i : Fin 4, v ∈ N i := by
  by_contra! hall
  have hcl : Cᶜ.IsClique (↑({v} : Finset (Fin 19)) : Set (Fin 19)) := by simp
  have h := hcov {v} hcl
  have hfilt : (Finset.univ.filter (fun i : Fin 4 => Disjoint ({v} : Finset (Fin 19)) (N i))) =
      Finset.univ := by
    ext i
    simp [hall i]
  rw [Finset.card_singleton, hfilt, Finset.card_univ, Fintype.card_fin] at h
  omega

lemma cone_card_ge_two {C : SimpleGraph (Fin 19)} (hC4 : C.CliqueFree 4)
    {Z : Finset (Fin 19)} (hhit : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t Z) :
    2 ≤ Z.card := by
  classical
  by_contra! hsmall
  let U : Finset (Fin 19) := Zᶜ
  have hle : Z.card ≤ 19 := by simpa using Finset.card_le_univ Z
  have hUcard : 18 ≤ U.card := by
    have hc : U.card = 19 - Z.card := by simp [U, Finset.card_compl]
    omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 18) (s := U) (by simpa using hUcard)
  let H := C.comap f
  let e : H ↪g C := SimpleGraph.Embedding.comap f C
  let ec : Hᶜ ↪g Cᶜ := SimpleGraph.Embedding.complEquiv e
  refine eighteen_works H ⟨CliqueFree.comap e.isContained hC4, ?_⟩
  intro s hs
  apply hhit (s.map f) (map_clique ec hs)
  refine Finset.disjoint_left.mpr ?_
  intro x hx hxZ
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
  exact (Finset.mem_compl.mp (hf ⟨j, rfl⟩)) hxZ

lemma disjoint_cone_card_le_eight {C : SimpleGraph (Fin 19)}
    {X Y : Finset (Fin 19)}
    (hX3 : ∀ t, C.IsNClique 3 t → ¬ t ⊆ X)
    (hY4 : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t Y)
    (hdis : Disjoint X Y) : X.card ≤ 8 := by
  classical
  by_contra! hbig
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 9) (s := X) (by simp; omega)
  let H := C.comap f
  let e : H ↪g C := SimpleGraph.Embedding.comap f C
  let ec : Hᶜ ↪g Cᶜ := SimpleGraph.Embedding.complEquiv e
  refine nine_works H ⟨?_, ?_⟩
  · intro s hs
    apply hX3 (s.map f) (map_clique e hs)
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    exact hf ⟨j, rfl⟩
  · intro s hs
    apply hY4 (s.map f) (map_clique ec hs)
    refine Disjoint.mono_left ?_ hdis
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    exact hf ⟨j, rfl⟩

lemma inter_page_le_three {C : SimpleGraph (Fin 19)} {N : Fin 4 → Finset (Fin 19)}
    {X Y : Finset (Fin 19)}
    (hXind : ∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19)))
    (hY4 : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t Y)
    (hdis : Disjoint X Y) (i : Fin 4) : (X ∩ N i).card ≤ 3 := by
  by_contra! h4
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h4
  have hcl : Cᶜ.IsClique (↑(X ∩ N i) : Set (Fin 19)) := C.isClique_compl.mpr (hXind i)
  have hs4 : Cᶜ.IsNClique 4 s := ⟨hcl.subset (Finset.coe_subset.mpr hs_sub), hs_card⟩
  exact hY4 s hs4 (Disjoint.mono_left (hs_sub.trans Finset.inter_subset_left) hdis)

end R45BookCones
end

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1

/-- Regime 1: smaller cone has cardinality `2` or `3` (`Xᶜ` has 16 or 17 vertices and is `(4, 4)`-free). -/
def H1 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    ∀ X Y : Finset (Fin 19), cone X → cone Y → Disjoint X Y →
      2 ≤ X.card → X.card ≤ 3 → X.card ≤ Y.card → Y.card ≤ 8 →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) → False

/-- Regime 2: smaller cone has cardinality `4` or `5`. -/
def H2 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    ∀ X Y : Finset (Fin 19), cone X → cone Y → Disjoint X Y →
      4 ≤ X.card → X.card ≤ 5 → X.card ≤ Y.card → Y.card ≤ 8 →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) → False

/-- Regime 3: smaller cone has cardinality `6`. -/
def H3 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    ∀ X Y : Finset (Fin 19), cone X → cone Y → Disjoint X Y →
      X.card = 6 → X.card ≤ Y.card → Y.card ≤ 8 →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) → False

/-- Regime 4: both cones have cardinality `7` or `8` (at most 5 vertices outside `X ∪ Y`). -/
def H4 : Prop :=
  ∀ (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19)),
    C.CliqueFree 4 → Cᶜ.CliqueFree 5 →
    (∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i) →
    (∀ v : Fin 19, ∃ i, v ∈ N i) →
    (∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4) →
    let cone := fun X : Finset (Fin 19) =>
      (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
      (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
      (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X)
    ∀ X Y : Finset (Fin 19), cone X → cone Y → Disjoint X Y →
      7 ≤ X.card → X.card ≤ 8 → X.card ≤ Y.card → Y.card ≤ 8 →
      (∀ i, (X ∩ N i).card ≤ 3 ∧ (Y ∩ N i).card ≤ 3) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2.H2 := by
  intro h1 h2 h3 h4 C N hC4 hN hcov cone X Y hX hY hdis
  have hC5 := R45BookCones.compl_cliqueFree_five hcov
  have hN13 : ∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i :=
    fun i => ⟨R45BookCones.page_card_le_thirteen hC5 hN i, hN i⟩
  have hcover := R45BookCones.cover_all hcov
  have dispatch : ∀ A B : Finset (Fin 19), cone A → cone B → Disjoint A B → A.card ≤ B.card → False := by
    intro A B hA hB hd hab
    have ha2 : 2 ≤ A.card := R45BookCones.cone_card_ge_two hC4 hA.2.2
    have hb8 : B.card ≤ 8 := R45BookCones.disjoint_cone_card_le_eight hB.1 hA.2.2 hd.symm
    have ha8 : A.card ≤ 8 := hab.trans hb8
    have hint : ∀ i, (A ∩ N i).card ≤ 3 ∧ (B ∩ N i).card ≤ 3 := fun i =>
      ⟨R45BookCones.inter_page_le_three hA.2.1 hB.2.2 hd i,
       R45BookCones.inter_page_le_three hB.2.1 hA.2.2 hd.symm i⟩
    have hcases : (2 ≤ A.card ∧ A.card ≤ 3) ∨ (4 ≤ A.card ∧ A.card ≤ 5) ∨
        A.card = 6 ∨ (7 ≤ A.card ∧ A.card ≤ 8) := by omega
    rcases hcases with ⟨hl, hu⟩ | ⟨hl, hu⟩ | heq6 | ⟨hl, hu⟩
    · exact h1 C N hC4 hC5 hN13 hcover hcov A B hA hB hd hl hu hab hb8 hint
    · exact h2 C N hC4 hC5 hN13 hcover hcov A B hA hB hd hl hu hab hb8 hint
    · exact h3 C N hC4 hC5 hN13 hcover hcov A B hA hB hd heq6 hab hb8 hint
    · exact h4 C N hC4 hC5 hN13 hcover hcov A B hA hB hd hl hu hab hb8 hint
  rcases le_total X.card Y.card with hle | hle
  · exact dispatch X Y hX hY hdis hle
  · exact dispatch Y X hY hX hdis.symm hle

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1
