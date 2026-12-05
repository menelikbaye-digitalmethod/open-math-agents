import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1
import Mathlib

/-!
Reduction R1 of RamseyNumbers.ramsey_number_four_five.R1.H3 (degree-12 neighborhood test on Fin 24):
1. Proves via R(3, 4) = 9 that in any counterexample T ⊆ Fin 24 of size 12, every vertex v ∈ T
   has internal degree in {3, 4} and crossing degree at most 8 into U = univ \ T.
2. Proves via R(3, 4) = 9 and symmetry R(4, 3) = 9 that every vertex u ∈ U has at least 4
   neighbors in T and internal U-degree in [3, 8].
3. Proves by handshaking parity inside T that the number c₃ of degree-3 vertices in T is even
   (c₃ ∈ {0, 2, 4, 6, 8, 10, 12}), partitioning into four disjoint parity regimes H1..H4.
-/

section
namespace R45TwelveDegree
open SimpleGraph Finset RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_four_five_R1

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => 1)
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h

open Classical in
theorem inside_bounds_twelve (G : SimpleGraph (Fin 24)) (T : Finset (Fin 24)) (hT : T.card = 12)
    (noTri : ∀ S ⊆ T, ¬ G.IsNClique 3 S) (noInd : Gᶜ.CliqueFree 5)
    (v : Fin 24) (hv : v ∈ T) :
    3 ≤ (T.filter (G.Adj v)).card ∧ (T.filter (G.Adj v)).card ≤ 4 := by
  classical
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    let M := (T.erase v).filter (fun x => ¬ G.Adj v x)
    have hfilter_eq : (T.erase v).filter (G.Adj v) = T.filter (G.Adj v) := by
      ext x
      simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(G.ne_of_adj h.2).symm, h.1⟩, h.2⟩⟩
    have hsum := card_filter_add_not (T.erase v) (G.Adj v)
    rw [hfilter_eq, card_erase_of_mem hv, hT] at hsum
    have hM9 : 9 ≤ M.card := by dsimp [M]; omega
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin 9) (s := M) (by simp; omega)
    let Q := G.comap f
    let e : Q ↪g G := SimpleGraph.Embedding.comap f G
    let ec : Qᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
    have loc {S : Finset (Fin 9)} {x : Fin 24} (hx : x ∈ S.map f) : x ∈ M := by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hf ⟨i, rfl⟩
    refine nine_works Q ⟨?_, ?_⟩
    · intro S hS
      exact noTri (S.map f) (fun x hx => mem_of_mem_erase (mem_filter.mp (loc hx)).1) (map_clique e hS)
    · intro S hS
      apply noInd _ ((map_clique ec hS).insert (a := v) ?_)
      intro x hx
      obtain ⟨hx_er, hnot⟩ := mem_filter.mp (loc hx)
      exact (G.compl_adj v x).mpr ⟨(mem_erase.mp hx_er).1.symm, hnot⟩
  · by_contra! hgt
    obtain ⟨S, sub, size⟩ := exists_subset_card_eq hgt
    apply noInd S
    refine ⟨?_, size⟩
    intro x hx y hy ne
    have hx' := mem_filter.mp (sub hx)
    have hy' := mem_filter.mp (sub hy)
    refine (G.compl_adj x y).mpr ⟨ne, ?_⟩
    intro edge
    have two : G.IsNClique 2 {x, y} := by
      refine ⟨?_, by simp [ne]⟩
      rw [Finset.coe_insert, Finset.coe_singleton]
      exact isClique_pair.mpr (fun _ => edge)
    have all : ∀ z ∈ ({x, y} : Finset (Fin 24)), G.Adj v z := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx'.2
      · exact hy'.2
    refine noTri (insert v {x, y}) ?_ (two.insert all)
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hv
    · exact hx'.1
    · exact hy'.1

open Classical in
theorem crossing_from_T (G : SimpleGraph (Fin 24)) (T : Finset (Fin 24))
    (noK : G.CliqueFree 4) (outside : ∀ S, Disjoint S T → ¬ Gᶜ.IsNClique 4 S)
    (v : Fin 24) : ((univ \ T).filter (G.Adj v)).card ≤ 8 := by
  classical
  let N := (univ \ T).filter (G.Adj v)
  by_contra! hgt
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 9) (s := N) (by dsimp [N]; simp; omega)
  let Q := G.comap f
  let e : Q ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Qᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have loc {S : Finset (Fin 9)} {x : Fin 24} (hx : x ∈ S.map f) : x ∈ N := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hf ⟨i, rfl⟩
  refine nine_works Q ⟨?_, ?_⟩
  · intro S hS
    exact noK _ ((map_clique e hS).insert (a := v) (fun x hx => (mem_filter.mp (loc hx)).2))
  · intro S hS
    refine outside (S.map f) ?_ (map_clique ec hS)
    refine disjoint_left.mpr (fun x hx hxT => ?_)
    exact (mem_sdiff.mp (mem_filter.mp (loc hx)).1).2 hxT

open Classical in
theorem crossing_from_U (G : SimpleGraph (Fin 24)) (T : Finset (Fin 24)) (hT : T.card = 12)
    (noTri : ∀ S ⊆ T, ¬ G.IsNClique 3 S) (noInd : Gᶜ.CliqueFree 5)
    (u : Fin 24) (hu : u ∈ univ \ T) : 4 ≤ (T.filter (G.Adj u)).card := by
  classical
  by_contra! hlt
  let M := T.filter (fun x => ¬ G.Adj u x)
  have hsum := card_filter_add_not T (G.Adj u)
  rw [hT] at hsum
  have hM9 : 9 ≤ M.card := by dsimp [M]; omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 9) (s := M) (by simp; omega)
  let Q := G.comap f
  let e : Q ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Qᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have loc {S : Finset (Fin 9)} {x : Fin 24} (hx : x ∈ S.map f) : x ∈ M := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hf ⟨i, rfl⟩
  refine nine_works Q ⟨?_, ?_⟩
  · intro S hS
    exact noTri (S.map f) (fun x hx => (mem_filter.mp (loc hx)).1) (map_clique e hS)
  · intro S hS
    apply noInd _ ((map_clique ec hS).insert (a := u) ?_)
    intro x hx
    obtain ⟨hxT, hnot⟩ := mem_filter.mp (loc hx)
    have hne : u ≠ x := fun h => (mem_sdiff.mp hu).2 (h ▸ hxT)
    exact (G.compl_adj u x).mpr ⟨hne, hnot⟩

open Classical in
theorem outside_degree_bounds (G : SimpleGraph (Fin 24)) (T : Finset (Fin 24)) (hT : T.card = 12)
    (noK : G.CliqueFree 4) (outside : ∀ S, Disjoint S T → ¬ Gᶜ.IsNClique 4 S)
    (u : Fin 24) (hu : u ∈ univ \ T) :
    3 ≤ ((univ \ T).filter (G.Adj u)).card ∧ ((univ \ T).filter (G.Adj u)).card ≤ 8 := by
  classical
  refine ⟨?_, crossing_from_T G T noK outside u⟩
  by_contra! hlt
  let U := univ \ T
  have hUcard : U.card = 12 := by
    have hs : U = Tᶜ := by ext x; simp [U]
    rw [hs, Finset.card_compl, Fintype.card_fin, hT]
  let M := (U.erase u).filter (fun x => ¬ G.Adj u x)
  have hfilter_eq : (U.erase u).filter (G.Adj u) = U.filter (G.Adj u) := by
    ext x
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(G.ne_of_adj h.2).symm, h.1⟩, h.2⟩⟩
  have hsum := card_filter_add_not (U.erase u) (G.Adj u)
  rw [hfilter_eq, card_erase_of_mem hu, hUcard] at hsum
  have hM9 : 9 ≤ M.card := by dsimp [M, U] at *; omega
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 9) (s := M) (by simp; omega)
  let Q := G.comap f
  let e : Q ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Qᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have loc {S : Finset (Fin 9)} {x : Fin 24} (hx : x ∈ S.map f) : x ∈ M := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hf ⟨i, rfl⟩
  refine ((IsGraphRamsey.symm 9 3 4).mp nine_works) Q ⟨CliqueFree.comap e.isContained noK, ?_⟩
  intro S hS
  have hcl : Gᶜ.IsNClique 4 (insert u (S.map f)) := by
    refine (map_clique ec hS).insert (a := u) ?_
    intro x hx
    obtain ⟨hx_er, hnot⟩ := mem_filter.mp (loc hx)
    exact (G.compl_adj u x).mpr ⟨(mem_erase.mp hx_er).1.symm, hnot⟩
  refine outside (insert u (S.map f)) ?_ hcl
  refine disjoint_left.mpr (fun x hx hxT => ?_)
  rcases mem_insert.mp hx with rfl | hx'
  · exact (mem_sdiff.mp hu).2 hxT
  · exact (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp (loc hx')).1)).2 hxT

open Classical in
theorem even_deg_three_count (G : SimpleGraph (Fin 24)) (T : Finset (Fin 24)) (hT : T.card = 12)
    (hdeg : ∀ v ∈ T, 3 ≤ (T.filter (G.Adj v)).card ∧ (T.filter (G.Adj v)).card ≤ 4) :
    let c3 := (T.filter (fun v => (T.filter (G.Adj v)).card = 3)).card
    c3 = 0 ∨ (c3 = 2 ∨ c3 = 4) ∨ (c3 = 6 ∨ c3 = 8) ∨ (c3 = 10 ∨ c3 = 12) := by
  classical
  intro c3
  let H : SimpleGraph {x : Fin 24 // x ∈ T} := G.induce (↑T : Set (Fin 24))
  have hdeg_eq (v : {x : Fin 24 // x ∈ T}) :
      H.degree v = (T.filter (G.Adj v.val)).card := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      exact mem_filter.mpr ⟨w.property, (H.mem_neighborFinset v w).mp hw⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro x hx
      obtain ⟨hxT, hadj⟩ := mem_filter.mp hx
      exact ⟨⟨x, hxT⟩, (H.mem_neighborFinset v ⟨x, hxT⟩).mpr hadj, rfl⟩
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hsum_sub : (∑ v : {x : Fin 24 // x ∈ T}, H.degree v) =
      ∑ x ∈ T, (T.filter (G.Adj x)).card := by
    simp_rw [hdeg_eq]
    exact Finset.sum_coe_sort T (fun x => (T.filter (G.Adj x)).card)
  rw [hsum_sub] at hhand
  let T3 := T.filter (fun v => (T.filter (G.Adj v)).card = 3)
  let T4 := T.filter (fun v => ¬ (T.filter (G.Adj v)).card = 3)
  have hpart := Finset.sum_filter_add_sum_filter_not T
    (fun v => (T.filter (G.Adj v)).card = 3) (fun v => (T.filter (G.Adj v)).card)
  have hsum3 : (∑ x ∈ T3, (T.filter (G.Adj x)).card) = 3 * T3.card := by
    have hc : ∀ x ∈ T3, (T.filter (G.Adj x)).card = 3 := fun x hx => (mem_filter.mp hx).2
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum4 : (∑ x ∈ T4, (T.filter (G.Adj x)).card) = 4 * T4.card := by
    have hc : ∀ x ∈ T4, (T.filter (G.Adj x)).card = 4 := by
      intro x hx
      obtain ⟨hxT, hne3⟩ := mem_filter.mp hx
      have hb := hdeg x hxT
      omega
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard12 : T3.card + T4.card = 12 := by
    have hc := card_filter_add_not T (fun v => (T.filter (G.Adj v)).card = 3)
    change T3.card + T4.card = T.card at hc
    omega
  have hsum_eq : 3 * T3.card + 4 * T4.card = 2 * H.edgeFinset.card := by
    calc 3 * T3.card + 4 * T4.card
        = (∑ x ∈ T3, (T.filter (G.Adj x)).card) + (∑ x ∈ T4, (T.filter (G.Adj x)).card) := by
          rw [hsum3, hsum4]
      _ = ∑ x ∈ T, (T.filter (G.Adj x)).card := hpart
      _ = 2 * H.edgeFinset.card := hhand
  change T3.card = 0 ∨ (T3.card = 2 ∨ T3.card = 4) ∨ (T3.card = 6 ∨ T3.card = 8) ∨ (T3.card = 10 ∨ T3.card = 12)
  omega

end R45TwelveDegree
end

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1
open SimpleGraph Finset

open Classical in
/-- Regime 1: `T` induces a 4-regular 12-vertex `(3, 5)`-Ramsey graph (`c₃ = 0`). -/
def H1 : Prop :=
  ∀ (H : SimpleGraph (Fin 24)), H.CliqueFree 4 → Hᶜ.CliqueFree 5 →
    ∀ T : Finset (Fin 24), T.card = 12 →
    (∀ S ⊆ T, ¬ H.IsNClique 3 S) → (∀ S, Disjoint S T → ¬ Hᶜ.IsNClique 4 S) →
    (∀ v ∈ T, (T.filter (H.Adj v)).card = 4 ∧ ((univ \ T).filter (H.Adj v)).card ≤ 8) →
    (∀ u ∈ univ \ T, 4 ≤ (T.filter (H.Adj u)).card ∧
      3 ≤ ((univ \ T).filter (H.Adj u)).card ∧ ((univ \ T).filter (H.Adj u)).card ≤ 8) →
    False

open Classical in
/-- Regime 2: `T` has `2` or `4` vertices of internal degree `3` and the rest of degree `4`. -/
def H2 : Prop :=
  ∀ (H : SimpleGraph (Fin 24)), H.CliqueFree 4 → Hᶜ.CliqueFree 5 →
    ∀ T : Finset (Fin 24), T.card = 12 →
    (∀ S ⊆ T, ¬ H.IsNClique 3 S) → (∀ S, Disjoint S T → ¬ Hᶜ.IsNClique 4 S) →
    (∀ v ∈ T, 3 ≤ (T.filter (H.Adj v)).card ∧ (T.filter (H.Adj v)).card ≤ 4 ∧
      ((univ \ T).filter (H.Adj v)).card ≤ 8) →
    (∀ u ∈ univ \ T, 4 ≤ (T.filter (H.Adj u)).card ∧
      3 ≤ ((univ \ T).filter (H.Adj u)).card ∧ ((univ \ T).filter (H.Adj u)).card ≤ 8) →
    ((T.filter (fun v => (T.filter (H.Adj v)).card = 3)).card = 2 ∨
     (T.filter (fun v => (T.filter (H.Adj v)).card = 3)).card = 4) →
    False

open Classical in
/-- Regime 3: `T` has `6` or `8` vertices of internal degree `3` and the rest of degree `4`. -/
def H3 : Prop :=
  ∀ (H : SimpleGraph (Fin 24)), H.CliqueFree 4 → Hᶜ.CliqueFree 5 →
    ∀ T : Finset (Fin 24), T.card = 12 →
    (∀ S ⊆ T, ¬ H.IsNClique 3 S) → (∀ S, Disjoint S T → ¬ Hᶜ.IsNClique 4 S) →
    (∀ v ∈ T, 3 ≤ (T.filter (H.Adj v)).card ∧ (T.filter (H.Adj v)).card ≤ 4 ∧
      ((univ \ T).filter (H.Adj v)).card ≤ 8) →
    (∀ u ∈ univ \ T, 4 ≤ (T.filter (H.Adj u)).card ∧
      3 ≤ ((univ \ T).filter (H.Adj u)).card ∧ ((univ \ T).filter (H.Adj u)).card ≤ 8) →
    ((T.filter (fun v => (T.filter (H.Adj v)).card = 3)).card = 6 ∨
     (T.filter (fun v => (T.filter (H.Adj v)).card = 3)).card = 8) →
    False

open Classical in
/-- Regime 4: `T` has `10` or `12` vertices of internal degree `3` (including 3-regular `T`). -/
def H4 : Prop :=
  ∀ (H : SimpleGraph (Fin 24)), H.CliqueFree 4 → Hᶜ.CliqueFree 5 →
    ∀ T : Finset (Fin 24), T.card = 12 →
    (∀ S ⊆ T, ¬ H.IsNClique 3 S) → (∀ S, Disjoint S T → ¬ Hᶜ.IsNClique 4 S) →
    (∀ v ∈ T, 3 ≤ (T.filter (H.Adj v)).card ∧ (T.filter (H.Adj v)).card ≤ 4 ∧
      ((univ \ T).filter (H.Adj v)).card ≤ 8) →
    (∀ u ∈ univ \ T, 4 ≤ (T.filter (H.Adj u)).card ∧
      3 ≤ ((univ \ T).filter (H.Adj u)).card ∧ ((univ \ T).filter (H.Adj u)).card ≤ 8) →
    ((T.filter (fun v => (T.filter (H.Adj v)).card = 3)).card = 10 ∨
     (T.filter (fun v => (T.filter (H.Adj v)).card = 3)).card = 12) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1.H3 := by
  classical
  intro h1 h2 h3 h4 H noK noInd T hT
  by_contra contrary
  have noTri : ∀ S ⊆ T, ¬ H.IsNClique 3 S := fun S hS hs => contrary (Or.inl ⟨S, hS, hs⟩)
  have out : ∀ S, Disjoint S T → ¬ Hᶜ.IsNClique 4 S := fun S hd hs => contrary (Or.inr ⟨S, hd, hs⟩)
  have hdegT : ∀ v ∈ T, 3 ≤ (T.filter (H.Adj v)).card ∧ (T.filter (H.Adj v)).card ≤ 4 :=
    fun v hv => R45TwelveDegree.inside_bounds_twelve H T hT noTri noInd v hv
  have hfullT : ∀ v ∈ T, 3 ≤ (T.filter (H.Adj v)).card ∧ (T.filter (H.Adj v)).card ≤ 4 ∧
      ((univ \ T).filter (H.Adj v)).card ≤ 8 :=
    fun v hv => ⟨(hdegT v hv).1, (hdegT v hv).2, R45TwelveDegree.crossing_from_T H T noK out v⟩
  have hfullU : ∀ u ∈ univ \ T, 4 ≤ (T.filter (H.Adj u)).card ∧
      3 ≤ ((univ \ T).filter (H.Adj u)).card ∧ ((univ \ T).filter (H.Adj u)).card ≤ 8 := by
    intro u hu
    have hb := R45TwelveDegree.outside_degree_bounds H T hT noK out u hu
    exact ⟨R45TwelveDegree.crossing_from_U H T hT noTri noInd u hu, hb.1, hb.2⟩
  have hpar := R45TwelveDegree.even_deg_three_count H T hT hdegT
  dsimp only at hpar
  rcases hpar with hc0 | hc24 | hc68 | hc1012
  · apply h1 H noK noInd T hT noTri out ?_ hfullU
    intro v hv
    have hb := hfullT v hv
    have hne3 : (T.filter (H.Adj v)).card ≠ 3 := by
      intro heq
      have hm : v ∈ T.filter (fun w => (T.filter (H.Adj w)).card = 3) := mem_filter.mpr ⟨hv, heq⟩
      have hpos := card_pos.mpr ⟨v, hm⟩
      omega
    exact ⟨by omega, hb.2.2⟩
  · exact h2 H noK noInd T hT noTri out hfullT hfullU hc24
  · exact h3 H noK noInd T hT noTri out hfullT hfullU hc68
  · exact h4 H noK noInd T hT noTri out hfullT hfullU hc1012

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H3_R1
