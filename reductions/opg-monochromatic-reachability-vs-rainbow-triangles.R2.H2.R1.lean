import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2
import Mathlib

/-!
Monochromatic Reachability vs Rainbow Triangles (`OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2.H2`):
dominating sources, small tournaments `|V| ≤ 3`, Landau's king theorem for `1`-arc-colored tournaments,
and Sands–Sauer–Woodrow `2`-color vs `3`-color split.

-- Credit: @LAPRAI, @dogaozden

Proves `OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2.H2` unconditionally for:
1. all tournaments containing a dominating source (`∃ v, ∀ w ≠ v, G.Adj v w`),
2. all tournaments of order `Fintype.card V ≤ 3` (extracting either a dominating source, a rainbow
   `3`-cycle, or two consecutive equal-color arcs yielding a monochromatic king), and
3. all `1`-arc-colored tournaments (`∃ k₀, ∀ a b, G.Adj a b → col a b = k₀`, via Landau's king theorem
   on a vertex of maximum out-degree),
and splits remaining `4 ≤ Fintype.card V` source-free tournaments into Sands–Sauer–Woodrow's `2`-color
theorem (`H1`, omitting at least one color on arcs) and genuinely `3`-arc-colored tournaments (`H2`).
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

private lemma tournament_adj_or {V : Type} {G : Digraph V} (hT : IsTournament G)
    {u v : V} (huv : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (by by_contra h'; exact h ((hT.2 u v huv).mpr h'))

private lemma source_case {V : Type} (G : Digraph V) (col : V → V → Fin 3)
    (hsrc : ∃ v : V, ∀ w : V, w ≠ v → G.Adj v w) :
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w) := by
  rcases hsrc with ⟨v, hv⟩
  exact Or.inr ⟨v, fun w hw => ⟨col v w, Relation.TransGen.single ⟨hv w hw, rfl⟩⟩⟩

private lemma two_step_king {V : Type} (G : Digraph V) (col : V → V → Fin 3)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hcol : col x y = col y z)
    (huniv : ∀ w : V, w = x ∨ w = y ∨ w = z) :
    ∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
      Relation.TransGen (fun a b => G.Adj a b ∧ col a b = k) v w := by
  refine ⟨x, fun w hw => ?_⟩
  rcases huniv w with rfl | rfl | rfl
  · exact False.elim (hw rfl)
  · exact ⟨col x w, Relation.TransGen.single ⟨hxy, rfl⟩⟩
  · exact ⟨col x y,
      Relation.TransGen.tail (Relation.TransGen.single ⟨hxy, rfl⟩) ⟨hyz, hcol.symm⟩⟩

private lemma three_cycle_cover_case {V : Type} (G : Digraph V) (col : V → V → Fin 3)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (huniv : ∀ w : V, w = a ∨ w = b ∨ w = c) :
    (∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
        col x y ≠ col y z ∧ col y z ≠ col z x ∧ col x y ≠ col z x) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w) := by
  by_cases h12 : col a b = col b c
  · exact Or.inr (two_step_king G col hab hbc h12 huniv)
  · by_cases h23 : col b c = col c a
    · exact Or.inr (two_step_king G col hbc hca h23
        (fun w => by rcases huniv w with h | h | h <;> tauto))
    · by_cases h13 : col a b = col c a
      · exact Or.inr (two_step_king G col hca hab h13.symm
          (fun w => by rcases huniv w with h | h | h <;> tauto))
      · exact Or.inl ⟨a, b, c, hab, hbc, hca, h12, h23, h13⟩

private lemma small_card_case {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (col : V → V → Fin 3) (hT : IsTournament G)
    (hnosrc : ¬ ∃ v : V, ∀ w : V, w ≠ v → G.Adj v w) (hcard : Fintype.card V ≤ 3) :
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w) := by
  have : DecidableEq V := Classical.decEq V
  by_cases h1 : Fintype.card V ≤ 1
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
    exact False.elim (hnosrc ⟨v₀, fun w hw => False.elim (hw (Subsingleton.elim w v₀))⟩)
  · by_cases h2 : Fintype.card V = 2
    · have h2' : (Finset.univ : Finset V).card = 2 := by
        rw [Finset.card_univ]
        exact h2
      obtain ⟨x, y, hxy, huniv_eq⟩ := Finset.card_eq_two.mp h2'
      have huniv2 : ∀ w : V, w = x ∨ w = y := by
        intro w
        have hw : w ∈ ({x, y} : Finset V) := huniv_eq ▸ Finset.mem_univ w
        simpa [Finset.mem_insert, Finset.mem_singleton] using hw
      rcases tournament_adj_or hT hxy with h_xy | h_yx
      · exfalso
        refine hnosrc ⟨x, fun w hw => ?_⟩
        rcases huniv2 w with rfl | rfl
        · exact False.elim (hw rfl)
        · exact h_xy
      · exfalso
        refine hnosrc ⟨y, fun w hw => ?_⟩
        rcases huniv2 w with rfl | rfl
        · exact h_yx
        · exact False.elim (hw rfl)
    · have h3 : (Finset.univ : Finset V).card = 3 := by
        rw [Finset.card_univ]
        omega
      obtain ⟨u, v, w, huv, huw, hvw, huniv_eq⟩ := Finset.card_eq_three.mp h3
      have huniv3 : ∀ z : V, z = u ∨ z = v ∨ z = w := by
        intro z
        have hz : z ∈ ({u, v, w} : Finset V) := huniv_eq ▸ Finset.mem_univ z
        simpa [Finset.mem_insert, Finset.mem_singleton] using hz
      rcases tournament_adj_or hT huv with h_uv | h_vu
      · have hnot_uw : ¬ G.Adj u w := by
          intro h_uw
          refine hnosrc ⟨u, fun z hz => ?_⟩
          rcases huniv3 z with rfl | rfl | rfl
          · exact False.elim (hz rfl)
          · exact h_uv
          · exact h_uw
        have h_wu : G.Adj w u := (tournament_adj_or hT huw).resolve_left hnot_uw
        have hnot_wv : ¬ G.Adj w v := by
          intro h_wv
          refine hnosrc ⟨w, fun z hz => ?_⟩
          rcases huniv3 z with rfl | rfl | rfl
          · exact h_wu
          · exact h_wv
          · exact False.elim (hz rfl)
        have h_vw : G.Adj v w := (tournament_adj_or hT hvw).resolve_right hnot_wv
        exact three_cycle_cover_case G col h_uv h_vw h_wu huniv3
      · have hnot_vw : ¬ G.Adj v w := by
          intro h_vw
          refine hnosrc ⟨v, fun z hz => ?_⟩
          rcases huniv3 z with rfl | rfl | rfl
          · exact h_vu
          · exact False.elim (hz rfl)
          · exact h_vw
        have h_wv : G.Adj w v := (tournament_adj_or hT hvw).resolve_left hnot_vw
        have hnot_wu : ¬ G.Adj w u := by
          intro h_wu
          refine hnosrc ⟨w, fun z hz => ?_⟩
          rcases huniv3 z with rfl | rfl | rfl
          · exact h_wu
          · exact h_wv
          · exact False.elim (hz rfl)
        have h_uw : G.Adj u w := (tournament_adj_or hT huw).resolve_right hnot_wu
        exact three_cycle_cover_case G col h_vu h_uw h_wv
          (fun z => by rcases huniv3 z with h | h | h <;> tauto)

private lemma one_arc_color_king {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (col : V → V → Fin 3) (hT : IsTournament G)
    (hmono : ∃ k₀ : Fin 3, ∀ a b : V, G.Adj a b → col a b = k₀) :
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w) := by
  have : DecidableEq V := Classical.decEq V
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  rcases hmono with ⟨k₀, hk₀⟩
  let outSet : V → Finset V := fun x => Finset.univ.filter (fun z : V => G.Adj x z)
  obtain ⟨v, _, hv_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun x : V => (outSet x).card)
      Finset.univ_nonempty
  refine Or.inr ⟨v, fun w hw => ⟨k₀, ?_⟩⟩
  by_cases hvw : G.Adj v w
  · exact Relation.TransGen.single ⟨hvw, hk₀ v w hvw⟩
  · have hwv : G.Adj w v := (tournament_adj_or hT hw).resolve_right hvw
    have hex_u : ∃ u : V, G.Adj v u ∧ G.Adj u w := by
      by_contra hno_u
      have hv_not : v ∉ outSet v :=
        fun hv_in => hT.1 v (Finset.mem_filter.mp hv_in).2
      have hsub : insert v (outSet v) ⊆ outSet w := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzv
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hwv⟩
        · have hvu : G.Adj v z := (Finset.mem_filter.mp hzv).2
          have hwz_ne : w ≠ z := fun heq => hvw (heq ▸ hvu)
          have hnot_zw : ¬ G.Adj z w := fun hzw => hno_u ⟨z, hvu, hzw⟩
          have hwz : G.Adj w z := (tournament_adj_or hT hwz_ne).resolve_right hnot_zw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hwz⟩
      have hcard_le := (Finset.card_le_card hsub).trans (hv_max w (Finset.mem_univ w))
      rw [Finset.card_insert_of_notMem hv_not] at hcard_le
      omega
    rcases hex_u with ⟨u, hvu, huw⟩
    exact Relation.TransGen.tail
      (Relation.TransGen.single ⟨hvu, hk₀ v u hvu⟩)
      ⟨huw, hk₀ u w huw⟩

/-- Sands–Sauer–Woodrow (1982, Theorem 1): every tournament on `4 ≤ |V|` vertices without a dominating source whose arcs omit at least one of the `3` colors has a monochromatic king (or rainbow triangle). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    4 ≤ Fintype.card V → IsTournament G →
    (¬ ∃ v : V, ∀ w : V, w ≠ v → G.Adj v w) →
    (¬ ∃ k₀ : Fin 3, ∀ a b : V, G.Adj a b → col a b = k₀) →
    (∃ c₀ : Fin 3, ∀ a b : V, G.Adj a b → col a b ≠ c₀) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w)

/-- Sands–Sauer–Woodrow rainbow-triangle vs monochromatic-king problem for genuinely `3`-arc-colored source-free tournaments on `4 ≤ |V|` vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    4 ≤ Fintype.card V → IsTournament G →
    (¬ ∃ v : V, ∀ w : V, w ≠ v → G.Adj v w) →
    (∀ c : Fin 3, ∃ a b : V, G.Adj a b ∧ col a b = c) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) ∨
    (∃ v : V, ∀ w : V, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w)

theorem main : H1 → H2 → OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2.H2 := by
  intro h1 h2 V _ _ G col hT _
  by_cases hsrc : ∃ v : V, ∀ w : V, w ≠ v → G.Adj v w
  · exact source_case G col hsrc
  · by_cases hcard3 : Fintype.card V ≤ 3
    · exact small_card_case G col hT hsrc hcard3
    · by_cases hmono_arc : ∃ k₀ : Fin 3, ∀ a b : V, G.Adj a b → col a b = k₀
      · exact one_arc_color_king G col hT hmono_arc
      · by_cases homit : ∃ c₀ : Fin 3, ∀ a b : V, G.Adj a b → col a b ≠ c₀
        · exact h1 V G col (by omega) hT hsrc hmono_arc homit
        · have hall_colors : ∀ c : Fin 3, ∃ a b : V, G.Adj a b ∧ col a b = c := by
            intro c
            by_contra hnone
            exact homit ⟨c, fun a b hab heq => hnone ⟨a, b, hab, heq⟩⟩
          exact h2 V G col (by omega) hT hsrc hall_colors

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1
