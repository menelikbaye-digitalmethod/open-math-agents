import OMAReductions.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1
import Mathlib

/-!
Gyárfás's `χ`-boundedness conjecture (`OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1.H2`):
all stars `K_{1, s}` via Erdős–Szekeres Ramsey bound and radius-`2` double-stars vs higher-diameter split.

-- Credit: @Dugongue

Proves `OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1.H2` unconditionally for the infinite
family of all stars (`∃ c : W, ∀ w : W, w ≠ c → T.Adj c w`, `5 ≤ |W|`) via the finite Erdős–Szekeres Ramsey
bound `(s + ω).choose s` on vertex neighborhoods and greedy bounded-degree coloring, and splits remaining
non-star trees into double-stars / diameter-`3` trees (`H1`, Kierstead–Penrice) and diameter `≥ 4` trees (`H2`).
-/

namespace OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1

private lemma star_leaves_not_adj {W : Type} (T : SimpleGraph W) (hT : T.IsTree)
    {c : W} (hc : ∀ w : W, w ≠ c → T.Adj c w) {u v : W} (hu : u ≠ c) (hv : v ≠ c) :
    ¬ T.Adj u v := by
  intro huv
  have huv_ne : u ≠ v := huv.ne
  have h1 : T.Adj c u := hc u hu
  have h3 : T.Adj v c := (hc v hv).symm
  have hcyc : (SimpleGraph.Walk.cons h1
      (SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons h3 .nil))).IsCycle := by
    simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def,
      hu.symm, hv.symm, huv_ne, hu, hv]
  exact hT.isAcyclic _ hcyc

private lemma ramsey_finset_card_lt {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (s ω : ℕ) (A : Finset V),
      (¬ ∃ I : Finset V, I ⊆ A ∧ I.card = s ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      (¬ ∃ K : Finset V, K ⊆ A ∧ K.card = ω ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) →
      A.card < (s + ω).choose s := by
  intro s
  induction s with
  | zero =>
      intro ω A hno_indep _
      exact False.elim (hno_indep ⟨∅, Finset.empty_subset A, Finset.card_empty,
        fun u hu => by simp at hu⟩)
  | succ s ih_s =>
      intro ω
      induction ω with
      | zero =>
          intro A _ hno_clique
          exact False.elim (hno_clique ⟨∅, Finset.empty_subset A, Finset.card_empty,
            fun u hu => by simp at hu⟩)
      | succ ω ih_ω =>
          intro A hno_indep hno_clique
          by_contra hnot_lt
          have hge : (s + 1 + (ω + 1)).choose (s + 1) ≤ A.card := Nat.le_of_not_lt hnot_lt
          have hchoose_pos : 0 < (s + 1 + (ω + 1)).choose (s + 1) :=
            Nat.choose_pos (by omega)
          obtain ⟨x, hxA⟩ := Finset.card_pos.mp (lt_of_lt_of_le hchoose_pos hge)
          let B : Finset V := A.erase x
          have hxB : x ∉ B := Finset.notMem_erase x A
          have hB_sub : B ⊆ A := Finset.erase_subset x A
          have hB_card : B.card = A.card - 1 := Finset.card_erase_of_mem hxA
          let N₁ : Finset V := B.filter (fun y : V => G.Adj x y)
          let N₂ : Finset V := B.filter (fun y : V => ¬ G.Adj x y)
          have hN₁_sub : N₁ ⊆ A := (Finset.filter_subset _ B).trans hB_sub
          have hN₂_sub : N₂ ⊆ A := (Finset.filter_subset _ B).trans hB_sub
          have hdisj : Disjoint N₁ N₂ := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            exact (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hy1).2
          have hunion : N₁ ∪ N₂ = B := by
            ext y
            simp only [N₁, N₂, Finset.mem_union, Finset.mem_filter]
            by_cases hadj : G.Adj x y <;> tauto
          have hpart : N₁.card + N₂.card = B.card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hN₁_lt : N₁.card < (s + 1 + ω).choose (s + 1) := by
            refine ih_ω N₁ ?_ ?_
            · rintro ⟨I, hI_sub, hI_card, hI_ind⟩
              exact hno_indep ⟨I, hI_sub.trans hN₁_sub, hI_card, hI_ind⟩
            · rintro ⟨K, hK_sub, hK_card, hK_cl⟩
              have hxK : x ∉ K := fun hx => hxB ((Finset.filter_subset _ B) (hK_sub hx))
              refine hno_clique ⟨insert x K, ?_, ?_, ?_⟩
              · intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hyK
                · exact hxA
                · exact hN₁_sub (hK_sub hyK)
              · rw [Finset.card_insert_of_notMem hxK, hK_card]
              · intro u hu v hv huv
                rcases Finset.mem_insert.mp hu with rfl | huK <;>
                  rcases Finset.mem_insert.mp hv with rfl | hvK
                · exact False.elim (huv rfl)
                · exact (Finset.mem_filter.mp (hK_sub hvK)).2
                · exact ((Finset.mem_filter.mp (hK_sub huK)).2).symm
                · exact hK_cl u huK v hvK huv
          have hN₂_lt : N₂.card < (s + (ω + 1)).choose s := by
            refine ih_s (ω + 1) N₂ ?_ ?_
            · rintro ⟨I, hI_sub, hI_card, hI_ind⟩
              have hxI : x ∉ I := fun hx => hxB ((Finset.filter_subset _ B) (hI_sub hx))
              refine hno_indep ⟨insert x I, ?_, ?_, ?_⟩
              · intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hyI
                · exact hxA
                · exact hN₂_sub (hI_sub hyI)
              · rw [Finset.card_insert_of_notMem hxI, hI_card]
              · intro u hu v hv
                rcases Finset.mem_insert.mp hu with rfl | huI <;>
                  rcases Finset.mem_insert.mp hv with rfl | hvI
                · exact G.loopless.irrefl _
                · exact (Finset.mem_filter.mp (hI_sub hvI)).2
                · exact fun hadj => (Finset.mem_filter.mp (hI_sub huI)).2 hadj.symm
                · exact hI_ind u huI v hvI
            · rintro ⟨K, hK_sub, hK_card, hK_cl⟩
              exact hno_clique ⟨K, hK_sub.trans hN₂_sub, hK_card, hK_cl⟩
          have hchoose_eq :
              (s + 1 + (ω + 1)).choose (s + 1) =
                (s + (ω + 1)).choose s + (s + 1 + ω).choose (s + 1) := by
            have heq1 : s + 1 + (ω + 1) = (s + 1 + ω) + 1 := by omega
            have heq2 : s + (ω + 1) = s + 1 + ω := by omega
            rw [heq1, heq2]
            exact Nat.choose_succ_succ (s + 1 + ω) s
          omega

private lemma greedy_vertex_colorable {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : 0 < D) (A : Finset V)
    (hdeg : ∀ x ∈ A, (A.filter (fun y : V => G.Adj x y)).card < D) :
    ∃ c : V → Fin D, ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → c u ≠ c v := by
  revert hdeg
  refine Finset.induction_on A ?_ ?_
  · intro _
    exact ⟨fun _ => ⟨0, hD⟩, fun u hu => by simp at hu⟩
  · intro x₀ B hx₀ ih hdeg
    have hdegB : ∀ x ∈ B, (B.filter (fun y : V => G.Adj x y)).card < D := by
      intro x hxB
      have hsub : B.filter (fun y : V => G.Adj x y) ⊆
          (insert x₀ B).filter (fun y : V => G.Adj x y) :=
        Finset.filter_subset_filter _ (Finset.subset_insert x₀ B)
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (hdeg x (Finset.mem_insert_of_mem hxB))
    obtain ⟨c, hc⟩ := ih hdegB
    let N : Finset V := B.filter (fun y : V => G.Adj x₀ y)
    have hN_sub : N ⊆ (insert x₀ B).filter (fun y : V => G.Adj x₀ y) :=
      Finset.filter_subset_filter _ (Finset.subset_insert x₀ B)
    have hN_lt : N.card < D :=
      lt_of_le_of_lt (Finset.card_le_card hN_sub) (hdeg x₀ (Finset.mem_insert_self x₀ B))
    let U : Finset (Fin D) := N.image c
    have hU_lt : U.card < (Finset.univ : Finset (Fin D)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le hN_lt
    have hex_col : ∃ col₀ : Fin D, col₀ ∉ U := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin D)) ⊆ U := fun z _ => hall z
      exact (not_le_of_gt hU_lt) (Finset.card_le_card hsub)
    rcases hex_col with ⟨col₀, hcol₀⟩
    refine ⟨fun v : V => if v = x₀ then col₀ else c v, ?_⟩
    intro u hu v hv huv
    dsimp only
    rcases Finset.mem_insert.mp hu with rfl | huB <;>
      rcases Finset.mem_insert.mp hv with rfl | hvB
    · exact False.elim (G.loopless.irrefl _ huv)
    · have hv_ne : v ≠ u := fun h => hx₀ (h ▸ hvB)
      rw [if_pos rfl, if_neg hv_ne]
      have hvU : c v ∈ U := Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hvB, huv⟩)
      intro heq
      rw [heq] at hcol₀
      exact hcol₀ hvU
    · have hu_ne : u ≠ v := fun h => hx₀ (h ▸ huB)
      rw [if_neg hu_ne, if_pos rfl]
      have huU : c u ∈ U := Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨huB, huv.symm⟩)
      intro heq
      rw [← heq] at hcol₀
      exact hcol₀ huU
    · have hu_ne : u ≠ x₀ := fun h => hx₀ (h ▸ huB)
      have hv_ne : v ≠ x₀ := fun h => hx₀ (h ▸ hvB)
      rw [if_neg hu_ne, if_neg hv_ne]
      exact hc u huB v hvB huv

private lemma star_case {W : Type} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (hstar : ∃ c : W, ∀ w : W, w ≠ c → T.Adj c w) :
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := by
  let s : ℕ := Fintype.card W - 1
  refine ⟨fun ω : ℕ => (s + ω).choose s, fun V _ G hfree => ?_⟩
  have : DecidableEq W := Classical.decEq W
  have : DecidableEq V := Classical.decEq V
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  rcases hstar with ⟨c, hc⟩
  let LW : Finset W := (Finset.univ : Finset W).erase c
  have hLW_card : LW.card = s := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
  have hD_pos : 0 < (s + G.cliqueNum).choose s := Nat.choose_pos (Nat.le_add_right s G.cliqueNum)
  have hdeg : ∀ x ∈ (Finset.univ : Finset V),
      ((Finset.univ : Finset V).filter (fun y : V => G.Adj x y)).card <
        (s + G.cliqueNum).choose s := by
    intro x _
    let Nx : Finset V := (Finset.univ : Finset V).filter (fun y : V => G.Adj x y)
    refine ramsey_finset_card_lt G s G.cliqueNum Nx ?_ ?_
    · rintro ⟨I, hI_sub, hI_card, hI_ind⟩
      apply hfree
      let e1 : ↥LW ≃ Fin (Fintype.card ↥LW) := Fintype.equivFin ↥LW
      let e2 : Fin (Fintype.card ↥I) ≃ ↥I := (Fintype.equivFin ↥I).symm
      have hcard_le : Fintype.card ↥LW ≤ Fintype.card ↥I := by
        rw [Fintype.card_coe, Fintype.card_coe, hLW_card, hI_card]
      let ψ : ↥LW → ↥I := fun w => e2 ⟨(e1 w).1, lt_of_lt_of_le (e1 w).2 hcard_le⟩
      have hψ_inj : Function.Injective ψ := by
        intro w1 w2 hw
        have hw' : (⟨(e1 w1).1, lt_of_lt_of_le (e1 w1).2 hcard_le⟩ : Fin (Fintype.card ↥I)) =
            ⟨(e1 w2).1, lt_of_lt_of_le (e1 w2).2 hcard_le⟩ := e2.injective hw
        have hval : (e1 w1).1 = (e1 w2).1 :=
          congrArg (fun z : Fin (Fintype.card ↥I) => z.1) hw'
        exact e1.injective (Fin.ext hval)
      let φ : W → V := fun w =>
        if hwc : w = c then x
        else (ψ ⟨w, Finset.mem_erase.mpr ⟨hwc, Finset.mem_univ w⟩⟩).1
      have hφ_adj_x : ∀ (w : W) (hw : w ≠ c), G.Adj x (φ w) := by
        intro w hw
        dsimp only [φ]
        rw [dif_neg hw]
        exact (Finset.mem_filter.mp
          (hI_sub (ψ ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩).2)).2
      have hφ_mem_I : ∀ (w : W) (hw : w ≠ c), φ w ∈ I := by
        intro w hw
        dsimp only [φ]
        rw [dif_neg hw]
        exact (ψ ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩).2
      refine ⟨⟨φ, ?_⟩, ?_⟩
      · intro a b hab
        by_cases ha : a = c <;> by_cases hb : b = c
        · exact ha.trans hb.symm
        · have hadj : G.Adj x (φ b) := hφ_adj_x b hb
          have hφa : φ a = x := by dsimp only [φ]; rw [dif_pos ha]
          rw [← hab, hφa] at hadj
          exact False.elim (G.loopless.irrefl x hadj)
        · have hadj : G.Adj x (φ a) := hφ_adj_x a ha
          have hφb : φ b = x := by dsimp only [φ]; rw [dif_pos hb]
          rw [hab, hφb] at hadj
          exact False.elim (G.loopless.irrefl x hadj)
        · dsimp only [φ] at hab
          rw [dif_neg ha, dif_neg hb] at hab
          have hsub : ψ ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩ =
              ψ ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩ := Subtype.ext hab
          exact congrArg Subtype.val (hψ_inj hsub)
      · intro a b
        change G.Adj (φ a) (φ b) ↔ T.Adj a b
        by_cases ha : a = c <;> by_cases hb : b = c
        · subst ha hb
          exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
        · subst ha
          have hφa : φ a = x := by dsimp only [φ]; rw [dif_pos rfl]
          rw [hφa]
          exact iff_of_true (hφ_adj_x b hb) (hc b hb)
        · subst hb
          have hφb : φ b = x := by dsimp only [φ]; rw [dif_pos rfl]
          rw [hφb]
          exact iff_of_true (hφ_adj_x a ha).symm (hc a ha).symm
        · exact iff_of_false
            (hI_ind (φ a) (hφ_mem_I a ha) (φ b) (hφ_mem_I b hb))
            (star_leaves_not_adj T hT hc ha hb)
    · rintro ⟨K, hK_sub, hK_card, hK_cl⟩
      have hxK : x ∉ K := by
        intro hx
        exact G.loopless.irrefl x (Finset.mem_filter.mp (hK_sub hx)).2
      let K' : Finset V := insert x K
      have hK'_cl : G.IsClique (K' : Set V) := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huK <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvK
        · exact False.elim (huv rfl)
        · exact (Finset.mem_filter.mp (hK_sub hvK)).2
        · exact ((Finset.mem_filter.mp (hK_sub huK)).2).symm
        · exact hK_cl u huK v hvK huv
      have hle : K'.card ≤ G.cliqueNum := hK'_cl.card_le_cliqueNum
      have hK'_card : K'.card = G.cliqueNum + 1 := by
        rw [Finset.card_insert_of_notMem hxK, hK_card]
      omega
  obtain ⟨col, hcol⟩ := greedy_vertex_colorable G hD_pos Finset.univ hdeg
  have hcolorable : G.Colorable ((s + G.cliqueNum).choose s) :=
    ⟨SimpleGraph.Coloring.mk col (fun {u v} huv => hcol u (Finset.mem_univ u) v (Finset.mem_univ v) huv)⟩
  exact hcolorable.chromaticNumber_le

/-- Kierstead–Penrice theorem: Gyárfás's `χ`-boundedness conjecture for non-star double-star trees (`5 ≤ |W|`, dominated by an adjacent pair). -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W), T.IsTree → 5 ≤ Fintype.card W →
    ¬ (∃ c : W, ∀ w : W, w ≠ c → T.Adj c w) →
    (∃ a b : W, T.Adj a b ∧ ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w) →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

/-- Gyárfás's `χ`-boundedness conjecture for trees of diameter at least `4` (`5 ≤ |W|`, neither stars nor double-stars). -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W), T.IsTree → 5 ≤ Fintype.card W →
    ¬ (∃ c : W, ∀ w : W, w ≠ c → T.Adj c w) →
    ¬ (∃ a b : W, T.Adj a b ∧ ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w) →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

theorem main : H1 → H2 → OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1.H2 := by
  intro h1 h2 W _ T hT hcard
  by_cases hstar : ∃ c : W, ∀ w : W, w ≠ c → T.Adj c w
  · exact star_case T hT hstar
  · by_cases hds : ∃ a b : W, T.Adj a b ∧ ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w
    · exact h1 W T hT hcard hstar hds
    · exact h2 W T hT hcard hstar hds

end OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1
