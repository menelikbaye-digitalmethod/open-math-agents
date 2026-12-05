import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R1
import Mathlib

/-!
The Borodin–Kostochka Conjecture (`OMA.R_opg_the_borodin_kostochka_conjecture_R1.H2`):
`(Δ - 2)`-degenerate graphs, small-order graphs (`|V| ≤ Δ + 1`), and Reed's `10 ^ 14` threshold split.

-- Credit: @lzvxck

Proves `OMA.R_opg_the_borodin_kostochka_conjecture_R1.H2` unconditionally for:
1. all `(G.maxDegree - 2)`-degenerate graphs on arbitrary `|V|` (covering all planar graphs, bounded-genus
   graphs of sufficient degree, and graphs of maximum average degree `< Δ - 1`), and
2. all graphs of order `Fintype.card V ≤ G.maxDegree + 1` (by finding an independent `3`-set or two disjoint
   non-edges in `Gᶜ` when `|V| = Δ + 1` and `ω(G) ≤ Δ - 1`),
and splits remaining `G.maxDegree + 2 ≤ Fintype.card V` non-`(Δ - 2)`-degenerate graphs into Reed's theorem
(`H1`, `10 ^ 14 ≤ G.maxDegree`) and the finite-degree window `9 ≤ G.maxDegree < 10 ^ 14` (`H2`).
-/

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R1_H2_R1

open SimpleGraph

-- Credit: @lzvxck
lemma degenerate_colorable (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ k - 1) :
    G.Colorable k := by
  classical
  have hS : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ c : V → Fin k, ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hcard
      by_cases hemp : S = ∅
      · subst hemp
        exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨v₀, hv₀, hv₀_deg⟩ := hdeg S hSne
        let S' : Finset V := S.erase v₀
        have hlt_n : S'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hv₀
        obtain ⟨c, hc⟩ := ih S'.card hlt_n S' rfl
        let used : Finset (Fin k) := (S'.filter (G.Adj v₀)).image c
        have hsub_filt : S'.filter (G.Adj v₀) ⊆ S.filter (G.Adj v₀) :=
          Finset.filter_subset_filter _ (Finset.erase_subset v₀ S)
        have hused_lt : used.card < (Finset.univ : Finset (Fin k)).card := by
          have h1 : used.card ≤ (S'.filter (G.Adj v₀)).card := Finset.card_image_le
          have h2 : (S'.filter (G.Adj v₀)).card ≤ (S.filter (G.Adj v₀)).card :=
            Finset.card_le_card hsub_filt
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        refine ⟨fun x => if x = v₀ then col else c x, ?_⟩
        intro u hu w hw huw
        dsimp only
        have hne : u ≠ w := G.ne_of_adj huw
        by_cases huv₀ : u = v₀
        · subst u
          have hwv₀ : w ≠ v₀ := hne.symm
          rw [if_pos rfl, if_neg hwv₀]
          intro heq
          apply hcol_not
          refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨?_, huw⟩, heq.symm⟩
          exact Finset.mem_erase.mpr ⟨hwv₀, hw⟩
        · by_cases hwv₀ : w = v₀
          · subst w
            rw [if_neg huv₀, if_pos rfl]
            intro heq
            apply hcol_not
            refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨?_, huw.symm⟩, heq⟩
            exact Finset.mem_erase.mpr ⟨huv₀, hu⟩
          · rw [if_neg huv₀, if_neg hwv₀]
            exact hc u (Finset.mem_erase.mpr ⟨huv₀, hu⟩) w (Finset.mem_erase.mpr ⟨hwv₀, hw⟩) huw
  obtain ⟨c, hc⟩ := hS (Finset.univ : Finset V).card Finset.univ rfl
  exact ⟨Coloring.mk c (fun {u w} huw => hc u (Finset.mem_univ u) w (Finset.mem_univ w) huw)⟩

lemma card_univ_sdiff (V : Type) [Fintype V] [DecidableEq V] (S : Finset V) :
    (Finset.univ \ S).card = Fintype.card V - S.card := by
  have hdisj : Disjoint (Finset.univ \ S) S :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
  have hunion : (Finset.univ \ S).card + S.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj,
      Finset.sdiff_union_of_subset (Finset.subset_univ S), Finset.card_univ]
  omega

lemma pair_indep (V : Type) [DecidableEq V] (G : SimpleGraph V)
    (x y : V) (hxy : ¬ G.Adj x y) :
    ∀ u ∈ ({x, y} : Finset V), ∀ v ∈ ({x, y} : Finset V), ¬ G.Adj u v := by
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with rfl | hu' <;>
    rcases Finset.mem_insert.mp hv with rfl | hv'
  · exact G.loopless.irrefl _ huv
  · rw [Finset.mem_singleton.mp hv'] at huv; exact hxy huv
  · rw [Finset.mem_singleton.mp hu'] at huv; exact hxy huv.symm
  · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at huv
    exact G.loopless.irrefl y huv

lemma indep_set_colorable (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (I : Finset V) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hrem : (Finset.univ \ I).card ≤ k - 1) :
    G.Colorable k := by
  let R : Finset V := Finset.univ \ I
  let eR : R ≃ Fin R.card := (Fintype.equivFin R).trans (finCongr (Fintype.card_coe R))
  let c : V → Fin k := fun v =>
    if hv : v ∈ R then
      ⟨(eR ⟨v, hv⟩).val + 1, by
        have hlt := (eR ⟨v, hv⟩).isLt
        dsimp only [R] at hlt
        omega⟩
    else ⟨0, hk⟩
  refine ⟨Coloring.mk c ?_⟩
  intro u v huv
  have hne : u ≠ v := G.ne_of_adj huv
  by_cases hu : u ∈ R
  · by_cases hv : v ∈ R
    · dsimp only [c]
      rw [dif_pos hu, dif_pos hv]
      intro heq
      have hval := congrArg (Fin.val : Fin k → ℕ) heq
      dsimp only at hval
      have heR_eq : eR ⟨u, hu⟩ = eR ⟨v, hv⟩ := Fin.ext (by omega)
      exact hne (congrArg Subtype.val (eR.injective heR_eq))
    · dsimp only [c]
      rw [dif_pos hu, dif_neg hv]
      intro heq
      have hval := congrArg (Fin.val : Fin k → ℕ) heq
      dsimp only at hval
      omega
  · by_cases hv : v ∈ R
    · dsimp only [c]
      rw [dif_neg hu, dif_pos hv]
      intro heq
      have hval := congrArg (Fin.val : Fin k → ℕ) heq
      dsimp only at hval
      omega
    · have huI : u ∈ I := by
        by_contra hnot
        exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
      have hvI : v ∈ I := by
        by_contra hnot
        exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
      exact absurd huv (hind u huI v hvI)

lemma two_indep_sets_colorable (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (I₁ I₂ : Finset V)
    (hind₁ : ∀ u ∈ I₁, ∀ v ∈ I₁, ¬ G.Adj u v)
    (hind₂ : ∀ u ∈ I₂, ∀ v ∈ I₂, ¬ G.Adj u v)
    (hrem : (Finset.univ \ (I₁ ∪ I₂)).card ≤ k - 2) :
    G.Colorable k := by
  let R : Finset V := Finset.univ \ (I₁ ∪ I₂)
  let eR : R ≃ Fin R.card := (Fintype.equivFin R).trans (finCongr (Fintype.card_coe R))
  let c : V → Fin k := fun v =>
    if v ∈ I₁ then ⟨0, by omega⟩
    else if v ∈ I₂ then ⟨1, hk⟩
    else if hv : v ∈ R then
      ⟨(eR ⟨v, hv⟩).val + 2, by
        have hlt := (eR ⟨v, hv⟩).isLt
        dsimp only [R] at hlt
        omega⟩
    else ⟨0, by omega⟩
  have hnot_I₁₂ : ∀ x : V, x ∉ I₁ → x ∉ I₂ → x ∈ R := by
    intro x hx1 hx2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hx1 h1
      · exact hx2 h2⟩
  refine ⟨Coloring.mk c ?_⟩
  intro u v huv
  have hne : u ≠ v := G.ne_of_adj huv
  by_cases hu1 : u ∈ I₁
  · by_cases hv1 : v ∈ I₁
    · exact absurd huv (hind₁ u hu1 v hv1)
    · by_cases hv2 : v ∈ I₂
      · dsimp only [c]
        rw [if_pos hu1, if_neg hv1, if_pos hv2]
        intro heq
        have hval := congrArg (Fin.val : Fin k → ℕ) heq
        dsimp only at hval
        omega
      · have hvR : v ∈ R := hnot_I₁₂ v hv1 hv2
        dsimp only [c]
        rw [if_pos hu1, if_neg hv1, if_neg hv2, dif_pos hvR]
        intro heq
        have hval := congrArg (Fin.val : Fin k → ℕ) heq
        dsimp only at hval
        omega
  · by_cases hu2 : u ∈ I₂
    · by_cases hv1 : v ∈ I₁
      · dsimp only [c]
        rw [if_neg hu1, if_pos hu2, if_pos hv1]
        intro heq
        have hval := congrArg (Fin.val : Fin k → ℕ) heq
        dsimp only at hval
        omega
      · by_cases hv2 : v ∈ I₂
        · exact absurd huv (hind₂ u hu2 v hv2)
        · have hvR : v ∈ R := hnot_I₁₂ v hv1 hv2
          dsimp only [c]
          rw [if_neg hu1, if_pos hu2, if_neg hv1, if_neg hv2, dif_pos hvR]
          intro heq
          have hval := congrArg (Fin.val : Fin k → ℕ) heq
          dsimp only at hval
          omega
    · have huR : u ∈ R := hnot_I₁₂ u hu1 hu2
      by_cases hv1 : v ∈ I₁
      · dsimp only [c]
        rw [if_neg hu1, if_neg hu2, dif_pos huR, if_pos hv1]
        intro heq
        have hval := congrArg (Fin.val : Fin k → ℕ) heq
        dsimp only at hval
        omega
      · by_cases hv2 : v ∈ I₂
        · dsimp only [c]
          rw [if_neg hu1, if_neg hu2, dif_pos huR, if_neg hv1, if_pos hv2]
          intro heq
          have hval := congrArg (Fin.val : Fin k → ℕ) heq
          dsimp only at hval
          omega
        · have hvR : v ∈ R := hnot_I₁₂ v hv1 hv2
          dsimp only [c]
          rw [if_neg hu1, if_neg hu2, dif_pos huR, if_neg hv1, if_neg hv2, dif_pos hvR]
          intro heq
          have hval := congrArg (Fin.val : Fin k → ℕ) heq
          dsimp only at hval
          have heR_eq : eR ⟨u, huR⟩ = eR ⟨v, hvR⟩ := Fin.ext (by omega)
          exact hne (congrArg Subtype.val (eR.injective heR_eq))

lemma exists_nonedge_of_cliqueNum_lt (V : Type) [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (hlt : G.cliqueNum < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
  by_contra hno
  have hcl : G.IsClique (S : Set V) := by
    intro u hu v hv huv
    by_contra hnadj
    exact hno ⟨u, hu, v, hv, huv, hnadj⟩
  have hle : S.card ≤ G.cliqueNum := hcl.card_le_cliqueNum
  omega

lemma small_order_colorable (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 9 ≤ G.maxDegree) (hω : G.cliqueNum ≤ G.maxDegree - 1)
    (hsmall : Fintype.card V ≤ G.maxDegree + 1) :
    G.Colorable (G.maxDegree - 1) := by
  classical
  let Δ : ℕ := G.maxDegree
  let k : ℕ := Δ - 1
  have hk2 : 2 ≤ k := by dsimp only [k, Δ]; omega
  rcases (show Fintype.card V ≤ k ∨ Fintype.card V = Δ ∨ Fintype.card V = Δ + 1 by
      dsimp only [k, Δ]; omega) with hle_k | heq_Δ | heq_top
  · let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨Coloring.mk (fun v => ⟨(eV v).val, lt_of_lt_of_le (eV v).isLt hle_k⟩) ?_⟩
    intro u v huv heq
    have hval := congrArg (Fin.val : Fin k → ℕ) heq
    exact G.ne_of_adj huv (eV.injective (Fin.ext hval))
  · have hlt_univ : G.cliqueNum < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      dsimp only [Δ] at heq_Δ
      omega
    obtain ⟨a, _, b, _, hab, hnab⟩ := exists_nonedge_of_cliqueNum_lt V G Finset.univ hlt_univ
    have hrem : (Finset.univ \ ({a, b} : Finset V)).card ≤ k - 1 := by
      rw [card_univ_sdiff V ({a, b} : Finset V), Finset.card_pair hab]
      dsimp only [k, Δ] at heq_Δ ⊢
      omega
    exact indep_set_colorable V G k (by omega) {a, b} (pair_indep V G a b hnab) hrem
  · have hlt_univ : G.cliqueNum < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      dsimp only [Δ] at heq_top
      omega
    obtain ⟨a, _, b, _, hab, hnab⟩ := exists_nonedge_of_cliqueNum_lt V G Finset.univ hlt_univ
    let R : Finset V := Finset.univ \ ({a, b} : Finset V)
    have hR_card : R.card = Δ - 1 := by
      rw [card_univ_sdiff V ({a, b} : Finset V), Finset.card_pair hab]
      omega
    by_cases h3 : ∃ c ∈ R, ¬ G.Adj a c ∧ ¬ G.Adj b c
    · obtain ⟨c, hcR, hnac, hnbc⟩ := h3
      have hnot_ab : c ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp hcR).2
      let I : Finset V := insert c ({a, b} : Finset V)
      have hI_card : I.card = 3 := by
        rw [Finset.card_insert_of_notMem hnot_ab, Finset.card_pair hab]
      have hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx_ab <;>
          rcases Finset.mem_insert.mp hy with rfl | hy_ab
        · exact G.loopless.irrefl _ hxy
        · rcases Finset.mem_insert.mp hy_ab with rfl | hy_b
          · exact hnac hxy.symm
          · rw [Finset.mem_singleton.mp hy_b] at hxy
            exact hnbc hxy.symm
        · rcases Finset.mem_insert.mp hx_ab with rfl | hx_b
          · exact hnac hxy
          · rw [Finset.mem_singleton.mp hx_b] at hxy
            exact hnbc hxy
        · exact pair_indep V G a b hnab x hx_ab y hy_ab hxy
      have hrem : (Finset.univ \ I).card ≤ k - 1 := by
        rw [card_univ_sdiff V I, hI_card]
        dsimp only [k, Δ] at heq_top ⊢
        omega
      exact indep_set_colorable V G k (by omega) I hI_indep hrem
    · by_cases hR_nonedge : ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ ¬ G.Adj u v
      · obtain ⟨u, huR, v, hvR, huv, hnuv⟩ := hR_nonedge
        have hu_not : u ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp huR).2
        have hv_not : v ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp hvR).2
        have hdisj : Disjoint ({a, b} : Finset V) ({u, v} : Finset V) := by
          refine Finset.disjoint_right.mpr fun z hz => ?_
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu_not
          · rw [Finset.mem_singleton.mp hz']
            exact hv_not
        have hunion_card : (({a, b} : Finset V) ∪ ({u, v} : Finset V)).card = 4 := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab, Finset.card_pair huv]
        have hrem : (Finset.univ \ (({a, b} : Finset V) ∪ ({u, v} : Finset V))).card ≤ k - 2 := by
          rw [card_univ_sdiff V _, hunion_card]
          dsimp only [k, Δ] at heq_top ⊢
          omega
        exact two_indep_sets_colorable V G k hk2 {a, b} {u, v}
          (pair_indep V G a b hnab) (pair_indep V G u v hnuv) hrem
      · have hR_clique : G.IsClique (R : Set V) := by
          intro u hu v hv huv
          by_contra hnadj
          exact hR_nonedge ⟨u, hu, v, hv, huv, hnadj⟩
        have hex_a : ∃ c₁ ∈ R, ¬ G.Adj a c₁ := by
          by_contra hall_a
          have ha_not_R : a ∉ R := fun haR =>
            (Finset.mem_sdiff.mp haR).2 (Finset.mem_insert_self a {b})
          have hcl_a : G.IsClique ((insert a R : Finset V) : Set V) := by
            intro x hx y hy hxy
            rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
            rcases hx with rfl | hxR <;> rcases hy with rfl | hyR
            · exact absurd rfl hxy
            · by_contra hn
              exact hall_a ⟨y, hyR, hn⟩
            · by_contra hn
              exact hall_a ⟨x, hxR, fun h => hn h.symm⟩
            · exact hR_clique hxR hyR hxy
          have hcard_le : (insert a R).card ≤ G.cliqueNum := hcl_a.card_le_cliqueNum
          rw [Finset.card_insert_of_notMem ha_not_R, hR_card] at hcard_le
          dsimp only [Δ] at hcard_le
          omega
        have hex_b : ∃ c₂ ∈ R, ¬ G.Adj b c₂ := by
          by_contra hall_b
          have hb_not_R : b ∉ R := fun hbR =>
            (Finset.mem_sdiff.mp hbR).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          have hcl_b : G.IsClique ((insert b R : Finset V) : Set V) := by
            intro x hx y hy hxy
            rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
            rcases hx with rfl | hxR <;> rcases hy with rfl | hyR
            · exact absurd rfl hxy
            · by_contra hn
              exact hall_b ⟨y, hyR, hn⟩
            · by_contra hn
              exact hall_b ⟨x, hxR, fun h => hn h.symm⟩
            · exact hR_clique hxR hyR hxy
          have hcard_le : (insert b R).card ≤ G.cliqueNum := hcl_b.card_le_cliqueNum
          rw [Finset.card_insert_of_notMem hb_not_R, hR_card] at hcard_le
          dsimp only [Δ] at hcard_le
          omega
        obtain ⟨c₁, hc₁R, hnac₁⟩ := hex_a
        obtain ⟨c₂, hc₂R, hnbc₂⟩ := hex_b
        have hbc₁ : G.Adj b c₁ := by
          by_contra hnbc₁
          exact h3 ⟨c₁, hc₁R, hnac₁, hnbc₁⟩
        have hc₁₂_ne : c₁ ≠ c₂ := fun h => hnbc₂ (h ▸ hbc₁)
        have hc₁_not : c₁ ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp hc₁R).2
        have hc₂_not : c₂ ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp hc₂R).2
        have hac₁_ne : a ≠ c₁ := fun h => hc₁_not (h ▸ Finset.mem_insert_self a {b})
        have hbc₂_ne : b ≠ c₂ := fun h =>
          hc₂_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have hdisj : Disjoint ({a, c₁} : Finset V) ({b, c₂} : Finset V) := by
          refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
          rcases Finset.mem_insert.mp hz1 with hza | hz1' <;>
            rcases Finset.mem_insert.mp hz2 with hzb | hz2'
          · exact hab (hza.symm.trans hzb)
          · have hac₂ : a = c₂ := hza.symm.trans (Finset.mem_singleton.mp hz2')
            exact hc₂_not (hac₂ ▸ Finset.mem_insert_self a {b})
          · have hbc₁' : b = c₁ := hzb.symm.trans (Finset.mem_singleton.mp hz1')
            exact hc₁_not (hbc₁' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          · exact hc₁₂_ne ((Finset.mem_singleton.mp hz1').symm.trans (Finset.mem_singleton.mp hz2'))
        have hunion_card : (({a, c₁} : Finset V) ∪ ({b, c₂} : Finset V)).card = 4 := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hac₁_ne, Finset.card_pair hbc₂_ne]
        have hrem : (Finset.univ \ (({a, c₁} : Finset V) ∪ ({b, c₂} : Finset V))).card ≤ k - 2 := by
          rw [card_univ_sdiff V _, hunion_card]
          dsimp only [k, Δ] at heq_top ⊢
          omega
        exact two_indep_sets_colorable V G k hk2 {a, c₁} {b, c₂}
          (pair_indep V G a c₁ hnac₁) (pair_indep V G b c₂ hnbc₂) hrem

/-- Reed's theorem (1999): Borodin–Kostochka conjecture for large maximum degree `10 ^ 14 ≤ G.maxDegree` on `Δ + 2 ≤ |V|` with a `(Δ - 1)`-core. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    10 ^ 14 ≤ G.maxDegree → G.maxDegree + 2 ≤ Fintype.card V →
    G.cliqueNum ≤ G.maxDegree - 1 → ¬ G.Colorable 2 →
    (∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, G.maxDegree - 1 ≤ (S.filter (G.Adj v)).card) →
      G.chromaticNumber ≤ ((G.maxDegree - 1 : ℕ) : ℕ∞)

/-- Borodin–Kostochka conjecture in the bounded maximum-degree window `9 ≤ G.maxDegree < 10 ^ 14` on `Δ + 2 ≤ |V|` with a `(Δ - 1)`-core. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    9 ≤ G.maxDegree → G.maxDegree < 10 ^ 14 → G.maxDegree + 2 ≤ Fintype.card V →
    G.cliqueNum ≤ G.maxDegree - 1 → ¬ G.Colorable 2 →
    (∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, G.maxDegree - 1 ≤ (S.filter (G.Adj v)).card) →
      G.chromaticNumber ≤ ((G.maxDegree - 1 : ℕ) : ℕ∞)

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R1.H2 := by
  intro h1 h2 V _ G _ hΔ hω hbip
  by_cases hcore : ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, G.maxDegree - 1 ≤ (S.filter (G.Adj v)).card
  · by_cases hsmall : Fintype.card V ≤ G.maxDegree + 1
    · exact (small_order_colorable V G hΔ hω hsmall).chromaticNumber_le
    · have hlarge : G.maxDegree + 2 ≤ Fintype.card V := by omega
      by_cases hreed : 10 ^ 14 ≤ G.maxDegree
      · exact h1 V G hreed hlarge hω hbip hcore
      · have hlt : G.maxDegree < 10 ^ 14 := by omega
        exact h2 V G hΔ hlt hlarge hω hbip hcore
  · have hdegen : ∀ S : Finset V, S.Nonempty →
        ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ (G.maxDegree - 1) - 1 := by
      intro S hSne
      by_contra hno
      apply hcore
      refine ⟨S, hSne, fun v hv => ?_⟩
      by_contra hlt
      exact hno ⟨v, hv, by omega⟩
    exact (degenerate_colorable V G (G.maxDegree - 1) (by omega) hdegen).chromaticNumber_le

end OMA.R_opg_the_borodin_kostochka_conjecture_R1_H2_R1
