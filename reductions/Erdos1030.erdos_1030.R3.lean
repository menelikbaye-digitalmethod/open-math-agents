import FormalConjectures.ErdosProblems.«1030»
import Mathlib

-- Reduction Erdos1030.erdos_1030.R3 of Erdős Problem 1030
-- Credit: @Saschadss

/-!
# Bounded-variation convergence and asymmetric vertex-deletion (alteration) reduction for Erdős Problem 1030

Reduces `Erdos1030.erdos_1030` (existence of `c > 0` and `L > 1 + c` such that
`R(k + 1, k) / R(k, k) → L`) to two genuinely independent milestones:

* `H1` (Bounded variation / summable oscillations of consecutive Ramsey ratios):
  `Summable (fun k => |R(k + 2, k + 1) / R(k + 1, k + 1) - R(k + 1, k) / R(k, k)|)`.
* `H2` (Asymmetric off-diagonal vertex-deletion graphs): there exists `δ > 0` such that
  eventually for all `k`, setting `n = ⌊(1 + δ) * R(k, k)⌋₊`, there is a graph `G` on `2 * n`
  vertices whose total number of red `(k + 1)`-cliques plus blue `k`-cliques is at most `n`.

Inside `main`, we prove completely in Lean 4:
1. Telescoping bounded-variation completeness (`tendsto_of_summable_sub`): any real sequence
   with summable consecutive differences `∑' k, |f (k + 1) - f k| < ∞` is Cauchy and converges.
2. Asymmetric off-diagonal Vertex-Deletion (Alteration) Theorem
   (`exists_offdiag_cliqueFree_of_bad_cliques`): deleting one vertex from each red `(k + 1)`-clique
   and each blue `k`-clique in a graph on `M` vertices with at most `B` bad cliques yields an
   induced subgraph on `M - B` vertices avoiding both red `K_{k+1}` and blue `K_k`.
3. Off-diagonal Erdős–Szekeres finiteness (`forcesClique_choose_offdiag`) and exact lower bound
   `lt_classicalRamsey_of_cliqueFree`, plus `k ≤ R(k, k)` for `k ≥ 1`.
4. Combining (1)–(3) yields convergence `R(k + 1, k) / R(k, k) → L ≥ 1 + δ > 1 + δ / 2`.
-/

namespace OMA.R_Erdos1030_erdos_1030_R3

open Filter Finset SimpleGraph
open scoped Topology Classical BigOperators

/-- Summability of consecutive oscillations of the ratio `R(k + 1, k) / R(k, k)`. -/
def H1 : Prop :=
  Summable (fun k : ℕ =>
    |(SimpleGraph.classicalRamsey (k + 2) (k + 1) : ℝ) /
        (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) -
      (SimpleGraph.classicalRamsey (k + 1) k : ℝ) /
        (SimpleGraph.classicalRamsey k k : ℝ)|)

/-- Asymmetric off-diagonal alteration graphs: there exists `δ > 0` such that eventually for all `k`,
letting `n = ⌊(1 + δ) * R(k, k)⌋₊`, there is a graph `G` on `2 * n` vertices whose red `(k + 1)`-cliques
and blue `k`-cliques total at most `n`. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
    let n : ℕ := ⌊(1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ)⌋₊
    ∃ G : SimpleGraph (Fin (2 * n)),
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard (k + 1)).filter
        (fun S : Finset (Fin (2 * n)) => G.IsClique (S : Set (Fin (2 * n))))).card +
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard k).filter
        (fun S : Finset (Fin (2 * n)) => Gᶜ.IsClique (S : Set (Fin (2 * n))))).card ≤ n

lemma abs_sub_le_sum_Ico (f : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    |f m - f k| ≤ ∑ j ∈ Finset.Ico k m, |f (j + 1) - f j| := by
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      have htri : |f (m + 1) - f k| ≤ |f (m + 1) - f m| + |f m - f k| := by
        have hEq : f (m + 1) - f k = (f (m + 1) - f m) + (f m - f k) := by ring
        rw [hEq]
        exact abs_add_le _ _
      have hsum : ∑ j ∈ Finset.Ico k (m + 1), |f (j + 1) - f j| =
          (∑ j ∈ Finset.Ico k m, |f (j + 1) - f j|) + |f (m + 1) - f m| :=
        Finset.sum_Ico_succ_top hkm' (fun j => |f (j + 1) - f j|)
      have hih := ih hkm'
      linarith

lemma tendsto_of_summable_sub {f : ℕ → ℝ}
    (hs : Summable (fun k : ℕ => |f (k + 1) - f k|)) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hlim := hs.tendsto_sum_tsum_nat
  have htsum := Metric.tendsto_atTop.mp hlim (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := htsum
  refine ⟨K, fun k hk m hm => ?_⟩
  rw [Real.dist_eq]
  have hbound : ∀ {a b : ℕ}, K ≤ a → a ≤ b → |f b - f a| < ε := by
    intro a b ha hab
    have htri := abs_sub_le_sum_Ico f hab
    have hico : ∑ j ∈ Finset.Ico a b, |f (j + 1) - f j| =
        (∑ j ∈ Finset.range b, |f (j + 1) - f j|) - ∑ j ∈ Finset.range a, |f (j + 1) - f j| :=
      Finset.sum_Ico_eq_sub (fun j => |f (j + 1) - f j|) hab
    have ha_close := hK a ha
    have hb_close := hK b (le_trans ha hab)
    rw [Real.dist_eq, abs_lt] at ha_close hb_close
    linarith
  rcases le_total k m with hkm | hmk
  · rw [abs_sub_comm]
    exact hbound hk hkm
  · exact hbound hm hmk

lemma exists_hitting_set {α : Type*} (bad : Finset (Finset α))
    (hne : ∀ S ∈ bad, S.Nonempty) :
    ∃ hit : Finset α, hit.card ≤ bad.card ∧ ∀ S ∈ bad, ∃ v ∈ hit, v ∈ S := by
  induction bad using Finset.induction_on with
  | empty => exact ⟨∅, le_rfl, by simp⟩
  | @insert S bad hS ih =>
    obtain ⟨hit, hcard, hhit⟩ := ih (fun T hT => hne T (Finset.mem_insert_of_mem hT))
    obtain ⟨v, hv⟩ := hne S (Finset.mem_insert_self S bad)
    refine ⟨insert v hit, ?_, ?_⟩
    · calc
        (insert v hit).card ≤ hit.card + 1 := Finset.card_insert_le v hit
        _ ≤ bad.card + 1 := Nat.add_le_add_right hcard 1
        _ = (insert S bad).card := (Finset.card_insert_of_notMem hS).symm
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hTbad
      · exact ⟨v, Finset.mem_insert_self v hit, hv⟩
      · obtain ⟨w, hw_hit, hw_T⟩ := hhit T hTbad
        exact ⟨w, Finset.mem_insert_of_mem hw_hit, hw_T⟩

lemma exists_offdiag_cliqueFree_of_bad_cliques {M k l B : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (G : SimpleGraph (Fin M))
    (hbad : (((Finset.univ : Finset (Fin M)).powersetCard k).filter
        (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))).card +
      (((Finset.univ : Finset (Fin M)).powersetCard l).filter
        (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))).card ≤ B) :
    ∃ G' : SimpleGraph (Fin (M - B)), G'.CliqueFree k ∧ G'ᶜ.CliqueFree l := by
  let redBad : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard k).filter
      (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))
  let blueBad : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard l).filter
      (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))
  let bad : Finset (Finset (Fin M)) := redBad ∪ blueBad
  have hbad_card : bad.card ≤ B := (Finset.card_union_le redBad blueBad).trans hbad
  have hne : ∀ S ∈ bad, S.Nonempty := by
    intro S hS
    rcases Finset.mem_union.mp hS with hR | hB
    · have hc : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
      exact Finset.card_pos.mp (by omega)
    · have hc : S.card = l := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
      exact Finset.card_pos.mp (by omega)
  obtain ⟨hit, hhit_card, hhit⟩ := exists_hitting_set bad hne
  let keep : Finset (Fin M) := Finset.univ \ hit
  have hkeep_card : M - B ≤ keep.card := by
    have hsdiff : keep.card = M - hit.card := by
      dsimp [keep]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : hit.card ≤ B := hhit_card.trans hbad_card
    omega
  let e : Fin (M - B) ↪ Fin M :=
    (Fin.castLEEmb hkeep_card).trans
      ((keep.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _))
  have he_keep : ∀ x : Fin (M - B), e x ∈ keep := fun x =>
    (keep.equivFin.symm (Fin.castLEEmb hkeep_card x)).property
  let G' : SimpleGraph (Fin (M - B)) := G.comap e
  refine ⟨G', ?_, ?_⟩
  · intro T hT
    let S : Finset (Fin M) := T.image e
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective T e.injective, hT.2]
    have hScl : G.IsClique (S : Set (Fin M)) := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hxy : x ≠ y := fun h => huv (congrArg e h)
      exact hT.1 hx hy hxy
    have hSbad : S ∈ bad :=
      Finset.mem_union_left blueBad
        (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, hScl⟩)
    obtain ⟨v, hv_hit, hv_S⟩ := hhit S hSbad
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv_S
    exact (Finset.mem_sdiff.mp (he_keep x)).2 hv_hit
  · intro T hT
    let S : Finset (Fin M) := T.image e
    have hScard : S.card = l := by
      rw [Finset.card_image_of_injective T e.injective, hT.2]
    have hScl : Gᶜ.IsClique (S : Set (Fin M)) := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hxy : x ≠ y := fun h => huv (congrArg e h)
      have hadj : G'ᶜ.Adj x y := hT.1 hx hy hxy
      rw [SimpleGraph.compl_adj] at hadj ⊢
      exact ⟨huv, hadj.2⟩
    have hSbad : S ∈ bad :=
      Finset.mem_union_right redBad
        (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, hScl⟩)
    obtain ⟨v, hv_hit, hv_S⟩ := hhit S hSbad
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv_S
    exact (Finset.mem_sdiff.mp (he_keep x)).2 hv_hit

lemma forcesClique_mono_offdiag {n m k l : ℕ} (hnm : n ≤ m)
    (hn : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)) :
    ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  intro G hG
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  exact hn H ⟨hG.1.comap f.isContained, hG.2.comap f.complEquiv.isContained⟩

lemma forcesClique_choose_offdiag (k l : ℕ) :
    ∀ G : SimpleGraph (Fin ((l + k).choose l)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l) := by
  intro G hG
  let c (s : Finset (Fin ((l + k).choose l))) : Bool :=
    decide (G.IsClique (s : Set _))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose l k c Finset.univ (by simp)
    with ⟨s, _, hs, hm⟩ | ⟨s, _, hs, hm⟩
  · apply hG.2 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    have hn : ¬ G.Adj x y := by simpa [c, hxy] using hc
    exact (G.compl_adj x y).2 ⟨hxy, hn⟩
  · apply hG.1 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    simpa [c, hxy] using hc

lemma lt_classicalRamsey_of_cliqueFree {n k l : ℕ}
    (hG : ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree l) :
    n < SimpleGraph.classicalRamsey k l := by
  have heq : SimpleGraph.classicalRamsey k l = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)} := by
    simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
      not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]
  have hmem : SimpleGraph.classicalRamsey k l ∈ {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)} :=
    heq ▸ Nat.sInf_mem ⟨_, forcesClique_choose_offdiag k l⟩
  by_contra hle
  push Not at hle
  obtain ⟨G, hG1, hG2⟩ := hG
  exact forcesClique_mono_offdiag hle hmem G ⟨hG1, hG2⟩

lemma le_classicalRamsey_diag {k : ℕ} (hk : 1 ≤ k) :
    k ≤ SimpleGraph.classicalRamsey k k := by
  have hlt : k - 1 < SimpleGraph.classicalRamsey k k := by
    apply lt_classicalRamsey_of_cliqueFree
    refine ⟨(⊤ : SimpleGraph (Fin (k - 1))), ?_, ?_⟩
    · intro S hS
      have hcard : S.card ≤ k - 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hEq : S.card = k := hS.2
      omega
    · intro S hS
      have hcard : S.card ≤ k - 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hEq : S.card = k := hS.2
      omega
  omega

theorem main : H1 → H2 → type_of% @Erdos1030.erdos_1030 := by
  intro h1 h2
  let f : ℕ → ℝ := fun k =>
    (SimpleGraph.classicalRamsey (k + 1) k : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ)
  obtain ⟨L, hL⟩ := tendsto_of_summable_sub (f := f) h1
  obtain ⟨δ, hδ, hGev⟩ := h2
  have hge : ∀ᶠ k : ℕ in atTop, 1 + δ ≤ f k := by
    filter_upwards [eventually_ge_atTop 1, hGev] with k hk hG
    obtain ⟨G, hbad⟩ := hG
    let n : ℕ := ⌊(1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ)⌋₊
    have hdel := exists_offdiag_cliqueFree_of_bad_cliques (by omega : 1 ≤ k + 1) hk G hbad
    have hsub : 2 * n - n = n := by omega
    have hG' : ∃ G' : SimpleGraph (Fin n), G'.CliqueFree (k + 1) ∧ G'ᶜ.CliqueFree k := by
      rw [← hsub]
      exact hdel
    have hlt : n < SimpleGraph.classicalRamsey (k + 1) k := lt_classicalRamsey_of_cliqueFree hG'
    have hltR : (1 + δ) * (SimpleGraph.classicalRamsey k k : ℝ) <
        (SimpleGraph.classicalRamsey (k + 1) k : ℝ) :=
      Nat.lt_of_floor_lt hlt
    have hRpos : (0 : ℝ) < (SimpleGraph.classicalRamsey k k : ℝ) := by
      have : 0 < SimpleGraph.classicalRamsey k k :=
        lt_of_lt_of_le (by omega) (le_classicalRamsey_diag hk)
      exact_mod_cast this
    exact ((lt_div_iff₀ hRpos).mpr hltR).le
  have hLge : 1 + δ ≤ L := ge_of_tendsto hL hge
  refine ⟨δ / 2, by linarith, L, hL, by linarith⟩

end OMA.R_Erdos1030_erdos_1030_R3
