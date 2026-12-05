import OMAStatements.S_opg_degenerate_colorings_of_planar_graphs
import Mathlib

-- Reduction opg-degenerate-colorings-of-planar-graphs.R1 of Borodin's Conjecture

/-!
Small-Order Injective Coloring, All-Forests Resolution, and Girth Split for Borodin's Conjecture

Proves unconditionally:
1. Small-Order Theorem (`degenerate_coloring_of_le_five`): every simple graph on `n ≤ 5` vertices
   admits an injective `5`-coloring `v ↦ ⟨v.val, _⟩` for which any `T ⊆ C⁻¹(K)` (`1 ≤ K.card ≤ 4`)
   has `T.card ≤ K.card`, so every `v ∈ T` has at most `T.card - 1 ≤ K.card - 1` neighbors in `T`.
2. Induced-Subgraph Leaf Lemma (`acyclic_subfinset_leaf`) and All-Forests Theorem
   (`degenerate_coloring_of_isAcyclic`): in any finite acyclic graph `G : SimpleGraph (Fin n)`,
   every nonempty `T : Finset (Fin n)` contains an endpoint `v ∈ T` of a maximum-length path in
   `G.induce T`, which has at most `1` neighbor in `T` (`eq_snd_of_adj_start`). Embedding the
   canonical `2`-coloring `hG.coloringTwo` into `Fin 5` yields `0` internal neighbors for
   `K.card = 1` and `≤ 1 ≤ K.card - 1` neighbors for `2 ≤ K.card ≤ 4`, resolving all planar forests
   unconditionally.

Splits the remaining `6 ≤ n`, cyclic (`¬ G.IsAcyclic`) planar graphs into:
* `H1`: Triangle-free cyclic planar graphs (`G.CliqueFree 3`).
* `H2`: Triangle-containing planar graphs (`¬ G.CliqueFree 3`, automatically cyclic by
  `IsAcyclic.cliqueFree`).
-/

namespace OMA.R_opg_degenerate_colorings_of_planar_graphs_R1

open OMA.S_opg_degenerate_colorings_of_planar_graphs
open scoped Classical

/-- Every simple graph on `n ≤ 5` vertices admits a proper `5`-coloring in which every `k` color
classes (`1 ≤ k ≤ 4`) induce a `(k - 1)`-degenerate subgraph. -/
private lemma degenerate_coloring_of_le_five {n : ℕ} (hn : n ≤ 5) (G : SimpleGraph (Fin n)) :
    ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card - 1) := by
  let cFun : Fin n → Fin 5 := fun v => ⟨v.val, by have := v.isLt; omega⟩
  have hc_inj : Function.Injective cFun :=
    fun u v h => Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h)
  let C : G.Coloring (Fin 5) :=
    SimpleGraph.Coloring.mk cFun fun {u v} hadj h => G.ne_of_adj hadj (hc_inj h)
  have hC_inj : Function.Injective C := fun u v h => hc_inj h
  refine ⟨C, fun K _ _ T hTU hTne => ?_⟩
  obtain ⟨v₀, hv₀T⟩ := hTne
  have hsub_K : T.image C ⊆ K := by
    intro c hc
    obtain ⟨v, hvT, rfl⟩ := Finset.mem_image.mp hc
    exact hTU v hvT
  have hT_le_K : T.card ≤ K.card := by
    rw [← Finset.card_image_of_injective T hC_inj]
    exact Finset.card_le_card hsub_K
  have hsub_erase : T.filter (G.Adj v₀) ⊆ T.erase v₀ := by
    intro w hw
    obtain ⟨hwT, hadj⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hwT⟩
  have herase_card : (T.erase v₀).card + 1 = T.card := by
    rw [← Finset.card_insert_of_notMem (Finset.notMem_erase v₀ T), Finset.insert_erase hv₀T]
  have hfilt_le : (T.filter (G.Adj v₀)).card ≤ T.card - 1 := by
    have hle := Finset.card_le_card hsub_erase
    omega
  exact ⟨v₀, hv₀T, by omega⟩

/-- Every nonempty vertex subset `T` of a finite acyclic graph `G` contains a vertex with at most
one neighbor in `T`. -/
private lemma acyclic_subfinset_leaf {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {T : Finset (Fin n)} (hTne : T.Nonempty) :
    ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ 1 := by
  let H : SimpleGraph (T : Set (Fin n)) := G.induce (T : Set (Fin n))
  have hH : H.IsAcyclic := hG.induce (T : Set (Fin n))
  obtain ⟨v₀, hv₀T⟩ := hTne
  obtain ⟨u, v, p, hp, hmax⟩ :=
    @SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length (T : Set (Fin n)) H
      ⟨⟨v₀, Finset.mem_coe.mpr hv₀T⟩⟩ inferInstance
  refine ⟨u.1, Finset.mem_coe.mp u.2, Finset.card_le_one.mpr ?_⟩
  intro w₁ hw₁ w₂ hw₂
  obtain ⟨hw₁T, hadj₁⟩ := Finset.mem_filter.mp hw₁
  obtain ⟨hw₂T, hadj₂⟩ := Finset.mem_filter.mp hw₂
  let u₁ : (T : Set (Fin n)) := ⟨w₁, Finset.mem_coe.mpr hw₁T⟩
  let u₂ : (T : Set (Fin n)) := ⟨w₂, Finset.mem_coe.mpr hw₂T⟩
  have hadjH₁ : H.Adj u u₁ := hadj₁
  have hadjH₂ : H.Adj u u₂ := hadj₂
  have hsupp₁ : u₁ ∈ p.support := by
    by_contra hnot
    have hp' : (SimpleGraph.Walk.cons hadjH₁.symm p).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hadjH₁.symm p).mpr ⟨hp, hnot⟩
    have hle := hmax u₁ v (SimpleGraph.Walk.cons hadjH₁.symm p) hp'
    rw [SimpleGraph.Walk.length_cons] at hle
    omega
  have hsupp₂ : u₂ ∈ p.support := by
    by_contra hnot
    have hp' : (SimpleGraph.Walk.cons hadjH₂.symm p).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hadjH₂.symm p).mpr ⟨hp, hnot⟩
    have hle := hmax u₂ v (SimpleGraph.Walk.cons hadjH₂.symm p) hp'
    rw [SimpleGraph.Walk.length_cons] at hle
    omega
  have heq₁ : u₁ = p.snd := hH.eq_snd_of_adj_start hp hadjH₁ hsupp₁
  have heq₂ : u₂ = p.snd := hH.eq_snd_of_adj_start hp hadjH₂ hsupp₂
  exact congrArg Subtype.val (heq₁.trans heq₂.symm)

/-- Every finite acyclic graph admits a proper `5`-coloring satisfying Borodin's degeneracy
conditions. -/
private lemma degenerate_coloring_of_isAcyclic {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsAcyclic) :
    ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card - 1) := by
  let C₂ : G.Coloring (Fin 2) := hG.coloringTwo
  let emb25 : Fin 2 → Fin 5 := fun i => ⟨i.val, by have := i.isLt; omega⟩
  have hemb_inj : Function.Injective emb25 :=
    fun i j h => Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h)
  let C : G.Coloring (Fin 5) :=
    SimpleGraph.Coloring.mk (fun v => emb25 (C₂ v)) fun {u v} hadj h =>
      (C₂.map_rel hadj) (hemb_inj h)
  refine ⟨C, fun K hK1 _ T hTU hTne => ?_⟩
  by_cases hK_eq1 : K.card = 1
  · obtain ⟨v₀, hv₀T⟩ := hTne
    refine ⟨v₀, hv₀T, ?_⟩
    have hempty : T.filter (G.Adj v₀) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hwT, hadj⟩
      have hcol_eq : C v₀ = C w :=
        Finset.card_le_one.mp hK_eq1.le (C v₀) (hTU v₀ hv₀T) (C w) (hTU w hwT)
      exact (C.map_rel hadj) hcol_eq
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨v, hvT, hv_le⟩ := acyclic_subfinset_leaf hG hTne
    exact ⟨v, hvT, hv_le.trans (by omega)⟩

/-- Borodin's conjecture for cyclic triangle-free planar graphs on `6 ≤ n` vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 6 ≤ n → ¬ G.IsAcyclic → G.CliqueFree 3 → Planar G →
    ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card - 1)

/-- Borodin's conjecture for triangle-containing planar graphs on `6 ≤ n` vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 6 ≤ n → ¬ G.IsAcyclic → ¬ G.CliqueFree 3 → Planar G →
    ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card - 1)

theorem main : H1 → H2 → type_of% @OMA.S_opg_degenerate_colorings_of_planar_graphs.main := by
  intro h1 h2 n G hplan
  by_cases hn5 : n ≤ 5
  · exact degenerate_coloring_of_le_five hn5 G
  · by_cases hacyc : G.IsAcyclic
    · exact degenerate_coloring_of_isAcyclic hacyc
    · by_cases hcf : G.CliqueFree 3
      · exact h1 n G (by omega) hacyc hcf hplan
      · exact h2 n G (by omega) hacyc hcf hplan

end OMA.R_opg_degenerate_colorings_of_planar_graphs_R1
