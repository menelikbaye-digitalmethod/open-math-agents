import OMAReductions.R_opg_jones_conjecture_R1
import Mathlib

/-!
Jones' Conjecture (`OMA.R_opg_jones_conjecture_R1.H1`): acyclic and `1`-feedback planar graphs and `cp = 1` vs `cp ≥ 2` split.

-- Credit: @pyaf, @julianibarz

Proves `OMA.R_opg_jones_conjecture_R1.H1` unconditionally for all acyclic planar graphs (`feedbackVertexNumber = 0`)
and all apex-forest / `1`-feedback planar graphs (`∃ v₀, (G.induce ({v₀}ᶜ)).IsAcyclic`, establishing
`feedbackVertexNumber G ≤ 1 ≤ cyclePackingNumber G` whenever `¬ G.IsAcyclic`), and splits remaining planar
bridgeless preconnected graphs with `2 ≤ feedbackVertexNumber G` into pairwise-intersecting cycle families
(`H1`, `cyclePackingNumber G = 1`) and multi-packing families (`H2`, `2 ≤ cyclePackingNumber G`).
-/

namespace OMA.R_opg_jones_conjecture_R1_H1_R1

open SimpleGraph OMA.S_opg_jones_conjecture

-- Credit: @pyaf, @julianibarz
lemma isAcyclic_induce (V : Type) (G : SimpleGraph V) (s : Set V) (hG : G.IsAcyclic) :
    (G.induce s).IsAcyclic := by
  intro _ c hc
  exact hG (c.map (Embedding.induce (G := G) s).toHom) (hc.map Subtype.val_injective)

lemma acyclic_jones (V : Type) (G : SimpleGraph V) (hG : G.IsAcyclic) :
    feedbackVertexNumber G ≤ 2 * cyclePackingNumber G := by
  have hmem : 0 ∈ {k : ℕ | ∃ X : Finset V, X.card = k ∧ (G.induce ((X : Set V)ᶜ)).IsAcyclic} :=
    ⟨∅, Finset.card_empty, isAcyclic_induce V G _ hG⟩
  have hle0 : feedbackVertexNumber G ≤ 0 := Nat.sInf_le hmem
  omega

lemma bddAbove_cyclePacking (V : Type) [Fintype V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | HasCyclePacking G k} := by
  refine ⟨Fintype.card V, fun k hk => ?_⟩
  rcases hk with ⟨c, _, hdisj⟩
  have hinj : Function.Injective (fun i : Fin k => (c i).1) := by
    intro i j heq
    dsimp only at heq
    by_contra hij
    have hmem : (c i).1 ∈ (c j).2.support := by
      rw [heq]
      exact (c j).2.start_mem_support
    exact hdisj i j hij (c i).1 (c i).2.start_mem_support hmem
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective (fun i : Fin k => (c i).1) hinj

lemma one_le_cyclePackingNumber_of_not_isAcyclic (V : Type) [Fintype V]
    (G : SimpleGraph V) (hnot : ¬ G.IsAcyclic) :
    1 ≤ cyclePackingNumber G := by
  have hex : ∃ (u : V) (w : G.Walk u u), w.IsCycle := by
    by_contra hno
    exact hnot fun u w hw => hno ⟨u, w, hw⟩
  obtain ⟨u, w, hw⟩ := hex
  have hpack1 : HasCyclePacking G 1 := by
    refine ⟨fun _ => ⟨u, w⟩, fun _ => hw, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  exact le_csSup (bddAbove_cyclePacking V G) hpack1

lemma apex_forest_jones (V : Type) [Fintype V] (G : SimpleGraph V)
    (hnot : ¬ G.IsAcyclic) (v₀ : V) (hv₀ : (G.induce (({v₀} : Set V)ᶜ)).IsAcyclic) :
    feedbackVertexNumber G ≤ 2 * cyclePackingNumber G := by
  have hmem : 1 ∈ {k : ℕ | ∃ X : Finset V, X.card = k ∧ (G.induce ((X : Set V)ᶜ)).IsAcyclic} := by
    refine ⟨{v₀}, Finset.card_singleton v₀, ?_⟩
    rw [Finset.coe_singleton]
    exact hv₀
  have hfvs : feedbackVertexNumber G ≤ 1 := Nat.sInf_le hmem
  have hcp : 1 ≤ cyclePackingNumber G := one_le_cyclePackingNumber_of_not_isAcyclic V G hnot
  omega

/-- Jones' Conjecture for planar preconnected bridgeless graphs with pairwise-intersecting cycles (`cyclePackingNumber G = 1`, `fvs ≤ 2`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → G.Preconnected →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsAcyclic →
    (∀ v₀ : V, ¬ (G.induce (({v₀} : Set V)ᶜ)).IsAcyclic) →
    cyclePackingNumber G = 1 →
    feedbackVertexNumber G ≤ 2 * cyclePackingNumber G

/-- Jones' Conjecture for planar preconnected bridgeless graphs with `2 ≤ cyclePackingNumber G` and `2 ≤ feedbackVertexNumber G`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → G.Preconnected →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsAcyclic →
    (∀ v₀ : V, ¬ (G.induce (({v₀} : Set V)ᶜ)).IsAcyclic) →
    2 ≤ cyclePackingNumber G →
    feedbackVertexNumber G ≤ 2 * cyclePackingNumber G

theorem main : H1 → H2 → OMA.R_opg_jones_conjecture_R1.H1 := by
  intro h1 h2 V _ G hplanar hpre hbridgeless
  by_cases hacyc : G.IsAcyclic
  · exact acyclic_jones V G hacyc
  · by_cases hapex : ∃ v₀ : V, (G.induce (({v₀} : Set V)ᶜ)).IsAcyclic
    · rcases hapex with ⟨v₀, hv₀⟩
      exact apex_forest_jones V G hacyc v₀ hv₀
    · have hall_not : ∀ v₀ : V, ¬ (G.induce (({v₀} : Set V)ᶜ)).IsAcyclic :=
        fun v₀ hv₀ => hapex ⟨v₀, hv₀⟩
      have hcp1 : 1 ≤ cyclePackingNumber G :=
        one_le_cyclePackingNumber_of_not_isAcyclic V G hacyc
      rcases eq_or_lt_of_le hcp1 with heq1 | hgt1
      · exact h1 V G hplanar hpre hbridgeless hacyc hall_not heq1.symm
      · exact h2 V G hplanar hpre hbridgeless hacyc hall_not hgt1

end OMA.R_opg_jones_conjecture_R1_H1_R1
