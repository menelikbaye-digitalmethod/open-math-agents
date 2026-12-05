import OMAStatements.S_arxiv_2608_01446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_01446.main := by
  intro G N _ _ π hπ K hK
  have hloc := hπ.isLocalHomeomorph
  choose e he hfe using fun x => hloc x
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun x => (e x).source) (fun x => (e x).open_source)
    (fun y _ => Set.mem_iUnion.2 ⟨y, he y⟩)
  refine ⟨δ, hδ, fun g hg r hr => ?_⟩
  obtain ⟨x, hx⟩ := hball g hg
  have hsub : Metric.ball g r ⊆ (e x).source :=
    (Metric.ball_subset_ball hr.le).trans hx
  have h1 := (e x).isEmbedding_restrict
  have h2 : Topology.IsEmbedding (Set.inclusion hsub) := Topology.IsEmbedding.inclusion hsub
  have h3 := h1.comp h2
  have : (Metric.ball g r).domRestrict π = (e x).source.domRestrict (e x) ∘ Set.inclusion hsub := by
    funext y
    simp [Set.domRestrict, hfe x]
  rw [this]
  exact h3
