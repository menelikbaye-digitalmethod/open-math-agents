import FormalConjectures.ErdosProblems.«554»

/-! The original proof is by @eitanteperman, with shorter proofs by @VestigeClub,
@katiem08 and @tannerbahora. The sole colour contains every edge of the complete
graph, and a copy of the pentagon embeds its five vertices into the host. -/

theorem OMA.solution : type_of% @Erdos554.multicolourGraphRamsey_one_cycleGraph_five :=
  IsLeast.csInf_eq
    ⟨fun _ ↦ ⟨0, .of_le fun _ _ h ↦ by simpa [Fin.eq_zero] using h.ne⟩,
      fun _ h ↦ Fin.le_of_embedding (h (fun _ ↦ 0)).choose_spec.some.toEmbedding⟩
