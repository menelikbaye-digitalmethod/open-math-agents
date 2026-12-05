import OMAStatements.S_arxiv_2002_08737

/-! Proof of Proposition 6.1 of Diatta, Manga, and Mbaye (arXiv:2002.08737):
isomorphic unital K-algebras have the same set of finite generating set sizes. -/

namespace OMA.Proof_arxiv_2002_08737

lemma generatingSizes_subset {K A B : Type*} [CommSemiring K] [Semiring A] [Semiring B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    OMA.S_arxiv_2002_08737.generatingSizes K A ⊆ OMA.S_arxiv_2002_08737.generatingSizes K B := by
  classical
  rintro n ⟨S, hS, rfl⟩
  refine ⟨S.image (e : A →ₐ[K] B), ?_, Finset.card_image_of_injective S e.injective⟩
  rw [Finset.coe_image, ← AlgHom.map_adjoin (e : A →ₐ[K] B), hS, eq_top_iff]
  intro b _
  exact ⟨e.symm b, trivial, e.apply_symm_apply b⟩

end OMA.Proof_arxiv_2002_08737

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_08737.main := by
  intro K A B _ _ _ _ _ e
  exact Set.Subset.antisymm
    (OMA.Proof_arxiv_2002_08737.generatingSizes_subset e)
    (OMA.Proof_arxiv_2002_08737.generatingSizes_subset e.symm)
