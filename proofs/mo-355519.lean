import OMAStatements.S_mo_355519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355519.main := by
  intro I J X _ _ U V
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    unfold OMA.S_mo_355519.Face
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_, ?_⟩
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
        exact (hx p hp).1
      · intro j hj
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hj
        exact (hx p hp).2
    · rintro ⟨x, h1, h2⟩
      exact ⟨x, fun p hp => ⟨h1 p.1 (Finset.mem_image_of_mem _ hp), h2 p.2 (Finset.mem_image_of_mem _ hp)⟩⟩
  · intro s t
    unfold OMA.S_mo_355519.Face
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun i hi => hx (Sum.inl i) (Finset.inl_mem_disjSum.2 hi),
        fun j hj => hx (Sum.inr j) (Finset.inr_mem_disjSum.2 hj)⟩
    · rintro ⟨x, h1, h2⟩
      refine ⟨x, ?_⟩
      rintro (i | j) h
      · exact h1 i (Finset.inl_mem_disjSum.1 h)
      · exact h2 j (Finset.inr_mem_disjSum.1 h)
  · intro s p hp
    exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  · intro s t hs ht
    exact ⟨Finset.product_image_fst ht, Finset.product_image_snd hs⟩
