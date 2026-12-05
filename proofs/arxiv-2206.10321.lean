import OMAStatements.S_arxiv_2206_10321

namespace OMA.S_arxiv_2206_10321

open Finset in
theorem cnt_eq {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W] (F : SimpleGraph V)
    [DecidableRel F.Adj] (ψ : V → W) (a : V) (v : W) :
    (F.neighborSet a ∩ ψ ⁻¹' {v}).ncard = (univ.filter (fun b => F.Adj a b ∧ ψ b = v)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext b
  simp

open Finset in
theorem cnt_comp {V W X : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableEq X] (F : SimpleGraph V) (G : SimpleGraph W) [DecidableRel F.Adj]
    [DecidableRel G.Adj] (ψ₁ : V → W) (ψ₂ : W → X)
    (h1 : ∀ a b, F.Adj a b → G.Adj (ψ₁ a) (ψ₁ b)) (a : V) (y : X) :
    (univ.filter (fun b => F.Adj a b ∧ ψ₂ (ψ₁ b) = y)).card =
      ∑ v ∈ univ.filter (fun v => G.Adj (ψ₁ a) v ∧ ψ₂ v = y),
        (univ.filter (fun b => F.Adj a b ∧ ψ₁ b = v)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := ψ₁)
    (t := univ.filter (fun v => G.Adj (ψ₁ a) v ∧ ψ₂ v = y))]
  · refine Finset.sum_congr rfl fun v hv => ?_
    congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    constructor
    · rintro ⟨⟨h, _⟩, rfl⟩
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨⟨h, hv.2⟩, rfl⟩
  · intro b hb
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hb ⊢
    exact ⟨h1 _ _ hb.1, hb.2⟩

theorem part_id {W : Type*} [Finite W] (G : SimpleGraph W) : IsOddomorphism G G id := by
  have hodd : ∀ a, IsOddVertex G G id a := by
    intro a v hv
    have : G.neighborSet a ∩ id ⁻¹' {v} = {v} := by
      ext b
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_preimage, id,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro rfl; exact ⟨hv, rfl⟩
    rw [this, Set.ncard_singleton]
    exact odd_one
  refine ⟨fun a b h => h, fun a => Or.inl (hodd a), fun v => ?_⟩
  have : {a | id a = v ∧ IsOddVertex G G id a} = {v} := by
    ext b
    simp only [Set.mem_ofPred_eq, id, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hodd b⟩⟩
  rw [this, Set.ncard_singleton]
  exact odd_one

theorem part_cover {V W : Type*} [Finite V] [Finite W] (F : SimpleGraph V) (G : SimpleGraph W)
    (ψ : V → W) (h : IsOddCoveringMap F G ψ) : IsOddomorphism F G ψ := by
  obtain ⟨-, hb, hf⟩ := h
  have hodd : ∀ a, IsOddVertex F G ψ a := by
    intro a v hv
    obtain ⟨b, hb1, hb2⟩ := (hb a).surjOn hv
    have : F.neighborSet a ∩ ψ ⁻¹' {v} = {b} := by
      ext c
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hc1, hc2⟩
        exact (hb a).injOn hc1 hb1 (hc2.trans hb2.symm)
      · rintro rfl
        exact ⟨hb1, hb2⟩
    rw [this, Set.ncard_singleton]
    exact odd_one
  refine ⟨fun a b hab => (hb a).mapsTo hab, fun a => Or.inl (hodd a), fun v => ?_⟩
  have : {a | ψ a = v ∧ IsOddVertex F G ψ a} = ψ ⁻¹' {v} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hodd b⟩⟩
  rw [this]
  exact hf v

theorem part_deg {V W : Type*} [Finite V] [Finite W] (F : SimpleGraph V) (G : SimpleGraph W)
    (ψ : V → W) (a : V) (ha : IsOddVertex F G ψ a) :
    (G.neighborSet (ψ a)).ncard ≤ (F.neighborSet a).ncard := by
  have hsub : G.neighborSet (ψ a) ⊆ ψ '' (F.neighborSet a) := by
    intro v hv
    have h := ha v hv
    have hne : (F.neighborSet a ∩ ψ ⁻¹' {v}).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Set.ncard_empty] at h
      exact absurd h (by decide)
    obtain ⟨b, hb1, hb2⟩ := hne
    exact ⟨b, hb1, hb2⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

open Finset in
theorem part_comp {V W X : Type*} [Finite V] [Finite W] [Finite X]
    (F : SimpleGraph V) (G : SimpleGraph W) (H : SimpleGraph X) (ψ₁ : V → W) (ψ₂ : W → X)
    (h1 : IsOddomorphism F G ψ₁) (h2 : IsOddomorphism G H ψ₂) :
    IsOddomorphism F H (ψ₂ ∘ ψ₁) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨hom1, par1, fib1⟩ := h1
  obtain ⟨hom2, par2, fib2⟩ := h2
  -- parity of the neighbour count in a fibre of the composition
  have key : ∀ a y, H.Adj (ψ₂ (ψ₁ a)) y →
      (Odd (F.neighborSet a ∩ (ψ₂ ∘ ψ₁) ⁻¹' {y}).ncard ↔
        (IsOddVertex F G ψ₁ a ∧ IsOddVertex G H ψ₂ (ψ₁ a))) := by
    intro a y hy
    rw [cnt_eq]
    simp only [Function.comp_apply]
    rw [cnt_comp F G ψ₁ ψ₂ hom1 a y, Finset.odd_sum_iff_odd_card_odd]
    have hS : (univ.filter (fun v => G.Adj (ψ₁ a) v ∧ ψ₂ v = y)).card =
        (G.neighborSet (ψ₁ a) ∩ ψ₂ ⁻¹' {y}).ncard := (cnt_eq G ψ₂ (ψ₁ a) y).symm
    constructor
    · intro hodd
      have hne : (filter (fun v => Odd (univ.filter (fun b => F.Adj a b ∧ ψ₁ b = v)).card)
          (univ.filter (fun v => G.Adj (ψ₁ a) v ∧ ψ₂ v = y))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        rw [h0] at hodd
        simp at hodd
      obtain ⟨v0, hv0⟩ := hne
      simp only [mem_filter, mem_univ, true_and] at hv0
      have ho1 : IsOddVertex F G ψ₁ a := by
        rcases par1 a with h | h
        · exact h
        · have := h v0 hv0.1.1
          rw [cnt_eq] at this
          exact absurd hv0.2 (Nat.not_odd_iff_even.mpr this)
      refine ⟨ho1, ?_⟩
      have hfil : filter (fun v => Odd (univ.filter (fun b => F.Adj a b ∧ ψ₁ b = v)).card)
          (univ.filter (fun v => G.Adj (ψ₁ a) v ∧ ψ₂ v = y)) =
          univ.filter (fun v => G.Adj (ψ₁ a) v ∧ ψ₂ v = y) := by
        apply Finset.filter_true_of_mem
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        have := ho1 v hv.1
        rwa [cnt_eq] at this
      rw [hfil, hS] at hodd
      rcases par2 (ψ₁ a) with h | h
      · exact h
      · exact absurd hodd (Nat.not_odd_iff_even.mpr (h y hy))
    · rintro ⟨ho1, ho2⟩
      have hfil : filter (fun v => Odd (univ.filter (fun b => F.Adj a b ∧ ψ₁ b = v)).card)
          (univ.filter (fun v => G.Adj (ψ₁ a) v ∧ ψ₂ v = y)) =
          univ.filter (fun v => G.Adj (ψ₁ a) v ∧ ψ₂ v = y) := by
        apply Finset.filter_true_of_mem
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        have := ho1 v hv.1
        rwa [cnt_eq] at this
      rw [hfil, hS]
      exact ho2 y hy
  have char : ∀ a, IsOddVertex F H (ψ₂ ∘ ψ₁) a ↔
      (IsOddVertex F G ψ₁ a ∧ IsOddVertex G H ψ₂ (ψ₁ a)) := by
    intro a
    constructor
    · intro h
      by_cases hx : ∃ y, H.Adj (ψ₂ (ψ₁ a)) y
      · obtain ⟨y, hy⟩ := hx
        exact (key a y hy).mp (h y hy)
      · refine ⟨fun v hv => ?_, fun y hy => ?_⟩
        · exact absurd ⟨_, hom2 _ _ hv⟩ hx
        · exact absurd ⟨y, hy⟩ hx
    · intro h y hy
      exact (key a y hy).mpr h
  refine ⟨fun a b hab => hom2 _ _ (hom1 _ _ hab), fun a => ?_, fun x => ?_⟩
  · by_cases hP : IsOddVertex F G ψ₁ a ∧ IsOddVertex G H ψ₂ (ψ₁ a)
    · exact Or.inl ((char a).mpr hP)
    · right
      intro y hy
      rw [← Nat.not_odd_iff_even]
      exact fun h => hP ((key a y hy).mp h)
  · have hset : {a | (ψ₂ ∘ ψ₁) a = x ∧ IsOddVertex F H (ψ₂ ∘ ψ₁) a} =
        ((univ.filter (fun a => ψ₂ (ψ₁ a) = x ∧ IsOddVertex F G ψ₁ a ∧
          IsOddVertex G H ψ₂ (ψ₁ a)) : Finset V) : Set V) := by
      ext a
      simp only [Set.mem_ofPred_eq, Function.comp_apply, coe_filter, mem_univ, true_and]
      rw [char a]
    rw [hset, Set.ncard_coe_finset,
      Finset.card_eq_sum_card_fiberwise (f := ψ₁)
        (t := univ.filter (fun v => ψ₂ v = x ∧ IsOddVertex G H ψ₂ v)),
      Finset.odd_sum_iff_odd_card_odd]
    · have hfil : filter (fun v => Odd (filter (fun a => ψ₁ a = v)
          (univ.filter (fun a => ψ₂ (ψ₁ a) = x ∧ IsOddVertex F G ψ₁ a ∧
            IsOddVertex G H ψ₂ (ψ₁ a)))).card)
          (univ.filter (fun v => ψ₂ v = x ∧ IsOddVertex G H ψ₂ v)) =
          univ.filter (fun v => ψ₂ v = x ∧ IsOddVertex G H ψ₂ v) := by
        apply Finset.filter_true_of_mem
        intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        have h := fib1 v
        have he : {a | ψ₁ a = v ∧ IsOddVertex F G ψ₁ a} =
            ((filter (fun a => ψ₁ a = v)
              (univ.filter (fun a => ψ₂ (ψ₁ a) = x ∧ IsOddVertex F G ψ₁ a ∧
                IsOddVertex G H ψ₂ (ψ₁ a))) : Finset V) : Set V) := by
          ext a
          simp only [Set.mem_ofPred_eq, coe_filter, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨rfl, ho⟩
            exact ⟨⟨hv.1, ho, hv.2⟩, rfl⟩
          · rintro ⟨⟨_, ho, _⟩, rfl⟩
            exact ⟨rfl, ho⟩
        rw [he, Set.ncard_coe_finset] at h
        exact h
      rw [hfil]
      have h := fib2 x
      have he : {v | ψ₂ v = x ∧ IsOddVertex G H ψ₂ v} =
          ((univ.filter (fun v => ψ₂ v = x ∧ IsOddVertex G H ψ₂ v) : Finset W) : Set W) := by
        ext v
        simp
      rw [he, Set.ncard_coe_finset] at h
      exact h
    · intro a ha
      simp only [mem_coe, mem_filter, mem_univ, true_and] at ha ⊢
      exact ⟨ha.1, ha.2.2⟩

end OMA.S_arxiv_2206_10321

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10321.main := by
  intro V W X _ _ _ F G H
  exact ⟨OMA.S_arxiv_2206_10321.part_id G, OMA.S_arxiv_2206_10321.part_cover F G,
    fun ψ a _ ha => OMA.S_arxiv_2206_10321.part_deg F G ψ a ha,
    OMA.S_arxiv_2206_10321.part_comp F G H⟩
