import OMAStatements.S_mo_266367
import Mathlib

-- Problem: Smallest set of couples in [n] stable by permutations (MathOverflow 266367)
-- Credit: @yhay81
--
-- Pigeonhole: S and its image under p ⊗ p are subsets of the off-diagonal of Fin n of the
-- same size; if they were disjoint their union would have 2 |S| > n^2 - n elements.
-- Star construction: if p 0 ≠ 0 use (0, p⁻¹ 0) ↦ (p 0, 0); if p 0 = 0 use
-- (0, p⁻¹ 1) ↦ (0, 1).

namespace OMA.P266367

theorem pigeon (n : ℕ) (S : Finset (Fin n × Fin n)) (hS : ∀ x ∈ S, x.1 ≠ x.2)
    (hcard : n ^ 2 - n < 2 * S.card) (p : Equiv.Perm (Fin n)) :
    ∃ a ∈ S, ∃ b ∈ S, p a.1 = b.1 ∧ p a.2 = b.2 := by
  by_contra hno
  push_neg at hno
  let f : Fin n × Fin n → Fin n × Fin n := fun x => (p x.1, p x.2)
  have finj : Function.Injective f := by
    intro x y h
    simp only [f, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  have hT : (S.image f).card = S.card := Finset.card_image_of_injective _ finj
  have hdisj : S ∩ S.image f = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and,
      not_exists]
    intro hx y hy hxy
    have := hno y hy x hx
    simp only [f, Prod.ext_iff] at hxy
    exact this hxy.1 hxy.2
  have hsub : S ∪ S.image f ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro x hx
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS x hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      simp only [f, ne_eq, EmbeddingLike.apply_eq_iff_eq]
      exact hS y hy
  have h1 := Finset.card_union_add_card_inter S (S.image f)
  rw [hdisj, Finset.card_empty, add_zero, hT] at h1
  have h2 := Finset.card_le_card hsub
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h2
  have h3 : n ^ 2 = n * n := sq n
  omega

theorem star (n : ℕ) (p : Equiv.Perm (Fin (n + 2))) :
    ∃ a b : Fin (n + 2) × Fin (n + 2),
      ((a.1 = 0 ∧ a.2 ≠ 0) ∨ (a.2 = 0 ∧ a.1 ≠ 0)) ∧
      ((b.1 = 0 ∧ b.2 ≠ 0) ∨ (b.2 = 0 ∧ b.1 ≠ 0)) ∧
      p a.1 = b.1 ∧ p a.2 = b.2 := by
  by_cases h0 : p 0 = 0
  · refine ⟨(0, p.symm 1), (0, 1), Or.inl ⟨rfl, ?_⟩, Or.inl ⟨rfl, ?_⟩, h0, by simp⟩
    · intro h
      dsimp only at h
      have : p (p.symm 1) = p 0 := by rw [h]
      rw [Equiv.apply_symm_apply, h0] at this
      exact absurd this (by simp)
    · simp
  · refine ⟨(0, p.symm 0), (p 0, 0), Or.inl ⟨rfl, ?_⟩, Or.inr ⟨rfl, h0⟩, rfl, by simp⟩
    intro h
    dsimp only at h
    apply h0
    have : p (p.symm 0) = p 0 := by rw [h]
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

end OMA.P266367

theorem OMA.solution : type_of% @OMA.S_mo_266367.main :=
  ⟨OMA.P266367.pigeon, OMA.P266367.star⟩
