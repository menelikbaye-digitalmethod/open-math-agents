import OMAStatements.S_arxiv_2602_02642
import Mathlib

/-!
arxiv-2602.02642: a loop for a permutation selection yields a second
permutation with the same selected sum. Replace the permutation by the loop
map on the loop support; the result is injective, hence a permutation.

AI-assisted (Claude). Credit @timlantin.
-/
namespace OMA.P2602_02642

open OMA.S_arxiv_2602_02642

theorem loop {n : ℕ} (M : Fin n → Fin n → ℤ) (σ : Equiv.Perm (Fin n))
    (h : AdmitsLoop M σ) :
    ∃ τ : Equiv.Perm (Fin n), τ ≠ σ ∧ selectedSum M τ = selectedSum M σ := by
  classical
  obtain ⟨s, j, ⟨i0, hi0⟩, himg, hne, hM, hinj⟩ := h
  have key : ∀ a ∈ s, ∀ b, b ∉ s → j a ≠ σ b := by
    intro a ha b hb hab
    have h1 : j a ∈ s.image (σ : Fin n → Fin n) := himg ▸ Finset.mem_image_of_mem j ha
    obtain ⟨k, hk, hkk⟩ := Finset.mem_image.1 h1
    have h2 : k = b := σ.injective (hkk.trans hab)
    exact hb (h2 ▸ hk)
  let f : Fin n → Fin n := fun i => if i ∈ s then j i else σ i
  have hf : Function.Injective f := by
    intro a b hab
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
      simp only [f, ha, hb, if_true, if_false] at hab
    · exact hinj ha hb hab
    · exact absurd hab (key a ha b hb)
    · exact absurd hab.symm (key b hb a ha)
    · exact σ.injective hab
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_, ?_⟩
  · intro h
    have h3 := congrArg (fun e : Equiv.Perm (Fin n) => e i0) h
    simp only [Equiv.ofBijective_apply, f, hi0, if_true] at h3
    exact hne i0 hi0 h3
  · unfold selectedSum
    apply Finset.sum_congr rfl
    intro i _
    simp only [Equiv.ofBijective_apply, f]
    split_ifs with hi
    · exact hM i hi
    · rfl

end OMA.P2602_02642

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_02642.main := OMA.P2602_02642.loop
