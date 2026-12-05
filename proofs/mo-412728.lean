import OMAStatements.S_mo_412728
import Mathlib

open OMA.S_mo_412728

private lemma b {m : ℕ} (s : Finset (Fin m)) (f : Fin m → Bool) :
    0 < ∑ i ∈ s, (f i).toNat ↔ ∃ i ∈ s, f i = true := by
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Nat.pos_iff_ne_zero]

private lemma a {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (k : ℕ) :
    k ∈ sizes A ↔ ∃ s : Finset (Fin m), s.card = k ∧ ∀ j, 0 < ∑ i ∈ s, (A i j).toNat := by
  simp only [sizes, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and, b]
  aesop

theorem OMA.solution : type_of% @OMA.S_mo_412728.main := by
  intro m n A _ _ _
  by_cases h : (sizes A).Nonempty
  · simp only [minimumRows, dif_pos h]
    exact ⟨(a A _).mp ((sizes A).min'_mem h),
      fun s hs => (sizes A).min'_le _ ((a A _).mpr ⟨s, rfl, hs⟩)⟩
  · simp only [minimumRows, dif_neg h]
    rintro ⟨s, hs⟩
    exact h ⟨s.card, (a A _).mpr ⟨s, rfl, hs⟩⟩
