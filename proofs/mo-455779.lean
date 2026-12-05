import OMAStatements.S_mo_455779
import Mathlib

open OMA.S_mo_455779

def s1fb (d : ℕ) : Prop := ∃ k < 12, Nat.fib k = d

instance (d : ℕ) : Decidable (s1fb d) := by unfold s1fb; infer_instance

theorem s1_iff (d : ℕ) (hd : d ≤ 100) : IsFib d ↔ s1fb d := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    by_contra h
    have : Nat.fib 12 ≤ Nat.fib k := Nat.fib_mono (by omega)
    have h12 : Nat.fib 12 = 144 := by decide
    omega
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

theorem OMA.solution : type_of% @OMA.S_mo_455779.main := by
  have hb : ∀ j : ℕ, L[j]! ≤ 82 := by
    intro j
    by_cases hj : j < 17
    · revert j; decide
    · have : L.length = 17 := rfl
      simp [getElem!_def, List.getElem?_eq_none (by omega : L.length ≤ j)]
  have h2 : ∀ j < 17, ∀ i < j, ¬ s1fb (L[j]! - L[i]!) := by decide
  have h3' : ∀ j < 17, ∀ x < 83, (¬ (1 ≤ j ∧ L[j - 1]! < x ∧ x < L[j]!)) ∨
      ∃ i < j, s1fb (x - L[i]!) := by decide
  have h3 : ∀ j < 17, 1 ≤ j → ∀ x < 83, L[j - 1]! < x → x < L[j]! →
      ∃ i < j, s1fb (x - L[i]!) := by
    intro j hj h1 x hx a b
    rcases h3' j hj x hx with h | h
    · exact absurd ⟨h1, a, b⟩ h
    · exact h
  refine ⟨rfl, ?_, ?_⟩
  · intro i j hij hj hf
    rw [s1_iff _ (by have := hb j; omega)] at hf
    exact h2 j hj i hij hf
  · intro j hj1 hj x hx1 hx2
    obtain ⟨i, hi, hf⟩ := h3 j hj hj1 x (by have := hb j; omega) hx1 hx2
    exact ⟨i, hi, (s1_iff _ (by have := hb j; omega)).mpr hf⟩
