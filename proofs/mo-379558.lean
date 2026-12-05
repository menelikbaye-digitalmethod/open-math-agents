import OMAStatements.S_mo_379558
import Mathlib

theorem OMA.mo379558_key (N : ℕ) [Fact N.Prime] (x : ZMod N) (hx : x ≠ 0) (k r : ℕ)
    (hN : N = 1 + 2 ^ k * r) : x ^ r = 1 ∨ ∃ m < k, x ^ (2 ^ m * r) = -1 := by
  have hf : x ^ (2 ^ k * r) = 1 := by
    have := ZMod.pow_card_sub_one_eq_one hx
    rwa [show N - 1 = 2 ^ k * r by omega] at this
  have aux : ∀ j : ℕ, x ^ (2 ^ j * r) = 1 → x ^ r = 1 ∨ ∃ m < j, x ^ (2 ^ m * r) = -1 := by
    intro j
    induction j with
    | zero => intro h; left; simpa using h
    | succ j ih =>
      intro h
      have h2 : x ^ (2 ^ j * r) * x ^ (2 ^ j * r) = 1 := by
        rw [← pow_add, show 2 ^ j * r + 2 ^ j * r = 2 ^ (j + 1) * r by ring]
        exact h
      rcases mul_self_eq_one_iff.mp h2 with h3 | h3
      · rcases ih h3 with h4 | ⟨m, hm, h4⟩
        · exact Or.inl h4
        · exact Or.inr ⟨m, by omega, h4⟩
      · exact Or.inr ⟨j, by omega, h3⟩
  exact aux k hf

theorem OMA.solution : type_of% @OMA.S_mo_379558.main := by
  intro S N hp hS a ha k r hN _
  haveI := Fact.mk hp
  have hx : (a : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hS a ha
  rcases OMA.mo379558_key N (a : ZMod N) hx k r hN with h | ⟨m, hm, h⟩
  · left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h, sub_self]
  · right
    refine ⟨m, hm, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h, neg_add_cancel]
