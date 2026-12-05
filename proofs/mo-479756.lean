import OMAStatements.S_mo_479756
import Mathlib

open OMA.S_mo_479756

theorem OMA.solution : type_of% @OMA.S_mo_479756.main := by
  intro d q hd hq χ hχ a ha
  dsimp only
  have charNZ (p : ℕ) (hp : p.Prime) : χ (p : ZMod q) ≠ 0 ↔ ¬ p ∣ q := by
    rw [MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]
  have key (N : ℕ) : passes (fun p i => a p i * χ (p : ZMod q)) N ↔
      0 < N ∧ ∀ p : ℕ, p.Prime → p ∣ q → p ∣ N := by
    constructor
    · rintro ⟨hN, H⟩
      refine ⟨hN, ?_⟩
      intro p hp hpq
      by_contra hn
      have hnz := H p hp hn ⟨0, hd⟩
      have hz : χ (p : ZMod q) = 0 := by
        by_contra h
        exact (charNZ p hp).mp h hpq
      simp [hz] at hnz
    · rintro ⟨hN, H⟩
      refine ⟨hN, ?_⟩
      intro p hp hn i
      exact mul_ne_zero (ha p hp i) ((charNZ p hp).mpr (fun h => hn (H p hp h)))
  refine ⟨key, (key _).mpr ?_, (key _).mpr ?_, ?_⟩
  · refine ⟨pow_pos hq _, ?_⟩
    intro p hp h
    exact h.trans (dvd_pow_self q (Nat.ne_of_gt hd))
  · refine ⟨by positivity, ?_⟩
    intro p hp h
    exact (h.trans (dvd_pow_self q (Nat.ne_of_gt hd))).trans (dvd_mul_left _ _)
  · have := pow_pos hq d
    omega
