import OMAReductions.R_oeis_a223734_R1_H3_R1
import Mathlib

open OMA.S_oeis_a223734

/-! Sums of three squares are never `7 (mod 8)`, and a sum of three squares divisible by `4` has all
three terms even. Either way `reps n` is empty. -/

lemma OMA.A223734.two_dvd (t : ℕ) (ht : (t : ZMod 4) = 0 ∨ (t : ZMod 4) = 2) : 2 ∣ t := by
  rw [← ZMod.natCast_mod t 4] at ht
  have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases this with e | e | e | e
  · omega
  · rw [e] at ht; exact absurd ht (by decide)
  · omega
  · rw [e] at ht; exact absurd ht (by decide)

theorem OMA.solution : OMA.R_oeis_a223734_R1_H3_R1.H1 := by
  intro n _ hc ⟨_, h3⟩
  have hempty : reps n = ∅ := by
    ext ⟨x, y, z⟩
    simp only [reps, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, _, hs, hg⟩
    have hz8 := congrArg (Nat.cast : ℕ → ZMod 8) hs
    have hz4 := congrArg (Nat.cast : ℕ → ZMod 4) hs
    push_cast at hz8 hz4
    rcases hc with h7 | h4
    · rw [← ZMod.natCast_mod n 8, h7] at hz8
      have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ ((7 : ℕ) : ZMod 8) := by decide
      exact key _ _ _ hz8
    · rw [(ZMod.natCast_eq_zero_iff n 4).mpr (Nat.dvd_of_mod_eq_zero h4)] at hz4
      have key : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
          (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by decide
      obtain ⟨hx, hy, hz⟩ := key _ _ _ hz4
      have h2 : 2 ∣ Nat.gcd x (Nat.gcd y z) :=
        Nat.dvd_gcd (OMA.A223734.two_dvd x hx)
          (Nat.dvd_gcd (OMA.A223734.two_dvd y hy) (OMA.A223734.two_dvd z hz))
      rw [hg] at h2
      omega
  rw [hempty, Set.encard_empty] at h3
  simp at h3
