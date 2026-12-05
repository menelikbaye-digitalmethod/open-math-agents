import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# A colouring with 3^k colours whose monochromatic three-term progressions have step divisible by 12^k

The residues mod 12 have a colouring `gl` with three colours, 0 0 1 0 0 1 1 2 2 1 2 2, in which no
three residues r, r + s, r + 2s with s ≠ 0 mod 12 get one colour (checked by `decide`). Colour a by
the colours of its first k digits in base 12: if a, a + t, a + 2t have the same colour then their last
digits form a monochromatic progression mod 12, so 12 ∣ t, and the quotients by 12 form a progression
with step t / 12 to which induction applies.
-/

namespace OMABase12

def gl (n : ℕ) : ℕ := [0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2].getD n 0

theorem gl_lt : ∀ r < 12, gl r < 3 := by decide

theorem gl_spec : ∀ r < 12, ∀ s < 12, gl r = gl ((r + s) % 12) →
    gl ((r + s) % 12) = gl ((r + 2 * s) % 12) → s = 0 := by decide

end OMABase12

open OMABase12 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R2_H2_R2.H2 := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hg (a : ℕ) : gl (a % 12) < 3 := gl_lt _ (Nat.mod_lt _ (by norm_num))
    refine ⟨fun a => ⟨gl (a % 12) + 3 * c (a / 12), ?_⟩, fun a t h1 h2 => ?_⟩
    · have := hg a
      have := (c (a / 12)).isLt
      rw [pow_succ]
      omega
    simp only [Fin.mk.injEq, show (a + t) % 12 = (a % 12 + t % 12) % 12 by omega,
      show (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 by omega] at h1 h2
    have := hg a
    have := hg (a % 12 + t % 12)
    have := hg (a % 12 + 2 * (t % 12))
    obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero (gl_spec (a % 12) (Nat.mod_lt _ (by norm_num)) (t % 12)
      (Nat.mod_lt _ (by norm_num)) (by omega) (by omega))
    simp only [show (a + 12 * t) / 12 = a / 12 + t by omega,
      show (a + 2 * (12 * t)) / 12 = a / 12 + 2 * t by omega] at h1 h2
    rw [pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left 12 (hc (a / 12) t (Fin.ext (by omega)) (Fin.ext (by omega)))
