import OMAReductions.R_oeis_a365416_R1_H2_R1
import Mathlib

/-! Modulo `8`: an odd square is `1`, while `p^a + 2` is `3` for even `a` and `p + 2 ∈ {3, 5, 7}`
for odd `a` and `p ≢ 7`. -/

lemma OMA.A365416.odd_of_pow {p a : ℕ} (ha : a ≠ 0) (h : (p ^ a) % 2 = 1) : p % 2 = 1 := by
  rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
  · exfalso
    obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
    rw [hr, pow_succ] at h
    have : (r + r) ^ t * (r + r) = 2 * ((r + r) ^ t * r) := by ring
    omega
  · omega

theorem OMA.solution : OMA.R_oeis_a365416_R1_H2_R1.H1 := by
  intro k p a q b hk _ _ ha _ h1 h2 hb hc
  exfalso
  have he : q ^ b = p ^ a + 2 := by omega
  have hpodd : p % 2 = 1 := OMA.A365416.odd_of_pow (p := p) (a := a) (by omega) (by omega)
  have hp2 : ((p : ZMod 8)) ^ 2 = 1 := by
    obtain ⟨r, hr⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
    rw [hr]
    push_cast
    generalize (r : ZMod 8) = R
    revert R
    decide
  obtain ⟨j, rfl⟩ := hb
  have hz := congrArg (Nat.cast : ℕ → ZMod 8) he
  push_cast at hz
  rw [← two_mul, pow_mul'] at hz
  generalize ((q : ZMod 8)) ^ j = W at hz
  rcases Nat.even_or_odd a with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [← two_mul, pow_mul (p : ZMod 8), hp2, one_pow] at hz
    revert W
    decide
  · have h7 : p % 8 ≠ 7 := by
      rcases hc with hc | hc
      · exact absurd hc (Nat.not_even_iff_odd.mpr ⟨i, rfl⟩)
      · exact hc
    rw [pow_succ (p : ZMod 8), pow_mul (p : ZMod 8), hp2, one_pow, one_mul] at hz
    rw [← ZMod.natCast_mod p 8] at hz
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 := by omega
    rcases this with e | e | e <;> rw [e] at hz <;> revert W hz <;> decide
