import OMAReductions.R_oeis_a365416_R1_H2_R1
import Mathlib

/-! Modulo `3`: for even `a` and `p ≠ 3`, `p^a ≡ 1`, so `3 ∣ q^b = p^a + 2`, forcing `q = 3`. -/

theorem OMA.solution : OMA.R_oeis_a365416_R1_H2_R1.H2 := by
  intro k p a q b hk hp hq _ hb2 h1 h2 ha hp3 hq3
  exfalso
  have he : q ^ b = p ^ a + 2 := by omega
  have hpz : (p : ZMod 3) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h0).symm
  have hsq : ∀ P : ZMod 3, P ≠ 0 → P ^ 2 = 1 := by decide
  obtain ⟨i, rfl⟩ := ha
  have hz := congrArg (Nat.cast : ℕ → ZMod 3) he
  push_cast at hz
  rw [← two_mul, pow_mul', hsq _ (pow_ne_zero _ hpz)] at hz
  have hq0 : (q : ZMod 3) ^ b = 0 := by rw [hz]; decide
  have hq0' : (q : ZMod 3) = 0 := pow_eq_zero_iff (by omega) |>.mp hq0
  rw [ZMod.natCast_eq_zero_iff] at hq0'
  exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hq0').symm
