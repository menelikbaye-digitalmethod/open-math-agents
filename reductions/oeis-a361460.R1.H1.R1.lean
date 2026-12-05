import OMAReductions.R_oeis_a361460_R1
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A fixed initial term divides all later terms. Its multiples by a prime are enough
to force the quotient of the current step to be 1 or prime. -/

namespace OMA.R_oeis_a361460_R1_H1_R1
open OMA.S_oeis_a361460
open OMA.R_oeis_a361460_R1 (x_succ b_eq)

private theorem seed_dvd (s n : ℕ) (hs : 1 ≤ s) (hn : s ≤ n) : x s ∣ x n := by
  obtain ⟨r, rfl⟩ : ∃ r, n = s + r := ⟨n - s, by omega⟩
  clear hn
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show s + (r + 1) = (s + r) + 1 by omega, x_succ _ (by omega)]
    exact ih.trans (dvd_mul_right (x (s + r)) _)

private theorem quotient_for_seed (s n p : ℕ) (hs : 1 ≤ s) (hn : s ≤ n) (hp : p.Prime)
    (hd : n + 1 ∣ p * x s) : b n = 1 ∨ (b n).Prime := by
  have hx : n + 1 ∣ p * x n := hd.trans (Nat.mul_dvd_mul_left _ (seed_dvd s n hs hn))
  have h : n + 1 ∣ Nat.gcd (p * x n) (p * (n + 1)) :=
    Nat.dvd_gcd hx (dvd_mul_left _ _)
  rw [Nat.gcd_mul_left] at h
  have hg : 0 < Nat.gcd (x n) (n + 1) := Nat.gcd_pos_of_pos_right _ (by omega)
  rw [Nat.mul_comm p] at h
  have hb : (n + 1) / Nat.gcd (x n) (n + 1) ∣ p :=
    (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_right (x n) (n + 1)) hg).mpr h
  rw [b_eq n (by omega)]
  rcases hp.eq_one_or_self_of_dvd _ hb with e | e
  · exact Or.inl e
  · exact Or.inr (e.symm ▸ hp)

set_option maxRecDepth 12000 in
private theorem checked_initial : ∀ n < 128, 1 ≤ n → b n = 1 ∨ (b n).Prime := by
  decide +kernel

/-- The remaining odd composite indices that are 1 modulo 3. -/
def H1 : Prop := ∀ n : ℕ, 128 ≤ n → ¬ (n + 1).Prime → Even n → (n + 1) % 3 = 1 →
    (∀ p : ℕ, p.Prime → ¬ n + 1 ∣ p * x 128) → b n = 1 ∨ (b n).Prime

/-- The remaining odd composite indices outside that residue class. -/
def H2 : Prop := ∀ n : ℕ, 128 ≤ n → ¬ (n + 1).Prime → Even n → (n + 1) % 3 ≠ 1 →
    (∀ p : ℕ, p.Prime → ¬ n + 1 ∣ p * x 128) → b n = 1 ∨ (b n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a361460_R1.H1 := by
  intro h1 h2 n hn hc he
  by_cases hlt : n < 128
  · exact checked_initial n hlt hn
  by_cases h : ∃ p : ℕ, p.Prime ∧ n + 1 ∣ p * x 128
  · obtain ⟨p,hp,hd⟩ := h
    exact quotient_for_seed 128 n p (by decide) (by omega) hp hd
  · have hr p hp hd := h ⟨p,hp,hd⟩
    by_cases hm : (n + 1) % 3 = 1
    · exact h1 n (by omega) hc he hm hr
    · exact h2 n (by omega) hc he hm hr

end OMA.R_oeis_a361460_R1_H1_R1


