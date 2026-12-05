import OMAReductions.R_mse_2161989_R1_H2_R1
import Mathlib

open OMA.S_mse_2161989

/-- The minimum is attained since a positive nonsquare has a positive Pell solution. -/
private lemma fundamental_pair {p : ℕ} (hp : p.Prime) :
    0 < f p ∧ IsSquare (p * (f p)^2 + 1) := by
  have hns : ¬ IsSquare (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).not_isSquare
  obtain ⟨u, _, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show (0 : ℤ) < p by exact_mod_cast hp.pos) hns
  apply Nat.sInf_mem (s := {b : ℕ | 0 < b ∧ IsSquare (p * b^2 + 1)})
  refine ⟨u.y.toNat, by omega, Int.isSquare_natCast_iff.mp ⟨u.x, ?_⟩⟩
  push_cast
  rw [Int.toNat_of_nonneg hy.le, ← sq, u.prop_x, add_comm]

theorem OMA.solution : OMA.R_mse_2161989_R1_H2_R1.H1 := by
  intro p t hp ht hd
  obtain ⟨hb, a, ha⟩ := fundamental_pair hp
  obtain ⟨c, hc⟩ := hd
  have hprod : 0 < (3 + 4 * p * (f p)^2) * f p := by positivity
  rw [hc] at hprod
  have hcpos := Nat.pos_of_mul_pos_left hprod
  have hcsmall : c < f p := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left t h
    have h₂ := Nat.mul_lt_mul_of_pos_right ht hb
    omega
  -- If a + b√p is the fundamental unit, its cube has denominator
  -- (3 + 4pb²)b = tc and numerator a(1 + 4pb²).
  apply lt_of_le_of_lt (b := c) _ hcsmall
  apply Nat.sInf_le (s := {b : ℕ | 0 < b ∧ IsSquare (p * t^2 * b^2 + 1)})
  refine ⟨hcpos, a * (1 + 4 * p * (f p)^2), ?_⟩
  calc
    p * t^2 * c^2 + 1 = p * (t * c)^2 + 1 := by ring
    _ = p * ((3 + 4 * p * (f p)^2) * f p)^2 + 1 := by rw [hc]
    _ = (p * (f p)^2 + 1) * (1 + 4 * p * (f p)^2)^2 := by ring
    _ = _ := by rw [ha]; ring
