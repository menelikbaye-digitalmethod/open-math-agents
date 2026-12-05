import OMAReductions.R_Green37_green_37_lower_bound_R1
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic

-- Reduction Green37.green_37_lower_bound.R1.H1.R2 of step Green37.green_37_lower_bound.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Green37_green_37_lower_bound_R1_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, 0 < k ∧ ∃ t₀ : ℕ,
    ∀ t : ℕ, t₀ ≤ t → ∀ S : Finset (ZMod (2 ^ (t + 1))),
      (∀ d : ZMod (2 ^ (t + 1)), Odd d.val →
        ∃ a : ZMod (2 ^ (t + 1)), ∀ j : ℕ, j < k → a + j • d ∈ S) →
      (2 ^ (t + 1)) ^ n ≤ S.card ^ (n + 1)

def H2 : Prop :=
  ∀ N q k : ℕ, 2 ≤ q → q ≤ N + 1 →
    ∃ S : Finset (ZMod q), S.card ≤ Green37.m N k ∧
      ∀ d : ZMod q, d ≠ 0 → ∃ a : ZMod q, ∀ j : ℕ, j < k → a + j • d ∈ S

theorem main : H1 → H2 → OMA.R_Green37_green_37_lower_bound_R1.H1 := by
  intro hCyclic hProjection n hn
  obtain ⟨k, hk, t₀, hAtScale⟩ := hCyclic (n + 1) (by omega)
  let e := (n + 1) * (n + 1)
  refine ⟨k, hk, max (2 ^ (t₀ + 1)) (2 ^ e), fun N hN => ?_⟩
  have hScale : 2 ^ (t₀ + 1) ≤ N := (le_max_left _ _).trans hN
  have hFactor : 2 ^ e ≤ N := (le_max_right _ _).trans hN
  have hNpos : 0 < N := (by positivity : 0 < 2 ^ (t₀ + 1)).trans_le hScale
  have hLog : t₀ + 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hScale
  let t := Nat.log 2 N - 1
  have ht : t + 1 = Nat.log 2 N := by dsimp [t]; omega
  have ht₀ : t₀ ≤ t := by omega
  let q := 2 ^ (t + 1)
  have hqN : q ≤ N := by
    simpa only [q, ht] using Nat.pow_log_le_self 2 hNpos.ne'
  have hq₂ : 2 ≤ q := by
    dsimp [q]
    rw [pow_succ]
    have : 0 < 2 ^ t := by positivity
    omega
  have hNq : N ≤ q * 2 := by
    simpa only [q, ht, ← pow_succ] using (Nat.lt_pow_succ_log_self (b := 2) (by decide) N).le
  obtain ⟨S, hCard, hCover⟩ := hProjection N q k hq₂ (by omega)
  have hBound : q ^ (n + 1) ≤ Green37.m N k ^ (n + 2) := by
    refine (hAtScale t ht₀ S ?_).trans (Nat.pow_le_pow_left hCard _)
    intro d hd
    apply hCover d
    rintro rfl
    simp at hd
  have hLeft : (N ^ n) ^ (n + 2) * 2 ^ e ≤ N ^ e := by
    have he : e = n * (n + 2) + 1 := by dsimp [e]; ring
    simpa only [← pow_mul, he, pow_succ N (n * (n + 2))] using
      Nat.mul_le_mul_left (N ^ (n * (n + 2))) hFactor
  have hRight : N ^ e ≤ (Green37.m N k ^ (n + 1)) ^ (n + 2) * 2 ^ e := by
    calc
      N ^ e ≤ (q * 2) ^ e := Nat.pow_le_pow_left hNq _
      _ = (q ^ (n + 1)) ^ (n + 1) * 2 ^ e := by rw [mul_pow, ← pow_mul q (n + 1) (n + 1)]
      _ ≤ (Green37.m N k ^ (n + 2)) ^ (n + 1) * 2 ^ e :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBound _)
      _ = (Green37.m N k ^ (n + 1)) ^ (n + 2) * 2 ^ e := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm (n + 2) (n + 1)]
  exact (Nat.pow_le_pow_iff_left (by omega : n + 2 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_right (hLeft.trans hRight) (by positivity))

end OMA.R_Green37_green_37_lower_bound_R1_H1_R2
