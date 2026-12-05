import OMAReductions.R_Erdos954_erdos_954_R1
import Mathlib

open Filter Asymptotics
open scoped Topology

namespace RosenPower

private theorem rpow_mul_nat {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (n : ℕ) :
    x ^ (y * (n : ℝ)) = (x ^ y) ^ n := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

/-- The natural integral-power bounds and the family of real power error bounds
are equivalent for any nonnegative natural-valued excess. -/
theorem power_bounds_iff (E : ℕ → ℕ) :
    (∀ m : ℕ, 1 ≤ m → ∃ C N₀ : ℕ, ∀ x ≥ N₀, E x ^ (4 * m) ≤ C * x ^ (m + 4)) ↔
    ∀ ε > (0 : ℝ), (fun x : ℕ => (E x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 4 + ε)) := by
  constructor
  · intro h ε he
    obtain ⟨k, hk⟩ := exists_nat_ge (1 / ε)
    let m := k + 1
    have hm : 1 ≤ m := by simp [m]
    have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hεm : 1 ≤ (m : ℝ) * ε := by
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
      exact (div_le_iff₀ he).mp (hk.trans hkm)
    obtain ⟨C, N, hCN⟩ := h m hm
    apply isBigO_iff.2
    refine ⟨(C : ℝ) + 1, eventually_atTop.2 ⟨max N 1, fun x hx => ?_⟩⟩
    have hxe : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    have hCnat : C ≤ (C + 1) ^ (4 * m) :=
      (Nat.le_succ C).trans (Nat.le_self_pow (by omega) _)
    have hC : (C : ℝ) ≤ ((C : ℝ) + 1) ^ (4 * m) := by exact_mod_cast hCnat
    have hpow : (E x : ℝ) ^ (4 * m) ≤ (C : ℝ) * (x : ℝ) ^ (m + 4) := by
      exact_mod_cast hCN x (by omega)
    have hs : (m : ℝ) + 4 ≤ (1 / 4 + ε) * (4 * m) := by nlinarith
    have ht : (C : ℝ) * (x : ℝ) ^ (m + 4) ≤
        (((C : ℝ) + 1) * (x : ℝ) ^ (1 / 4 + ε)) ^ (4 * m) := by
      rw [mul_pow, ← rpow_mul_nat (by positivity)]
      have hz : ((m : ℝ) + 4) = ((m + 4 : ℕ) : ℝ) := by push_cast; ring
      rw [← Real.rpow_natCast (x : ℝ) (m + 4), ← hz]
      push_cast
      exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hxe hs)
        (by positivity) (by positivity)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1 (hpow.trans ht)
  · intro h m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    obtain ⟨c, hc⟩ := isBigO_iff.1 (h (1 / m) (by positivity))
    obtain ⟨B, hB⟩ := exists_nat_ge c
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc
    refine ⟨B ^ (4 * m), N, fun x hx => ?_⟩
    have hle := hN x hx
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hle
    have hl : (E x : ℝ) ≤ (B : ℝ) * (x : ℝ) ^ (1 / 4 + 1 / (m : ℝ)) :=
      hle.trans (mul_le_mul_of_nonneg_right hB (by positivity))
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (E x : ℝ)) hl (4 * m)
    rw [mul_pow, ← rpow_mul_nat (by positivity)] at hpow
    have hexp : (1 / 4 + 1 / (m : ℝ)) * ((4 * m : ℕ) : ℝ) = ((m + 4 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_natCast] at hpow
    exact_mod_cast hpow

end RosenPower

namespace RosenPower

/-! The counting lower bound is the argument in the merged lower-variant proof. -/
open Erdos954 Finset

private theorem count_lower : ∀ x, x ≤ solutionCount x := by
  have st (k i : ℕ) (h : i ≤ k + 1) : rosenAux k i = rosen i := by
    induction k generalizing i with
    | zero => interval_cases i <;> rfl
    | succ k ih =>
      by_cases e : i = k + 2
      · subst e; simp [rosen, rosenAux]
      · simp [rosenAux, e, ih i (by omega)]
  intro x
  by_contra! hx
  refine hx.not_ge (le_trans (by simp)
    (card_le_card_of_injOn (fun j => (0, j)) (s := Icc 1 x) ?_ (by simp [Set.InjOn])))
  intro j hj
  simp [rosen_zero] at hj ⊢
  refine ⟨by omega, hj.1, ?_⟩
  rcases j with _ | _ | k
  · omega
  · rw [rosen_one]; omega
  rw [← st (k + 1) (k + 2) (by omega)]
  simp only [rosenAux, if_pos]
  apply Nat.sInf_le
  refine lt_of_le_of_lt (card_le_card fun p hp => ?_) hx
  simp at hp ⊢
  rw [st k _ (by omega), st k _ (by omega)] at hp
  omega

/-- Exact equivalence for the excess in Erdős Problem 954. -/
theorem erdos954_power_bounds_iff :
    OMA.R_Erdos954_erdos_954_R1.H2 ↔ type_of% @Erdos954.erdos_954 := by
  have hcast (x : ℕ) : ((solutionCount x - x : ℕ) : ℝ) =
      (solutionCount x : ℝ) - x := Nat.cast_sub (count_lower x)
  simpa only [OMA.R_Erdos954_erdos_954_R1.H2, hcast] using
    power_bounds_iff (fun x => solutionCount x - x)

end RosenPower

theorem OMA.solution : OMA.R_Erdos954_erdos_954_R1.H1 :=
  RosenPower.erdos954_power_bounds_iff.mp
