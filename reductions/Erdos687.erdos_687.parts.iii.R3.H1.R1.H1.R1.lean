import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1
import Mathlib.NumberTheory.Chebyshev

-- Credit: @The-Little-Bee
namespace OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1

open Filter Chebyshev

/-- The von Mangoldt mass in a forward interval of length at most n^(5/8)
eventually exceeds n^(9/16). Integer powers express both comparisons. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ h : ℕ, h ^ 8 ≤ n ^ 5 ∧
    (n : ℝ) ^ 9 < (psi (n + h : ℕ) - psi n) ^ 16

/-- The total contribution of higher prime powers through the right endpoint
is at most n^(9/16), uniformly over the admissible window lengths. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h ^ 8 ≤ n ^ 5 →
    (psi (n + h : ℕ) - theta (n + h : ℕ)) ^ 16 ≤ (n : ℝ) ^ 9

lemma exists_prime_of_theta_lt {n m : ℕ} (hnm : n ≤ m) (hg : theta n < theta m) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ m := by
  by_contra absent
  have same : Nat.primesLE m = Nat.primesLE n := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hpm, hp⟩
      exact ⟨le_of_not_gt (fun hnp => absent ⟨p, hp, hnp, hpm⟩), hp⟩
    · rintro ⟨hpn, hp⟩
      exact ⟨hpn.trans hnm, hp⟩
  rw [theta_eq_sum_primesLE_log n, theta_eq_sum_primesLE_log m, same] at hg
  exact (lt_irrefl _) hg

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1.H1 := by
  intro mass remainder
  refine ⟨1, ?_⟩
  filter_upwards [mass, remainder] with n hm hr
  obtain ⟨h, hlen, hmass⟩ := hm
  have hnm : n ≤ n + h := Nat.le_add_right n h
  have hg : theta n < theta (n + h : ℕ) := by
    by_contra! weak
    have hle := sub_le_sub_left (weak.trans (theta_le_psi n)) (psi (n + h : ℕ))
    have hnonneg : 0 ≤ psi (n + h : ℕ) - psi n :=
      sub_nonneg.mpr (psi_mono (by exact_mod_cast hnm))
    exact (not_lt_of_ge ((pow_le_pow_left₀ hnonneg hle 16).trans (hr h hlen))) hmass
  obtain ⟨p, hp, hnp, hph⟩ := exists_prime_of_theta_lt hnm hg
  refine ⟨p, hp, hnp, ?_⟩
  simp only [one_pow, one_mul]
  exact (Nat.pow_le_pow_left (by omega : p - n ≤ h) 8).trans hlen

end OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1
