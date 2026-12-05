import OMAStatements.S_mo_414497
import Mathlib

open OMA.S_mo_414497

namespace MO414497

theorem solve : ∀ (x : ℝ) (k : ℕ), 2 ≤ x → 1 ≤ k →
    Summable (fun n : ℕ => ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1)) ∧
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1)) ∧
    ∑' n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1) ≤
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1) := by
  intro x k hx _
  have hx0 : 0 < x := by linarith
  have hr : ‖x⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_of_nonneg hx0.le]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hg : Summable (fun m : ℕ => (m : ℝ) ^ k * x⁻¹ ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one k hr
  have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1)) := by
    have := (summable_nat_add_iff 1).mpr hg
    refine this.congr (fun n => ?_)
    simp only [inv_pow, div_eq_mul_inv]
  have hle : ∀ n : ℕ, ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1) ≤
      (((n + 1 : ℕ) : ℝ)) ^ k / x ^ (n + 1) := fun n => by
    gcongr
    exact_mod_cast Nat.totient_le (n + 1)
  have h0 : ∀ n : ℕ, 0 ≤ ((Nat.totient (n + 1) : ℕ) : ℝ) ^ k / x ^ (n + 1) := fun n => by
    positivity
  have h1 := Summable.of_nonneg_of_le h0 hle h2
  exact ⟨h1, h2, Summable.tsum_le_tsum hle h1 h2⟩

end MO414497

theorem OMA.solution : type_of% @OMA.S_mo_414497.main := MO414497.solve
