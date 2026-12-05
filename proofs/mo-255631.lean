import OMAStatements.S_mo_255631
import Mathlib

open OMA.S_mo_255631

theorem split2 (g : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), g m = ∑ j ∈ Finset.range n, (g (2 * j) + g (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_255631.main := by
  intro f N hN
  simp_rw [Polynomial.bernoulli_eval_zero]
  set c : ℕ → ℝ := fun m => ((Polynomial.derivative)^[m] f).eval 0 with hcdef
  have hc : ∀ m, N ≤ m → c m = 0 := by
    intro m hm
    simp only [hcdef]
    rw [Polynomial.iterate_derivative_eq_zero (by omega)]
    simp
  set g : ℕ → ℝ := fun m => c m / ((m + 1).factorial : ℝ) * ((bernoulli (m + 1) : ℚ) : ℝ) with hg
  have hN0 : 0 < N := by omega
  have ext : ∑ m ∈ Finset.range N, g m = ∑ m ∈ Finset.range (2 * N), g m := by
    apply Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
    intro m hm hm'
    simp only [Finset.mem_range, not_lt] at hm hm'
    simp only [hg, hc m hm', zero_div, zero_mul]
  have hev : ∑ j ∈ Finset.range N, g (2 * j) = g 0 := by
    rw [Finset.sum_eq_single 0]
    · intro j _ hj
      simp only [hg]
      rw [bernoulli_eq_zero_of_odd ⟨j, rfl⟩ (by omega)]
      simp
    · intro h
      exact absurd (Finset.mem_range.mpr hN0) h
  have h0 : g 0 = - (c 0 / 2) := by
    simp only [hg, zero_add, bernoulli_one, Nat.factorial_one]
    push_cast
    ring
  have hodd : ∀ j, g (2 * j + 1) = ((bernoulli (2 * j + 2) : ℚ) : ℝ) / ((2 * j + 2).factorial : ℝ)
      * c (2 * j + 1) := by
    intro j
    simp only [hg]
    ring
  show -∑ m ∈ Finset.range N, g m = c 0 / 2 - _
  rw [ext, split2, Finset.sum_add_distrib, hev, h0]
  simp_rw [hodd]
  ring
