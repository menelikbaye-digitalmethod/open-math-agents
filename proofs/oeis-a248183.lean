import OMAStatements.S_oeis_a248183
import Mathlib.Tactic

open OMA.S_oeis_a248183

theorem OMA.solution : type_of% @OMA.S_oeis_a248183.main := by
  intro n hn
  have t : ∀ k, tail k < 1 / (n : ℚ) ^ 2 ↔ n ^ 2 < 2 * (k + 1) * (k + 2) := fun k => by
    have : tail k = 1 / (2 * ((k : ℚ) + 1) * (k + 2)) := by
      induction k with
      | zero => norm_num [tail]
      | succ k ih =>
        rw [tail, Finset.sum_range_succ, ← sub_sub, ← tail, ih]
        push_cast
        field_simp
        ring
    rw [this, div_lt_div_iff₀ (by positivity) (by positivity)]
    norm_cast
    simp
  have c : ∀ k, proposal n ≤ k ↔ n ^ 2 < 2 * (k + 1) * (k + 2) := fun k => by
    rw [show proposal n ≤ k ↔ Nat.sqrt (2 * n ^ 2 + 4) < 2 * k + 3 by unfold proposal; omega,
      Nat.sqrt_lt]
    obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' n <;> obtain ⟨v, rfl | rfl⟩ := Nat.even_or_odd' k <;>
      ring_nf <;> omega
  exact ⟨⟨Nat.pos_of_ne_zero fun h => by nlinarith [(c 0).1 h.le], (t _).2 ((c _).1 le_rfl)⟩,
    fun k hk => (c k).2 ((t k).1 hk.2)⟩
