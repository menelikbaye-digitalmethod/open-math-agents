import OMAStatements.S_oeis_a192069
import Mathlib

def OMA.u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 1, 0)
  | n+1 => ((u n).2.1, (u n).1 + (u n).2.1, (u n).2.2.1 + (n+5).choose 4 * (u n).2.1,
      (u n).2.2.2 + (n+5).choose 4 * ((u n).1 + (u n).2.1))

set_option maxHeartbeats 4000000 in
open Polynomial OMA OMA.S_oeis_a192069 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192069.main := by
  have m : (X^2 - X - 1 : ℤ[X]).Monic := by monicity!
  have A (n : ℕ) : A192249 (n+1) = (u n).2.2.2 := by
    have ⟨t, s, ht, hs⟩ : ∃ t s, (X:ℤ[X])^n = (X^2-X-1)*t + (C (u n).1 + C (u n).2.1 * X) ∧
        p n = (X^2-X-1)*s + (C (u n).2.2.1 + C (u n).2.2.2 * X) := by
      induction n with
      | zero => exact ⟨0, 0, by simp [u], by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨t, s, ht, hs⟩ := ih
        have ht' : (X:ℤ[X])^(n+1) = (X^2-X-1)*(X*t + C (u n).2.1) +
            (C (u n).2.1 + C ((u n).1 + (u n).2.1) * X) := by
          rw [pow_succ, ht]
          simp
          ring
        refine ⟨_, s + C (((n+5).choose 4 : ℕ) : ℤ) * (X*t + C (u n).2.1), ht', ?_⟩
        rw [show p (n+1) = p n + C (((n+5).choose 4 : ℕ) : ℤ) * X^(n+1) from
          Finset.sum_range_succ _ _, hs, ht']
        simp [u]
        ring
    rw [A192249, reduce, Nat.add_sub_cancel, hs, add_modByMonic, self_mul_modByMonic m,
      (modByMonic_eq_self_iff m).2 (by
        rw [show (X^2-X-1 : ℤ[X]).degree = 2 by compute_degree!]
        compute_degree <;> norm_num)]
    simp [-eq_intCast, coeff_C]
  have A' (n : ℕ) (hn : 0 < n) : A192249 n = (u (n-1)).2.2.2 := by
    simpa [Nat.sub_add_cancel hn] using A (n-1)
  have q (n : ℕ) : (((n+4).choose 4 : ℕ) : ℚ) = (n+1)*(n+2)*(n+3)*(n+4)/24 := by
    norm_num [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right]
    ring
  ring_nf
  ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
  simp (disch := omega) [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mul_X_pow', mul_add,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C,
    ← map_ofNat (PowerSeries.C : ℚ →+* _), a, A', u, q] <;> ring
