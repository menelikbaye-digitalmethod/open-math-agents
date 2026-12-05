import OMAStatements.S_oeis_a192248
import Mathlib

noncomputable def OMA.u : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 => (1, 0, 1, 0)
  | n+1 => ((u n).2.1, (u n).1 + (u n).2.1,
      (u n).2.2.1 + OMA.S_oeis_a192248.c (n+2) * (u n).2.1,
      (u n).2.2.2 + OMA.S_oeis_a192248.c (n+2) * ((u n).1 + (u n).2.1))

set_option maxHeartbeats 4000000 in
open Polynomial OMA OMA.S_oeis_a192248 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192248.main := by
  have m : (X^2 - X - 1 : ℚ[X]).Monic := by monicity!
  have A (n : ℕ) : a (n+1) = (u n).2.2.1 := by
    have ⟨t, s, ht, hs⟩ : ∃ t s, (X:ℚ[X])^n = (X^2-X-1)*t + (C (u n).1 + C (u n).2.1 * X) ∧
        p n = (X^2-X-1)*s + (C (u n).2.2.1 + C (u n).2.2.2 * X) := by
      induction n with
      | zero => exact ⟨0, 0, by simp [u], by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨t, s, ht, hs⟩ := ih
        have ht' : (X:ℚ[X])^(n+1) = (X^2-X-1)*(X*t + C (u n).2.1) +
            (C (u n).2.1 + C ((u n).1 + (u n).2.1) * X) := by
          rw [pow_succ, ht]
          simp
          ring
        refine ⟨_, s + C (c (n+2)) * (X*t + C (u n).2.1), ht', ?_⟩
        rw [p, hs, ht']
        simp [u]
        ring
    rw [a, reduce, Nat.add_sub_cancel, hs, add_modByMonic, self_mul_modByMonic m,
      (modByMonic_eq_self_iff m).2 ((show degree _ ≤ 1 by compute_degree).trans_lt (by
        rw [show (X^2-X-1 : ℚ[X]).degree = 2 by compute_degree!]
        norm_num))]
    simp
  rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp), show ((PowerSeries.X - 1) *
    (PowerSeries.X^2+PowerSeries.X-1)^5 : PowerSeries ℚ) = PowerSeries.X^11+4*PowerSeries.X^10
    -15*PowerSeries.X^8-5*PowerSeries.X^7+26*PowerSeries.X^6+4*PowerSeries.X^5-25*PowerSeries.X^4
    +5*PowerSeries.X^3+10*PowerSeries.X^2-6*PowerSeries.X+1 by ring]
  ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_X,
    PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), A, u, c] <;> ring
