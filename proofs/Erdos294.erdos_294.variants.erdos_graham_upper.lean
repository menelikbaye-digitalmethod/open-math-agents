import FormalConjectures.ErdosProblems.«294»

/-!
Erdős–Graham: t(N) ≪ N / log N. Reused from the incumbent proof: the Bertrand prime `p` just above a constant times
`N / log N`; the assumption of a solution with least element `p`; `D = lcmUpto (N / p)`, with the Chebyshev bound
`psi_le_const_mul_self` and `psi_eq_log_lcmUpto`; the integer `A = ∑ p D / n` over the multiples `n` of `p`, the facts
`p ∣ A`, `0 < A`, `A ≤ (N / p) D` and hence the contradiction by size; the overall real-cast, floor and norm steps.
New here: `p ∣ A` is read off from the `p`-adic norm of `p D - ∑ p D / n` over the non-multiples (no auxiliary
product); the number of multiples comes from `Nat.Ioc_filter_dvd_card_eq_div`; and the size contradiction uses
`N < p (N / p + 1) ≤ (N / p + 1) D (N / p + 1) ≤ exp (10 (N / p)) ≤ N`, with constant 20 in place of 200.
-/

open Nat hiding log
open Filter Real Finset Chebyshev padicNorm

theorem OMA.solution : type_of% @Erdos294.erdos_294.variants.erdos_graham_upper := .of_bound 20 <| by
  filter_upwards [eventually_gt_atTop 1] with N i
  have i : (1 : ℝ) < N := mod_cast i
  have x := log_pos i
  have y := (one_le_div x).2 (log_le_self N.cast_nonneg)
  obtain ⟨p, q, l, r⟩ := exists_prime_lt_and_le_two_mul ⌊10 * (N / log N)⌋₊ (floor_pos.2 (by linarith)).ne'
  have := Fact.mk q
  suffices t : Erdos294.t N ≤ p by
    rify at t r
    rw [norm_natCast]
    linarith [le_norm_self (N / log N), floor_le (by linarith : 0 ≤ 10 * (N / log N))]
  refine Nat.sInf_le ⟨q.pos, fun ⟨s, o, h, e⟩ => ?_⟩
  have c := psi_le_const_mul_self (N / p).cast_nonneg
  grw [psi_eq_log_lcmUpto, Real.log_le_self (by simp : (0 : ℝ) ≤ 4)] at c
  set D := lcmUpto (N / p)
  have w := (nat_lt_one_iff (p := p) (p * D)).2 ⟨D, rfl⟩
  have g : p ∣ ∑ n ∈ s with p ∣ n, p * D / n := by
    rw [← nat_lt_one_iff, cast_sum, sum_congr rfl fun n a => (cast_div_charZero (m := p * D) (by
        simp at a
        exact (div_dvd_iff_dvd_mul a.2 q.pos).1 (dvd_lcm (by grind [Nat.div_pos, Nat.div_le_div_right, q.pos])))).trans (mul_one_div _ _).symm,
      (eq_sub_of_add_eq (sum_filter_add_sum_filter_not s (p ∣ ·) _) : _ = (_ : ℚ)), ← mul_sum s, e, mul_one]
    exact padicNorm.sub.trans_lt (max_lt w (sum_lt' (fun n a => by simp at a; simpa [-one_div, (nat_eq_one_iff n).2 a.2] using w) one_pos))
  have b : (N : ℝ) < ((N / p : ℕ) + 1) * D * ((N / p : ℕ) + 1) := mod_cast (lt_mul_div_succ N q.pos).trans_le (Nat.mul_le_mul_right _
    ((le_of_dvd (sum_pos_iff.2 ⟨p, by simp [o, q.pos, D, lcmUpto_pos]⟩) g).trans
      ((sum_le_card_nsmul _ _ D fun n a => Nat.div_le_of_le_mul (by gcongr; grind)).trans
      (Nat.mul_le_mul_right D (le_succ_of_le (Ioc_filter_dvd_card_eq_div N p ▸ card_le_card fun n _ => by grind [q.pos]))))))
  grw [add_one_le_exp, le_exp_log D, add_one_le_exp, ← exp_add, ← exp_add] at b
  linarith [(log_lt_iff_lt_exp (by linarith)).2 b, cast_div_le.trans ((div_le_iff₀ (mod_cast q.pos)).2 (by linarith [(div_lt_iff₀ x).1 (by linarith [lt_of_floor_lt l] : N / log N < p / 10)]) : (N / p : ℝ) ≤ log N / 10)]
