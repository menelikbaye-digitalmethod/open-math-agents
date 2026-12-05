import FormalConjectures.ErdosProblems.«539»

/-! For n ≥ 2 a positive anchor exists; equality of two cofactor pairs
then determines the common divisor and recovers the input.
Original formalization by @Genbox (#565); previous revisions by @Witek-ops,
@rodolfoquint, @jakearlen879, @jacklarmer and WZMStudio. SPDX-License-Identifier: Apache-2.0. -/

open Filter Finset Erdos539

theorem OMA.solution : type_of% @Erdos539.erdos_539.variants.sq_isBigO := by
  refine .of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [one_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
  apply Nat.le_of_ceil_le
  apply le_csSup
  · exact ⟨n * n, fun m hm => (hm (range n) (card_range n)).trans (card_image_le.trans (by simp))⟩
  · intro A hA
    obtain ⟨a, ha, ha0⟩ := exists_mem_ne (s := A) (by omega) 0
    let C := (A ×ˢ A).image fun (a, b) ↦ a / a.gcd b
    rw [Nat.ceil_le, Real.sqrt_le_left (by positivity)]
    have hc : #A ≤ #(C ×ˢ C) := by
      refine card_le_card_of_injOn (fun b => (a / a.gcd b, b / b.gcd a))
        (fun b hb => mk_mem_product (mem_image_of_mem _ (mk_mem_product ha hb))
          (mem_image_of_mem _ (mk_mem_product hb ha))) fun x _ y _ h => ?_
      have recover (t : ℕ) : t / t.gcd a * (a / (a / a.gcd t)) = t := by
        rw [Nat.div_div_self (Nat.gcd_dvd_left ..) ha0, Nat.gcd_comm a t, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
      simpa only [recover] using congrArg (fun p : ℕ × ℕ => p.2 * (a / p.1)) h
    rw [card_product, hA, ← pow_two] at hc
    exact_mod_cast hc
