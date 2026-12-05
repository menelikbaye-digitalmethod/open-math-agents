import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-! Apply the Graham path-weight estimate to the rescaled balance, then retain
all terminals when undoing the common positive factor. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B B_nonneg)

private lemma cancelBalance {z x d y : ℚ} (hz : 0 < z) (hd : 0 ≤ d)
    (bal : (z+1)*256*x = 2*z*243*d)
    (est : 2 ≤ (1 + 1/z)*(256/243)*y) : x ≤ d*y := by
  field_simp [ne_of_gt hz] at est
  have scaled := mul_le_mul_of_nonneg_right est hd
  by_contra! bad
  have hstrict := mul_lt_mul_of_pos_left bad (by linarith : 0 < (z+1)*256)
  nlinarith only [bal,scaled,hstrict]

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro Q good bal
  let b := ∑ p ∈ Q, (p+1).factorization 2
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  have primes (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    have h := good p hp
    refine ⟨h.1, ?_, ?_⟩ <;> rintro rfl <;> exact h.2 (by decide)
  change (2^(b+7)+1) * ∏ p ∈ Q, (p+1) = 2^b * 243 * ∏ p ∈ Q, p at bal
  have E : (2^(b+7)+1)*256*∏ p ∈ Q, (p+1) = 2^(b+7+1)*243*∏ p ∈ Q,p := by
    calc
      _ = 256*((2^(b+7)+1)*∏ p ∈ Q, (p+1)) := by ring
      _ = _ := by rw [bal, show b+7+1 = b+8 by omega, pow_add]; ring
  have core (r : ℕ) (hr : r.Prime) (hd : r ∣ 243) : r ∈ ({3} : Finset ℕ) := by
    change r ∣ 3^5 at hd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨L,hL,hterminal,estimate⟩ := master_gen (fun p hp => ⟨(primes p hp).1,(primes p hp).2.1⟩)
    core (by decide) E B (fun p hp => ⟨one_add_le_B (primes p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  let T := Q.filter fun p => ∀ r ∈ Q, ¬r ∣ p+1
  have subset : L ⊆ T := by
    intro p hp
    refine mem_filter.mpr ⟨hL hp,fun r hr hd => ?_⟩
    have hr' := primes r hr
    exact hr'.2.2 (mem_singleton.mp (hterminal p hp r hr'.1 hr'.2.1 hd))
  have hb (p : ℕ) (hp : p ∈ Q) : 1 ≤ B p := by
    have hh : (2 : ℚ) ≤ p := by exact_mod_cast (primes p hp).1.two_le
    apply (le_div_iff₀ (by linarith : 0 < (p:ℚ)-1)).2
    linarith
  have extend : ∏ p ∈ L, B p ≤ ∏ p ∈ T, B p := prod_le_prod_of_subset_of_one_le subset
    (fun p hp => (zero_le_one.trans (hb p (hL hp))))
    (fun p hp _ => hb p (mem_filter.mp hp).1)
  have eqcast : ((2 : ℚ)^(b+7)+1)*256*(∏ p ∈ Q, ((p : ℚ)+1)) =
      2*(2:ℚ)^(b+7)*243*(∏ p ∈ Q, (p : ℚ)) := by
    rw [mul_comm 2 ((2 : ℚ)^(b+7)), ← pow_succ]
    have castE := congrArg (fun v : ℕ => (v : ℚ)) E
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_prod,Nat.cast_one,Nat.cast_ofNat] using castE
  have raw := cancelBalance (by positivity : 0 < (2 : ℚ)^(b+7))
    (Finset.prod_nonneg (fun (p : ℕ) (_ : p ∈ Q) => Nat.cast_nonneg (α := ℚ) p)) eqcast estimate
  have total := raw.trans (mul_le_mul_of_nonneg_left extend (Finset.prod_nonneg
    (fun (p : ℕ) (_ : p ∈ Q) => Nat.cast_nonneg (α := ℚ) p)))
  have tr : ((∏ p ∈ Q, ((p : ℚ)+1) : ℚ) : ℝ) ≤
      (((∏ p ∈ Q, (p : ℚ))*(∏ p ∈ T, B p) : ℚ) : ℝ) := by exact_mod_cast total
  push_cast at tr ⊢
  simpa only [T,B,Rat.cast_prod,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_natCast,Rat.cast_one] using tr
