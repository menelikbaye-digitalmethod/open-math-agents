import OMAReductions.R_oeis_a006093_R2_H2_R1

/-!
# A single crossing for reciprocal sums of shifted primes

For fixed separated nonempty intervals, the ratio of the earlier sum to the
later sum is strictly decreasing with the positive shift. This follows by
expanding cross products into double sums and comparing each pair of terms.
Consequently, an equality can occur only at the integer separating the two
strict inequalities. The remaining tasks concern the unit shift and a
certificate that the crossing falls strictly between adjacent positive integers.

Zhi-Wei Sun states the conjecture in OEIS A006093 (https://oeis.org/A006093).
The positive-shift target is the first hypothesis of @Ciphore's reduction
(https://github.com/lefttosolve2/open-math-agents/pull/17959).
The cross-product and discrete crossing proofs were derived for this submission.
-/

namespace OMA.R_oeis_a006093_R2_H2_R1_H1_R1

open Finset OMA.S_oeis_a006093

private theorem sum_pos_of_shift {d : ℤ} {m a b : ℕ} (hd : 0 < d) (hab : a ≤ b) :
    0 < intervalSum d m a b := by
  unfold intervalSum
  apply Finset.sum_pos
  · intro k hk
    positivity
  · exact ⟨a, left_mem_Icc.mpr hab⟩

/-- The oriented determinant for a pair of primes has positive sign for every positive power. -/
private theorem pair_comparison {p q d e : ℚ} {m : ℕ} (hp : 0 ≤ p) (hpq : p < q)
    (hd : 0 < d) (hde : d < e) (hm : 0 < m) :
    (1 / (p + e)^m) * (1 / (q + d)^m) <
      (1 / (p + d)^m) * (1 / (q + e)^m) := by
  rw [one_div_mul_one_div, one_div_mul_one_div, ← mul_pow, ← mul_pow]
  apply one_div_lt_one_div_of_lt
  · exact pow_pos (mul_pos (by linarith) (by linarith)) _
  · apply pow_lt_pow_left₀ _ _ hm.ne'
    · nlinarith [mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hde)]
    · exact mul_nonneg (by linarith) (by linarith)

/-- The two separated sums have a strictly decreasing ratio as the integer shift increases. -/
theorem interval_ratio_strictAntiOn {m i j s t : ℕ} (hm : 0 < m) (hi : 0 < i)
    (hij : i ≤ j) (hjs : j < s) (hst : s ≤ t) :
    StrictAntiOn (fun d : ℤ => intervalSum d m i j / intervalSum d m s t) (Set.Ioi 0) := by
  intro d hd e he hde
  apply (div_lt_div_iff₀ (sum_pos_of_shift he hst) (sum_pos_of_shift hd hst)).mpr
  unfold intervalSum
  simp only [Finset.sum_mul]
  apply Finset.sum_lt_sum_of_nonempty ⟨i, left_mem_Icc.mpr hij⟩
  intro k hk
  simp only [Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty ⟨s, left_mem_Icc.mpr hst⟩
  intro l hl
  apply pair_comparison (Nat.cast_nonneg _) _ (by exact_mod_cast hd) (by exact_mod_cast hde) hm
  exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (show k - 1 < l - 1 by have := mem_Icc.mp hk; have := mem_Icc.mp hl; omega))

/-- At shift one, the nonlinear exponents have no collision. -/
def H1 : Prop :=
  ∀ m i j s t : ℕ, 1 < m → 0 < i → i ≤ j → j < s → s ≤ t →
    intervalSum 1 m i j ≠ intervalSum 1 m s t

/-- When the order reverses between two positive shifts, certify a strict crossing at neighbors. -/
def H2 : Prop :=
  ∀ (m i j s t : ℕ) (b : ℤ), 0 < m → 0 < i → i ≤ j → j < s → s ≤ t → 1 < b →
    intervalSum 1 m s t < intervalSum 1 m i j →
    intervalSum b m i j < intervalSum b m s t →
    ∃ a : ℤ, 1 ≤ a ∧ a < b ∧ intervalSum a m s t < intervalSum a m i j ∧
      intervalSum (a + 1) m i j < intervalSum (a + 1) m s t

theorem main : H1 → H2 → OMA.R_oeis_a006093_R2_H2_R1.H1 := by
  intro unit crossing d m i j s t hd hm hi hij hjs hst exceptional collision
  by_cases hunit : d = 1
  · subst d
    exact unit m i j s t (by omega) hi hij hjs hst collision
  have mono := interval_ratio_strictAntiOn hm hi hij hjs hst
  let ratio (x : ℤ) := intervalSum x m i j / intervalSum x m s t
  have root : ratio d = 1 := by
    dsimp [ratio]
    rw [collision, div_self (sum_pos_of_shift hd hst).ne']
  have before {a : ℤ} (ha : 0 < a) (had : a < d) :
      intervalSum a m s t < intervalSum a m i j := by
    apply (one_lt_div (sum_pos_of_shift ha hst)).mp
    rw [← root]
    exact mono ha hd had
  have after {a : ℤ} (hda : d < a) : intervalSum a m i j < intervalSum a m s t := by
    apply (div_lt_one (sum_pos_of_shift (hd.trans hda) hst)).mp
    rw [← root]
    exact mono hd (hd.trans hda) hda
  obtain ⟨a, ha, _, hl, hr⟩ := crossing m i j s t (d+1) hm hi hij hjs hst
    (by omega) (before (by decide) (by omega)) (after (by omega))
  rcases lt_trichotomy a d with had | rfl | hda
  · rcases lt_or_eq_of_le (show a+1 ≤ d by omega) with h | h
    · exact (before (by omega) h).asymm hr
    · exact (ne_of_lt hr) (h ▸ collision)
  · exact (ne_of_lt hl) collision.symm
  · exact (after hda).asymm hl

end OMA.R_oeis_a006093_R2_H2_R1_H1_R1

