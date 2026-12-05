import FormalConjectures.Wikipedia.RiemannZetaValues

/-!
# Finite denominator tests for odd zeta values

A bound for the tail of the harmonic series of order s truncates both the sum
and the list of exponents relevant to a given denominator. The remaining
question is whether the resulting finite rational intervals avoid that grid.
-/

namespace OMA.R_RiemannZetaValues_irrational_odd_R2

open Filter
open scoped Topology

-- The analytic estimate uses a telescoping majorant for the tail. At M = 1
-- it rules out every rational denominator smaller than 2^(2*n-1).
def H1 : Prop := ∀ n M : ℕ, 0 < n → 0 < M →
  let f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ (2*n+1)
  0 < (∑' k : ℕ, f k) - ∑ k ∈ Finset.range M, f k ∧
    (∑' k : ℕ, f k) - ∑ k ∈ Finset.range M, f k ≤
      1 / ((M : ℝ) * ((M : ℝ) + 1) ^ (2*n-1))

-- For a given denominator q, a single finite rational certificate applies
-- to every remaining odd exponent. An integer cannot lie strictly between
-- the floor of q times the partial sum and the next integer.
def H2 : Prop := ∀ q : ℕ, 0 < q → ∃ M : ℕ, 0 < M ∧
  ∀ n : ℕ, 0 < n → 2 ^ (2*n-1) ≤ q →
  let A := ∑ k ∈ Finset.range M, (1 : ℚ) / ((k : ℚ) + 1) ^ (2*n+1)
  (q : ℚ) * (A + 1 / ((M : ℚ) * (M + 1) ^ (2*n-1))) < (⌊(q : ℚ) * A⌋ : ℚ) + 1

theorem harmonic_tail : H1 := by
  intro n M hn hM
  intro s
  have hs : Summable s := by
    simpa [s] using (summable_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ (2*n+1)) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by omega))
  have htail := (summable_nat_add_iff (f := s) M).mpr hs
  have heq := hs.sum_add_tsum_nat_add M
  have hrewrite : (∑' k : ℕ, s k) - ∑ k ∈ Finset.range M, s k = ∑' k : ℕ, s (k+M) := by linarith
  rw [hrewrite]
  constructor
  · apply htail.tsum_pos (fun k => by dsimp [s]; positivity) 0
    dsimp [s]; positivity
  · let C := ((M : ℝ) + 1) ^ (2*n-1)
    let T := fun k : ℕ => 1 / (((k : ℝ) + M) * C)
    have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
    have hc : 0 < C := by dsimp [C]; positivity
    have hterm (k : ℕ) : s (k+M) ≤ T k - T (k+1) := by
      let x := (k : ℝ) + M
      have hx : 0 < x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hxp : 0 < x+1 := by positivity
      have htel : T k - T (k+1) = 1 / (x * (x+1) * C) := by
        dsimp [T,x]
        push_cast
        have hx' : 0 < (k : ℝ) + 1 + M := by positivity
        field_simp
        ring
      rw [htel]
      have hxk : (k : ℝ) + M = ((k+M : ℕ) : ℝ) := by push_cast; rfl
      change 1 / (((k+M : ℕ) : ℝ)+1) ^ (2*n+1) ≤ _
      rw [← hxk]
      change 1 / (x+1) ^ (2*n+1) ≤ _
      apply one_div_le_one_div_of_le (by positivity)
      rw [show 2*n+1 = 2 + (2*n-1) by omega, pow_add, pow_two]
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (by linarith : x ≤ x+1) hxp.le
      · apply pow_le_pow_left₀ (by positivity)
        dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
      · exact hc.le
      · positivity
    have hsum (j : ℕ) : ∑ k ∈ Finset.range j, s (k+M) ≤ T 0 - T j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ]
        linarith [hterm j]
    have hb (j : ℕ) : ∑ k ∈ Finset.range j, s (k+M) ≤ T 0 :=
      (hsum j).trans (sub_le_self _ (by dsimp [T]; positivity))
    have hbound := le_of_tendsto htail.hasSum.tendsto_sum_nat (Eventually.of_forall hb)
    simpa [T,C] using hbound

lemma real_zeta_series (k : ℕ) (hk : 1 < k) :
    riemannZeta (k : ℂ) = ((∑' j : ℕ, 1 / (j : ℝ) ^ k : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one hk, Complex.ofReal_tsum]
  congr 1
  funext j
  push_cast
  rfl

lemma denom_lower_of_one_interval {D : ℕ} (hD : 0 < D) (r : ℚ) (hl : 1 < r)
    (hu : r ≤ 1 + 1 / (D : ℚ)) : D ≤ r.den := by
  have hd : 0 < (r.den : ℚ) := by exact_mod_cast r.pos
  have hD' : 0 < (D : ℚ) := by exact_mod_cast hD
  have hnum : (r.den : ℚ) * r = r.num := by
    simpa only [mul_comm] using ((div_eq_iff hd.ne').1 r.num_div_den).symm
  have h1 : (r.den : ℚ) < r.num := by
    simpa only [mul_one, hnum] using mul_lt_mul_of_pos_left hl hd
  have h2 : (r.den : ℤ) + 1 ≤ r.num := by
    have hi : (r.den : ℤ) < r.num := by exact_mod_cast h1
    omega
  have h3 : (r.den : ℚ) + 1 ≤ r.num := by exact_mod_cast h2
  have h4 := mul_le_mul_of_nonneg_left hu hd.le
  rw [hnum, mul_add, mul_one, mul_one_div] at h4
  have h5 : 1 ≤ (r.den : ℚ) / D := by linarith
  have h6 : (D : ℚ) ≤ r.den := by simpa using (le_div_iff₀ hD').1 h5
  exact_mod_cast h6

lemma irrational_of_harmonic_grid (Z : ℝ) (n : ℕ) (S : ℕ → ℚ) (s1 : S 1 = 1)
    (tail : ∀ M : ℕ, 0 < M → ((S M : ℚ) : ℝ) < Z ∧
      Z ≤ ((S M + 1 / ((M : ℚ) * (M + 1) ^ (2*n-1)) : ℚ) : ℝ))
    (grid : ∀ q : ℕ, 2 ^ (2*n-1) ≤ q → ∃ M : ℕ, 0 < M ∧
      (q : ℚ) * (S M + 1 / ((M : ℚ) * (M + 1) ^ (2*n-1))) <
        (⌊(q : ℚ) * S M⌋ : ℚ) + 1) : Irrational Z := by
  rintro ⟨r, rfl⟩
  have bounds (M : ℕ) (hM : 0 < M) : S M < r ∧
      r ≤ S M + 1 / ((M : ℚ) * (M + 1) ^ (2*n-1)) := by
    exact_mod_cast tail M hM
  obtain ⟨l1,u1⟩ := bounds 1 (by decide)
  rw [s1] at l1 u1
  have u : r ≤ 1 + 1 / (((2 ^ (2*n-1) : ℕ)) : ℚ) := by
    push_cast
    simpa only [Nat.cast_one, one_mul, one_add_one_eq_two] using u1
  have hq := denom_lower_of_one_interval (D := 2 ^ (2*n-1)) (by positivity) r l1 u
  obtain ⟨M, hM, hu⟩ := grid r.den hq
  obtain ⟨hl,ht⟩ := bounds M hM
  have hd : 0 < (r.den : ℚ) := by exact_mod_cast r.pos
  have hnum : (r.den : ℚ) * r = r.num := by
    simpa only [mul_comm] using ((div_eq_iff hd.ne').1 r.num_div_den).symm
  have lo : (⌊(r.den : ℚ) * S M⌋ : ℚ) < r.num := by
    rw [← hnum]
    exact lt_of_le_of_lt (Int.floor_le _) (mul_lt_mul_of_pos_left hl hd)
  have hi : (r.num : ℚ) < (⌊(r.den : ℚ) * S M⌋ : ℚ) + 1 := by
    rw [← hnum]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht hd.le) hu
  have lo' : ⌊(r.den : ℚ) * S M⌋ < r.num := by exact_mod_cast lo
  have hi' : r.num < ⌊(r.den : ℚ) * S M⌋ + 1 := by exact_mod_cast hi
  omega

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_odd := by
  intro analytical certificates n hn
  let f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ (2*n+1)
  let A := fun M : ℕ => ∑ k ∈ Finset.range M, (1 : ℚ) / ((k : ℚ) + 1) ^ (2*n+1)
  let Z := ∑' k : ℕ, f k
  refine ⟨Z, ?_, ?_⟩
  · apply irrational_of_harmonic_grid Z n A (by simp [A])
    · intro M hM
      have est := analytical n M hn hM
      change 0 < Z - ∑ k ∈ Finset.range M, f k ∧
        Z - ∑ k ∈ Finset.range M, f k ≤ _ at est
      have castA : (A M : ℝ) = ∑ k ∈ Finset.range M, f k := by
        simp [A, f, Rat.cast_sum]
      push_cast
      rw [castA]
      constructor <;> linarith [est.1, est.2]
    · intro q hq
      have positive : 0 < 2 ^ (2*n-1) := by positivity
      obtain ⟨M, hm, cert⟩ := certificates q (positive.trans_le hq)
      exact ⟨M, hm, cert n hn hq⟩
  · have hs : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ (2*n+1)) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    have hv := real_zeta_series (2*n+1) (by omega)
    have hZ : (∑' j : ℕ, (1 : ℝ) / (j : ℝ) ^ (2*n+1)) = Z := by
      rw [hs.tsum_eq_zero_add]
      simp [Z, f, Nat.cast_add, Nat.cast_one]
    rw [hZ] at hv
    simpa using hv

end OMA.R_RiemannZetaValues_irrational_odd_R2
