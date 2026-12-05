import OMAReductions.R_oeis_a102084_R1
import Mathlib

/-! For even N, remove the contribution of proper prime powers in the binary
von Mangoldt correlation. A uniform lower bound above an explicit cutoff
and a finite prime-partner sieve below that cutoff suffice. -/

-- Credit: @kasugan0-haruka
open Finset Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction

namespace OMA.R_oeis_a102084_R1_H2_R1

/-- The von Mangoldt weight carried by proper prime powers. -/
private noncomputable def badWeight (k : ℕ) : ℝ := if ¬ k.Prime then Λ k else 0

private lemma badWeight_nonneg (k : ℕ) : 0 ≤ badWeight k := by
  unfold badWeight
  split <;> positivity

private lemma sum_badWeight (N : ℕ) :
    ∑ k ∈ range (N + 1), badWeight k = Chebyshev.psi N - Chebyshev.theta N := by
  have hr : range (N + 1) = insert 0 (Ioc 0 N) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  rw [hr, sum_insert (by simp), Chebyshev.psi_sub_theta_eq_sum_not_prime]
  simp [badWeight, sum_filter]

private lemma weight_le {k N : ℕ} (hk : k ≤ N) (hN : 1 ≤ N) :
    Λ k ≤ log N := by
  by_cases hz : k = 0
  · subst k
    simpa using log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  · exact vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
      (by exact_mod_cast hk))

/-- With no prime pair, at least one coordinate of each nonzero summand
is a proper prime power. Reflection bounds each coordinate by the same sum. -/
private lemma no_pair_bound (N : ℕ) (hN : 1 ≤ N)
    (hnone : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) :
    ∑ k ∈ range (N + 1), Λ k * Λ (N - k) ≤
      4 * sqrt N * (log N)^2 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog := log_nonneg hN'
  have term (k : ℕ) (hk : k ≤ N) :
      Λ k * Λ (N-k) ≤ (badWeight k + badWeight (N-k)) * log N := by
    by_cases hp : k.Prime
    · have hq : ¬ (N-k).Prime := fun h => hnone ⟨k, N-k, hp, h, by omega⟩
      simpa [badWeight, hp, hq, mul_comm] using
        mul_le_mul_of_nonneg_right (weight_le hk hN) (vonMangoldt_nonneg (n := N-k))
    · calc
        _ ≤ Λ k * log N := mul_le_mul_of_nonneg_left (weight_le (Nat.sub_le ..) hN)
          vonMangoldt_nonneg
        _ ≤ _ := by
          have he : badWeight k = Λ k := if_pos hp
          rw [he]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (badWeight_nonneg _)) hlog
  have href : (∑ k ∈ range (N+1), badWeight (N-k)) =
      ∑ k ∈ range (N+1), badWeight k := by
    simpa using sum_range_reflect badWeight (N+1)
  have herr := Chebyshev.psi_sub_theta_le hN'
  calc
    _ ≤ ∑ k ∈ range (N+1), (badWeight k + badWeight (N-k)) * log N :=
      sum_le_sum fun k hk => term k (by simpa using mem_range.mp hk)
    _ = ((Chebyshev.psi N - Chebyshev.theta N) +
        (Chebyshev.psi N - Chebyshev.theta N)) * log N := by
      rw [← sum_mul, sum_add_distrib, href, sum_badWeight]
    _ ≤ ((2 * sqrt N * log N) + (2 * sqrt N * log N)) * log N :=
      mul_le_mul_of_nonneg_right (add_le_add herr herr) hlog
    _ = _ := by ring

/-- Above 64^4 the proper-prime-power error is smaller than half the argument. -/
private lemma error_lt_half (x : ℝ) (hx : 64^4 ≤ x) :
    4 * sqrt x * (log x)^2 < x/2 := by
  have hx0 : 0 ≤ x := by linarith
  let y := sqrt (sqrt x)
  have hy : 64 ≤ y := by
    apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    norm_num at hx ⊢
    exact hx
  have hy0 : 0 < y := by linarith
  have hlog64 : log 64 < 5 := by
    have h := Real.log_two_lt_d9
    rw [show (64 : ℝ) = 2^6 by norm_num, log_pow]
    norm_num
    linarith
  have hquot := log_le_sub_one_of_pos (show 0 < y / 64 by positivity)
  rw [log_div hy0.ne' (by norm_num)] at hquot
  have hlogy : log y = log x / 4 := by
    dsimp [y]
    rw [log_sqrt (sqrt_nonneg _), log_sqrt hx0]
    ring
  have hlog : log x ≤ y/3 := by linarith
  have hlog0 : 0 ≤ log x := log_nonneg (by linarith)
  have hs : (log x)^2 ≤ (y/3)^2 := by gcongr
  have hy2 : y^2 = sqrt x := sq_sqrt (sqrt_nonneg _)
  have hs2 : (sqrt x)^2 = x := sq_sqrt hx0
  have hspos : 0 < sqrt x := sqrt_pos.2 (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left hs hspos.le, hy2, hs2,
    mul_pos hspos hspos, congrArg (fun z : ℝ => sqrt x * z) hy2]

/-- Below the analytic cutoff a finite sieve can certify a smaller prime
summand for each even integer in the remaining range. -/
def H1 : Prop := ∀ n : ℕ, 1001 < n → n ≤ 8388608 →
    ((range (n+1)).filter fun p => p.Prime ∧ (2*n-p).Prime).Nonempty

/-- A pointwise lower bound for the binary von Mangoldt correlation.
The sum includes proper prime powers in either coordinate. -/
def H2 : Prop := ∀ n : ℕ, 8388608 < n →
    (n : ℝ) ≤ ∑ k ∈ range (2*n+1), Λ k * Λ (2*n-k)

theorem main : H1 → H2 → OMA.R_oeis_a102084_R1.H2 := by
  intro hfinite hlarge n _ hn
  by_cases hcut : n ≤ 8388608
  · obtain ⟨p, hp⟩ := hfinite n hn hcut
    obtain ⟨hp', hprime, hother⟩ := mem_filter.mp hp
    refine ⟨p, 2*n-p, hprime, hother, ?_⟩
    have := mem_range.mp hp'
    omega
  · by_contra hnone
    have hbound := no_pair_bound (2*n) (by omega) hnone
    have hlow := hlarge n (by omega)
    have hsize : (64 : ℝ)^4 ≤ ((2*n : ℕ) : ℝ) := by
      norm_num
      exact_mod_cast (show 16777216 ≤ 2*n by omega)
    have hsmall := error_lt_half _ hsize
    have h := hlow.trans_lt (hbound.trans_lt hsmall)
    push_cast at h
    linarith

end OMA.R_oeis_a102084_R1_H2_R1
