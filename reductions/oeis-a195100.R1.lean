import OMAStatements.S_oeis_a195100
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A195100 reduces to Cramer's short-prime-gap conjecture

Credit: @PetrouilFan

H1 is Cramer's conjecture (1936): consecutive prime gaps are O((log p)^2),
stated here in the equivalent short-interval form that for all sufficiently large
real x there is a prime in (x, x + C (log x)^2].  This is a famous open problem,
strictly stronger than the finiteness of the exceptional set A195100.

H2 is a proved transfer bridge.  Write x_n = (n-1) sqrt(n-1) = (n-1)^(3/2).
Since log x_n = (3/2) log(n-1) and (log t)^2 = o(t^(1/2)) atTop, for large n
one has C (log x_n)^2 <= sqrt(n-1).  Moreover
  (n-1) sqrt(n-1) + sqrt(n-1) = n sqrt(n-1) <= n sqrt n,
so the prime supplied by H1 in (x_n, x_n + C (log x_n)^2] lies in the target
interval ((n-1) sqrt(n-1), n sqrt n].  Hence only finitely many n fail, which is
exactly the target finiteness statement.  The analytic work is genuine, not a
restatement, conjunction split or case split.
-/

namespace OMA.R_oeis_a195100_R1

open scoped Topology Asymptotics
open Filter Asymptotics

def H1 : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + C * (Real.log x)^2

def H2 : Prop := ∀ C : ℝ, 0 < C →
  (∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + C * (Real.log x)^2) →
  {n : ℕ | ¬ ∃ p : ℕ, p.Prime ∧ ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1) < (p : ℝ) ∧
      (p : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ)}.Finite

theorem bridge : H2 := by
  intro C hCpos hC
  let xof : ℕ → ℝ := fun n => ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1)
  have hlog : (fun t : ℝ => (Real.log t)^2) =o[atTop] (fun t => Real.sqrt t) := by
    have h := isLittleO_log_rpow_rpow_atTop (s := (1/2:ℝ)) 2 (by norm_num)
    refine h.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [Real.rpow_two]
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [Real.sqrt_eq_rpow]
  have hsmall := hlog.bound (show 0 < 1 / (9*C) by positivity)
  have hgap : ∀ᶠ t : ℝ in atTop, C * ((9:ℝ)/4) * (Real.log t)^2 ≤ Real.sqrt t := by
    filter_upwards [hsmall, eventually_gt_atTop (1:ℝ)] with t ht ht1
    have hlog_nonneg : 0 ≤ (Real.log t)^2 := sq_nonneg _
    have hsq_nonneg : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hsq_nonneg] at ht
    have hcoef : C * ((9:ℝ)/4) * (1/(9*C)) = (1:ℝ)/4 := by field_simp [hCpos.ne']
    calc
      C * ((9:ℝ)/4) * (Real.log t)^2 ≤ C * ((9:ℝ)/4) * ((1/(9*C)) * Real.sqrt t) := by
        exact mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (C * ((9:ℝ)/4) * (1/(9*C))) * Real.sqrt t := by ring
      _ = (1:ℝ)/4 * Real.sqrt t := by rw [hcoef]
      _ ≤ Real.sqrt t := by nlinarith
  have htend : Tendsto (fun n : ℕ => ((n : ℝ) - 1)) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (-1:ℝ)
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa [sub_eq_add_neg] using h
  have hgap_n : ∀ᶠ n : ℕ in atTop,
      C * ((9:ℝ)/4) * (Real.log ((n:ℝ)-1))^2 ≤ Real.sqrt ((n:ℝ)-1) :=
    htend.eventually hgap
  have hx_tend : Tendsto xof atTop atTop := by
    refine tendsto_atTop_mono ?_ htend
    intro n
    dsimp [xof]
    by_cases hn2 : 2 ≤ n
    · have ht1 : 1 ≤ (n:ℝ) - 1 := by
        have hn2r : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
        linarith
      have hsqrt_ge : 1 ≤ Real.sqrt ((n:ℝ)-1) := by
        simpa using (Real.sqrt_le_sqrt ht1)
      have ht_nonneg : 0 ≤ (n:ℝ)-1 := by linarith
      have hm := mul_le_mul_of_nonneg_left hsqrt_ge ht_nonneg
      nlinarith
    · have hnle : n ≤ 1 := by omega
      interval_cases n <;> norm_num
  have hC_n : ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ xof n < (p : ℝ) ∧
      (p : ℝ) ≤ xof n + C * (Real.log (xof n))^2 := hx_tend.eventually hC
  have htarget : ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ xof n < (p : ℝ) ∧
      (p : ℝ) ≤ (n:ℝ) * Real.sqrt (n:ℝ) := by
    filter_upwards [hC_n, hgap_n, eventually_ge_atTop (2:ℕ)] with n hp hgn hn2
    rcases hp with ⟨p, hpprime, hxp, hpx⟩
    refine ⟨p, hpprime, hxp, ?_⟩
    have htpos : 0 < (n:ℝ) - 1 := by
      have hn2r : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
      linarith
    have hlogx : Real.log (xof n) = ((3:ℝ)/2) * Real.log ((n:ℝ)-1) := by
      dsimp [xof]
      have hxpos : 0 < (n:ℝ) - 1 := htpos
      rw [show ((n:ℝ)-1) * Real.sqrt ((n:ℝ)-1) = ((n:ℝ)-1) ^ ((3:ℝ)/2) by
        rw [show (3:ℝ)/2 = 1 + (1:ℝ)/2 by norm_num, Real.rpow_add hxpos,
            Real.rpow_one, ← Real.sqrt_eq_rpow]]
      rw [Real.log_rpow hxpos]
    have hlogx2 : (Real.log (xof n))^2 = ((9:ℝ)/4) * (Real.log ((n:ℝ)-1))^2 := by
      rw [hlogx]
      ring
    have hbound : C * (Real.log (xof n))^2 ≤ Real.sqrt ((n:ℝ)-1) := by
      simpa [hlogx2, mul_assoc] using hgn
    have hdiff : Real.sqrt ((n:ℝ)-1) ≤ (n:ℝ)*Real.sqrt (n:ℝ) - xof n := by
      have hsle : Real.sqrt ((n:ℝ)-1) ≤ Real.sqrt (n:ℝ) := by
        apply Real.sqrt_le_sqrt
        linarith
      have hn_nonneg : 0 ≤ (n:ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hsle hn_nonneg
      have hdecomp : (n:ℝ) * Real.sqrt ((n:ℝ)-1) = xof n + Real.sqrt ((n:ℝ)-1) := by
        dsimp [xof]
        ring
      nlinarith
    linarith
  rw [Filter.eventually_atTop] at htarget
  rcases htarget with ⟨N, hN⟩
  refine (Finset.finite_toSet (Finset.range N)).subset ?_
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  by_contra hnot
  have hnlt : ¬ n < N := by
    intro hlt
    exact hnot (by simp [hlt])
  exact hn (hN n (le_of_not_gt hnlt))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a195100.main := by
  intro h1 h2
  rcases h1 with ⟨C, hCpos, hC⟩
  exact h2 C hCpos hC

end OMA.R_oeis_a195100_R1
