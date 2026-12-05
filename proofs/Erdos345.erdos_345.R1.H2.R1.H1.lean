import OMAReductions.R_Erdos345_erdos_345_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
S3.4: a nonnegative cosine polynomial with decreasing integer coefficients.

This file independently formalizes the dyadic frequency construction of
Belov and Konyagin. The mathematical decomposition is also used by Howe,
Huffman, Kohlmeyer, and Kruer in their work on Erdos problem 345.
The explicit prime estimates, summability, positivity, coefficient bound,
and conversion to an exact prescribed coefficient sum are proved below.
-/

noncomputable section S304_Shared

/-
An independent formalization of the dyadic sine construction of Belov and Konyagin.
The mathematical construction is also described in the work of Will Howe,
Grant Huffman, Jensen Kohlmeyer, and Liam Kruer on Erdős problem 345.
-/

namespace S304

noncomputable def mult (j : ℕ) : ℕ := 1 + ⌊Real.log ((j : ℝ) + 1)⌋₊

def primes (j : ℕ) : Finset ℕ := (Nat.primesLE (512 * (j + 1) ^ 2)).erase 2

noncomputable def block (p v : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (p * v),
    Real.sin ((2 * (i : ℝ) + 1) * (Real.pi * t / (2 * (p : ℝ))))

noncomputable def level (j : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ primes j, block p (mult j) (x / (2 : ℝ) ^ j)

noncomputable def total (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x) + ∑' j, level j x

abbrev LevelIndex (j : ℕ) := Σ p : primes j, Fin ((p : ℕ) * mult j)

abbrev Family := Unit ⊕ (Σ j : ℕ, LevelIndex j)

noncomputable def freq : Family → ℝ
  | Sum.inl _ => 1
  | Sum.inr a =>
    (2 * (a.2.2 : ℝ) + 1) / ((2 : ℝ) ^ (a.1 + 1) * (a.2.1 : ℕ))

noncomputable def budget (N : ℕ) : ℝ := ∑' a, min 1 ((N : ℝ) * freq a)

end S304

end S304_Shared

noncomputable section S304_Basic

namespace S304

lemma mult_pos (j : ℕ) : 0 < mult j := by
  unfold mult
  omega

lemma mult_real_le (j : ℕ) :
    (mult j : ℝ) ≤ 1 + Real.log ((j : ℝ) + 1) := by
  have h := Nat.floor_le (Real.log_nonneg (show (1 : ℝ) ≤ (j : ℝ) + 1 by
    have := Nat.cast_nonneg (α := ℝ) j
    linarith))
  simpa only [mult, Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_left h 1

lemma mult_le_succ (j : ℕ) : mult j ≤ j + 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (j : ℝ) + 1 by positivity)
  have hm := mult_real_le j
  have : (mult j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

lemma mult_le_pow (j : ℕ) : mult j ≤ 2 ^ j :=
  (mult_le_succ j).trans (Nat.succ_le_iff.mpr Nat.lt_two_pow_self)

lemma mult_zero : mult 0 = 1 := by simp [mult]

lemma mult_mono : Monotone mult := by
  intro i j hij
  unfold mult
  exact Nat.add_le_add_left (Nat.floor_mono (Real.log_le_log (by positivity)
    (by exact_mod_cast (show i + 1 ≤ j + 1 by omega)))) 1

lemma prime_mem {j p : ℕ} (h : p ∈ primes j) :
    p.Prime ∧ 3 ≤ p ∧ p ≤ 512 * (j + 1) ^ 2 := by
  obtain ⟨hne, hp⟩ := Finset.mem_erase.mp h
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
  exact ⟨hprime, by have := hprime.two_le; omega, hle⟩

lemma scale_log (j : ℕ) :
    Real.log ((512 * (j + 1) ^ 2 : ℕ) : ℝ) =
      9 * Real.log 2 + 2 * Real.log ((j : ℝ) + 1) := by
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have : Real.log (512 : ℝ) = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
    norm_num
  simpa using this

lemma twice_mult_le_log (j : ℕ) :
    2 * (mult j : ℝ) ≤ Real.log ((512 * (j + 1) ^ 2 : ℕ) : ℝ) := by
  rw [scale_log]
  have := mult_real_le j
  linarith [Real.log_two_gt_d9]

lemma log_le_fourteen_mult (j : ℕ) :
    Real.log ((512 * (j + 1) ^ 2 : ℕ) : ℝ) ≤ 14 * (mult j : ℝ) := by
  rw [scale_log]
  have hfloor := Nat.lt_floor_add_one (Real.log ((j : ℝ) + 1))
  have hpos : (1 : ℝ) ≤ mult j := by exact_mod_cast mult_pos j
  change _ < _ at hfloor
  have : Real.log ((j : ℝ) + 1) < (mult j : ℝ) := by
    simpa [mult, Nat.cast_add, add_comm] using hfloor
  nlinarith [Real.log_two_lt_d9]

end S304

end S304_Basic

noncomputable section S304_TrigBlocks

namespace S304

noncomputable def oddSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, Real.sin ((2 * (k : ℝ) + 1) * x)

lemma oddSum_identity (n : ℕ) (x : ℝ) :
    Real.sin x * oddSum n x = Real.sin ((n : ℝ) * x) ^ 2 := by
  have h := Real.sin_mul_sum_sin n (2 * x) x
  convert h using 1 <;> try ring
  · congr 1
    unfold oddSum
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    ring

lemma oddSum_abs (n : ℕ) (x : ℝ) : |oddSum n x| ≤ (n : ℝ) := by
  unfold oddSum
  calc
    |∑ k ∈ Finset.range n, Real.sin ((2 * (k : ℝ) + 1) * x)| ≤
        ∑ k ∈ Finset.range n, |Real.sin ((2 * (k : ℝ) + 1) * x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
      Finset.sum_le_sum (fun _ _ => Real.abs_sin_le_one _)
    _ = (n : ℝ) := by simp

lemma oddSum_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    0 ≤ oddSum n x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, oddSum]
  rcases hxpi.eq_or_lt with hpi | hpi
  · subst x
    unfold oddSum
    apply Finset.sum_nonneg
    intro k hk
    have he : (2 * (k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [he, Real.sin_nat_mul_pi]
  · have hs := Real.sin_pos_of_pos_of_lt_pi h hpi
    exact nonneg_of_mul_nonneg_right (by rw [oddSum_identity]; positivity) hs

lemma oddSum_small (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 < x)
    (hsmall : (n : ℝ) * x ≤ Real.pi / 2) :
    4 / Real.pi ^ 2 * (n : ℝ) ^ 2 * x ≤ oddSum n x := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnx : 0 ≤ (n : ℝ) * x := by positivity
  have hxp : x < Real.pi := by nlinarith [Real.pi_pos]
  have hnons := oddSum_nonneg n hx.le hxp.le
  have hsin := Real.mul_le_sin hnx hsmall
  have hsq := pow_le_pow_left₀ (show 0 ≤ 2 / Real.pi * ((n : ℝ) * x) by positivity) hsin 2
  have hprod := mul_le_mul_of_nonneg_right (Real.sin_le hx.le) hnons
  rw [oddSum_identity] at hprod
  have heq : (2 / Real.pi * ((n : ℝ) * x)) ^ 2 =
      (4 / Real.pi ^ 2 * (n : ℝ) ^ 2 * x) * x := by ring
  rw [heq] at hsq
  exact (mul_le_mul_iff_of_pos_right hx).mp (hsq.trans (by simpa [mul_comm] using hprod))

lemma oddSum_reciprocal (n : ℕ) {x : ℝ} (hx : Real.sin x ≠ 0) :
    |oddSum n x| ≤ 1 / |Real.sin x| := by
  apply (le_div_iff₀ (abs_pos.mpr hx)).mpr
  calc
    |oddSum n x| * |Real.sin x| = |Real.sin x * oddSum n x| := by rw [abs_mul]; ring
    _ = Real.sin ((n : ℝ) * x) ^ 2 := by rw [oddSum_identity, abs_of_nonneg (sq_nonneg _)]
    _ ≤ 1 := Real.sin_sq_le_one _

lemma block_eq_oddSum (p v : ℕ) (t : ℝ) :
    block p v t = oddSum (p * v) (Real.pi * t / (2 * (p : ℝ))) := rfl

lemma block_abs_le (p v : ℕ) (t : ℝ) : |block p v t| ≤ (p : ℝ) * v := by
  simpa [block_eq_oddSum] using oddSum_abs (p * v) (Real.pi * t / (2 * (p : ℝ)))

lemma block_nonneg (p v : ℕ) (hp : 0 < p) {t : ℝ}
    (ht : 0 ≤ t) (htp : t ≤ 2 * (p : ℝ)) : 0 ≤ block p v t := by
  rw [block_eq_oddSum]
  apply oddSum_nonneg _ (by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 2 * (p : ℝ))).mpr
  nlinarith [Real.pi_pos]

lemma block_small_lower (p v : ℕ) (hp : 0 < p) (hv : 0 < v) {t : ℝ}
    (ht : 0 < t) (hvt : (v : ℝ) * t ≤ 1) :
    2 / Real.pi * (v : ℝ) ^ 2 * (p : ℝ) * t ≤ block p v t := by
  have hpR : (p : ℝ) ≠ 0 := by positivity
  have he : ((p * v : ℕ) : ℝ) * (Real.pi * t / (2 * (p : ℝ))) =
      Real.pi / 2 * ((v : ℝ) * t) := by push_cast; field_simp
  have hb := oddSum_small (p * v) (Nat.mul_pos hp hv)
    (show 0 < Real.pi * t / (2 * (p : ℝ)) by positivity)
    (show ((p * v : ℕ) : ℝ) * (Real.pi * t / (2 * (p : ℝ))) ≤ Real.pi / 2 by
      rw [he]
      nlinarith [Real.pi_pos])
  rw [← block_eq_oddSum] at hb
  convert hb using 1
  push_cast
  field_simp
  <;> ring

lemma block_inv_sin (p v : ℕ) (t : ℝ)
    (h : Real.sin (Real.pi * t / (2 * (p : ℝ))) ≠ 0) :
    |block p v t| ≤ 1 / |Real.sin (Real.pi * t / (2 * (p : ℝ)))| :=
  oddSum_reciprocal (p * v) h

lemma odd_integer_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1)) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma block_abs_linear (p v : ℕ) (hp : 0 < p) (t : ℝ) :
    |block p v t| ≤ Real.pi / 2 * (p : ℝ) * (v : ℝ) ^ 2 * |t| := by
  have hpR : (p : ℝ) ≠ 0 := by positivity
  calc
    |block p v t| ≤ ∑ k ∈ Finset.range (p * v),
        |Real.sin ((2 * (k : ℝ) + 1) * (Real.pi * t / (2 * (p : ℝ))))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (p * v),
        (2 * (k : ℝ) + 1) * (Real.pi * |t| / (2 * (p : ℝ))) := by
      apply Finset.sum_le_sum
      intro k hk
      simpa [abs_mul, abs_div, abs_of_nonneg (show 0 ≤ 2 * (k : ℝ) + 1 by positivity),
        abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)] using
        (Real.abs_sin_le_abs (x := (2 * (k : ℝ) + 1) * (Real.pi * t / (2 * (p : ℝ)))))
    _ = Real.pi / 2 * (p : ℝ) * (v : ℝ) ^ 2 * |t| := by
      rw [← Finset.sum_mul, odd_integer_sum]
      push_cast
      field_simp
      <;> ring

end S304

end S304_TrigBlocks

noncomputable section S304_PrimeEstimates

open Finset

namespace S304

lemma log_four_le : Real.log 4 ≤ (3 : ℝ) / 2 := by
  have h := Real.log_two_lt_d9
  have he : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

lemma log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs := Real.sqrt_pos.mpr hx
  have hl := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at hl
  linarith

lemma pi_upper (N : ℕ) (hN : 2 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤ 5 * N / Real.log N := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN'
  have h := Chebyshev.pi_le_log4_mul_div (x := (N : ℝ)) hN'
  rw [Nat.floor_natCast, Real.log_sqrt (Nat.cast_nonneg N)] at h
  have hlogbound := log_le_two_sqrt (N : ℝ) (by positivity)
  have hs := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmul := mul_le_mul_of_nonneg_left hlogbound (Real.sqrt_nonneg (N : ℝ))
  have hprod : (Nat.primeCounting N : ℝ) * Real.log N ≤
      (2 * Real.log 4 + 2) * N := by
    have h' := mul_le_mul_of_nonneg_right h hlog.le
    have he : (Real.log 4 * (N : ℝ) / (Real.log N / 2) + Real.sqrt N) * Real.log N =
        2 * Real.log 4 * N + Real.sqrt N * Real.log N := by field_simp
    rw [he] at h'
    nlinarith
  apply (le_div_iff₀ hlog).mpr
  nlinarith [mul_le_mul_of_nonneg_right log_four_le (Nat.cast_nonneg (α := ℝ) N)]

lemma log_div_sqrt_large (x : ℝ) (hx : 16384 ≤ x) :
    Real.log x ≤ (5 / 64 : ℝ) * Real.sqrt x := by
  have hlog : Real.log (16384 : ℝ) = 14 * Real.log 2 := by
    rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]
    norm_num
  have hexp : Real.exp 2 ≤ (16384 : ℝ) := by
    apply (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 16384)).mp
    rw [hlog]
    linarith [Real.log_two_gt_d9]
  have hanti := Real.log_div_sqrt_antitoneOn hexp (hexp.trans hx) hx
  change Real.log x / Real.sqrt x ≤ Real.log 16384 / Real.sqrt 16384 at hanti
  have hs : Real.sqrt (16384 : ℝ) = 128 := by norm_num
  rw [hs, hlog] at hanti
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  apply (div_le_iff₀ hsq).mp
  apply hanti.trans
  linarith [Real.log_two_lt_d9]

lemma theta_large_lower (N : ℕ) (hN : 16384 ≤ N) :
    (N : ℝ) / 2 ≤ Chebyshev.theta N := by
  have hN' : (16384 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : (0 : ℝ) < N := by positivity
  have hsqrt : (128 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
    norm_num
    exact hN
  have hs := Real.sq_sqrt (Nat.cast_nonneg N)
  have hlog := log_div_sqrt_large N hN'
  have hlogplus : Real.log ((N : ℝ) + 1) ≤ Real.sqrt N := by
    calc
      _ ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 2 + Real.log N := Real.log_mul (by norm_num) hx.ne'
      _ ≤ Real.sqrt N := by linarith [Real.log_two_lt_d9]
  have hsqrtbound : Real.sqrt N ≤ (N : ℝ) / 128 := by nlinarith
  have hterm : 2 * Real.sqrt N * Real.log N ≤ (5 / 32 : ℝ) * N := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (N : ℝ))]
  have hcheb := Chebyshev.theta_ge N
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmain := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) N)
  nlinarith

theorem odd_prime_mass_lower (N : ℕ) (hN : 16384 ≤ N) :
    (N : ℝ) ^ 2 / (25 * Real.log N) ≤
      ∑ p ∈ (Nat.primesLE N).erase 2, (p : ℝ) := by
  classical
  let s := Nat.primesLE N
  let b := s.filter (fun p : ℕ => ¬ (p : ℝ) ≤ (N : ℝ) / 6)
  have hN' : (16384 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hsmall : s.filter (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) / 6) =
      Nat.primesLE ⌊(N : ℝ) / 6⌋₊ := by
    ext p
    simp only [s, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hpN, hpp⟩, hp⟩
      exact ⟨Nat.le_floor hp, hpp⟩
    · rintro ⟨hp, hpp⟩
      have hp' : (p : ℝ) ≤ (N : ℝ) / 6 :=
        (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))
      exact ⟨⟨by exact_mod_cast (show (p : ℝ) ≤ N by linarith), hpp⟩, hp'⟩
  have hpart := Finset.sum_filter_add_sum_filter_not s
    (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) / 6) (fun p => Real.log p)
  rw [hsmall, ← Chebyshev.theta_eq_sum_primesLE] at hpart
  change Chebyshev.theta ((N : ℝ) / 6) + (∑ p ∈ b, Real.log p) =
    ∑ p ∈ Nat.primesLE N, Real.log p at hpart
  rw [← Chebyshev.theta_eq_sum_primesLE_log] at hpart
  have htheta := theta_large_lower N hN
  have hsmalltheta : Chebyshev.theta ((N : ℝ) / 6) ≤ (N : ℝ) / 4 := by
    have ht := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ) / 6) (by positivity)
    have hl := mul_le_mul_of_nonneg_right log_four_le (show (0 : ℝ) ≤ (N : ℝ) / 6 by positivity)
    linarith
  have hbiglog : (∑ p ∈ b, Real.log p) ≤ (b.card : ℝ) * Real.log N := by
    calc
      _ ≤ ∑ _p ∈ b, Real.log (N : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpN, hpp⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
        apply Real.log_le_log (by exact_mod_cast hpp.pos)
        exact_mod_cast hpN
      _ = _ := by simp
  have hbsub : b ⊆ (Nat.primesLE N).erase 2 := by
    intro p hp
    obtain ⟨hps, hp⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_erase.mpr
    refine ⟨?_, hps⟩
    intro he
    subst p
    norm_num at hp
    linarith
  have hmass : (N : ℝ) / 6 * (b.card : ℝ) ≤
      ∑ p ∈ (Nat.primesLE N).erase 2, (p : ℝ) := by
    calc
      _ = ∑ _p ∈ b, (N : ℝ) / 6 := by simp [mul_comm]
      _ ≤ ∑ p ∈ b, (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hbsub (fun _ _ _ => by positivity)
  have hc : (N : ℝ) / 4 ≤ (b.card : ℝ) * Real.log N := by linarith
  have hc' := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ (N : ℝ) / 6 by positivity)
  have hm' := mul_le_mul_of_nonneg_right hmass hlog.le
  apply (div_le_iff₀ (by positivity : 0 < 25 * Real.log (N : ℝ))).mpr
  nlinarith [sq_nonneg (N : ℝ)]

lemma prime_weight_le (A p : ℕ) (hA : 4 ≤ A) (hp : 2 ≤ p) (hpA : p ≤ A) :
    (p : ℝ) ≤ (2 * A / Real.log A) * Real.log p := by
  have hA' : (4 : ℝ) ≤ A := by exact_mod_cast hA
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpA' : (p : ℝ) ≤ A := by exact_mod_cast hpA
  have hA0 : (0 : ℝ) < A := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hlA : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hlp : (1 / 2 : ℝ) ≤ Real.log p := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp'
    linarith [Real.log_two_gt_d9]
  have hr := Real.log_le_sub_one_of_pos (div_pos hA0 hp0)
  rw [Real.log_div hA0.ne' hp0.ne'] at hr
  have hr' := mul_le_mul_of_nonneg_right hr hp0.le
  have he : ((A : ℝ) / p - 1) * p = A - p := by field_simp
  rw [he] at hr'
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hlA).mpr
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * A - p by linarith)
    (show 0 ≤ Real.log (p : ℝ) - 1 / 2 by linarith)]

lemma sum_log_primes_dvd_le (P : Finset ℕ) (n : ℤ) (t : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hdiv : ∀ p ∈ P, (p : ℤ) ∣ n)
    (hn : n ≠ 0) (ht : |(n : ℝ)| ≤ t) :
    (∑ p ∈ P, Real.log p) ≤ Real.log t := by
  have hnabs : n.natAbs ≠ 0 := by simpa using hn
  have hsub : P ⊆ n.natAbs.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hp, Int.natCast_dvd.mp (hdiv p hp), hnabs⟩
  have hd : (∏ p ∈ P, p) ∣ n.natAbs :=
    (Finset.prod_dvd_prod_of_subset P n.natAbs.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd n.natAbs)
  have hle : (∏ p ∈ P, p) ≤ n.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hnabs) hd
  have hprod0 : (0 : ℝ) < ∏ p ∈ P, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).pos
  calc
    (∑ p ∈ P, Real.log p) = Real.log (∏ p ∈ P, (p : ℝ)) :=
      (Real.log_prod (fun p hp => by exact_mod_cast (hP p hp).ne_zero)).symm
    _ ≤ Real.log (n.natAbs : ℝ) := Real.log_le_log hprod0 (by
      rw [← Nat.cast_prod]
      exact_mod_cast hle)
    _ ≤ Real.log t := by
      apply Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hnabs))
      simpa only [Nat.cast_natAbs, Int.cast_abs] using ht

noncomputable def nearestDistance (p : ℕ) (t : ℝ) : ℝ :=
  |t / 2 - (p : ℝ) * round (t / (2 * (p : ℝ)))|

noncomputable def distanceBin (p : ℕ) (t : ℝ) : ℕ := ⌊nearestDistance p t⌋₊

lemma nearestDistance_nonneg (p : ℕ) (t : ℝ) : 0 ≤ nearestDistance p t := abs_nonneg _

lemma nearestDistance_eq (p : ℕ) (t : ℝ) (hp : 0 < p) :
    nearestDistance p t = (p : ℝ) * |t / (2 * (p : ℝ)) - round (t / (2 * (p : ℝ)))| := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  calc
    nearestDistance p t =
        |(p : ℝ) * (t / (2 * (p : ℝ)) - round (t / (2 * (p : ℝ))))| := by
      unfold nearestDistance
      congr 1
      field_simp
    _ = _ := by rw [abs_mul, abs_of_pos hp']

lemma nearestDistance_le (p : ℕ) (t : ℝ) (hp : 0 < p) :
    nearestDistance p t ≤ (p : ℝ) / 2 := by
  rw [nearestDistance_eq p t hp]
  have h := mul_le_mul_of_nonneg_left (abs_sub_round (t / (2 * (p : ℝ))))
    (Nat.cast_nonneg (α := ℝ) p)
  simpa only [mul_one_div] using h

lemma distanceBin_le (p : ℕ) (t : ℝ) (hp : 0 < p) : distanceBin p t ≤ p := by
  have h := (Nat.floor_le (nearestDistance_nonneg p t)).trans (nearestDistance_le p t hp)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h' : (distanceBin p t : ℝ) ≤ p := by dsimp only [distanceBin]; linarith
  exact_mod_cast h'

lemma distanceBin_divides_plus (p : ℕ) (t : ℝ) (j : ℕ)
    (hj : distanceBin p t = j)
    (hs : 0 ≤ t / 2 - (p : ℝ) * round (t / (2 * (p : ℝ)))) :
    (p : ℤ) ∣ ⌊t / 2⌋ - (j : ℤ) := by
  let m : ℤ := round (t / (2 * (p : ℝ)))
  have hf : ⌊nearestDistance p t⌋ = (j : ℤ) := by
    rw [← Int.natCast_floor_eq_floor (nearestDistance_nonneg p t)]
    exact_mod_cast hj
  rw [nearestDistance, abs_of_nonneg hs] at hf
  have he : t / 2 - (p : ℝ) * (m : ℝ) = t / 2 - ((p : ℤ) * m : ℤ) := by push_cast; rfl
  change ⌊t / 2 - (p : ℝ) * (m : ℝ)⌋ = (j : ℤ) at hf
  rw [he, Int.floor_sub_intCast] at hf
  exact ⟨m, by omega⟩

lemma distanceBin_divides_minus (p : ℕ) (t : ℝ) (j : ℕ)
    (hj : distanceBin p t = j)
    (hs : t / 2 - (p : ℝ) * round (t / (2 * (p : ℝ))) ≤ 0) :
    (p : ℤ) ∣ ⌊-t / 2⌋ - (j : ℤ) := by
  let m : ℤ := round (t / (2 * (p : ℝ)))
  have hf : ⌊nearestDistance p t⌋ = (j : ℤ) := by
    rw [← Int.natCast_floor_eq_floor (nearestDistance_nonneg p t)]
    exact_mod_cast hj
  rw [nearestDistance, abs_of_nonpos hs] at hf
  have he : -(t / 2 - (p : ℝ) * (m : ℝ)) = -t / 2 + ((p : ℤ) * m : ℤ) := by push_cast; ring
  change ⌊-(t / 2 - (p : ℝ) * (m : ℝ))⌋ = (j : ℤ) at hf
  rw [he, Int.floor_add_intCast] at hf
  refine ⟨-m, ?_⟩
  rw [mul_neg]
  omega

lemma sum_log_distanceBin (P : Finset ℕ) (t : ℝ) (j : ℕ) (ht : 1 < t)
    (hP : ∀ p ∈ P, p.Prime) (hpt : ∀ p ∈ P, (p : ℝ) < t / 2)
    (hj : ∀ p ∈ P, distanceBin p t = j) :
    (∑ p ∈ P, Real.log p) ≤ 2 * Real.log t := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.log_nonneg ht.le)
  obtain ⟨p, hp⟩ := hne
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have hpt' := hpt p hp
  have ht4 : 4 < t := by linarith
  have hjt : (j : ℝ) < t / 4 := by
    have hfloor := Nat.floor_le (nearestDistance_nonneg p t)
    change (distanceBin p t : ℝ) ≤ nearestDistance p t at hfloor
    rw [hj p hp] at hfloor
    have hd := nearestDistance_le p t (hP p hp).pos
    linarith
  let nplus : ℤ := ⌊t / 2⌋ - j
  let nminus : ℤ := ⌊-t / 2⌋ - j
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hfp := Int.floor_le (t / 2)
  have hfp' := Int.lt_floor_add_one (t / 2)
  have hfm := Int.floor_le (-t / 2)
  have hfm' := Int.lt_floor_add_one (-t / 2)
  have hnp : 0 < (nplus : ℝ) := by dsimp only [nplus]; push_cast; linarith
  have hnm : (nminus : ℝ) < 0 := by dsimp only [nminus]; push_cast; linarith
  have hnpt : |(nplus : ℝ)| ≤ t := by
    rw [abs_of_pos hnp]
    dsimp only [nplus]
    push_cast
    linarith
  have hnmt : |(nminus : ℝ)| ≤ t := by
    rw [abs_of_neg hnm]
    dsimp only [nminus]
    push_cast
    linarith
  let side := fun p : ℕ => 0 ≤ t / 2 - (p : ℝ) * round (t / (2 * (p : ℝ)))
  have hplus : (∑ q ∈ P.filter side, Real.log q) ≤ Real.log t := by
    apply sum_log_primes_dvd_le _ nplus t
    · intro q hq
      exact hP q (Finset.mem_filter.mp hq).1
    · intro q hq
      exact distanceBin_divides_plus q t j (hj q (Finset.mem_filter.mp hq).1)
        (Finset.mem_filter.mp hq).2
    · exact_mod_cast hnp.ne'
    · exact hnpt
  have hminus : (∑ q ∈ P.filter (fun q => ¬ side q), Real.log q) ≤ Real.log t := by
    apply sum_log_primes_dvd_le _ nminus t
    · intro q hq
      exact hP q (Finset.mem_filter.mp hq).1
    · intro q hq
      exact distanceBin_divides_minus q t j (hj q (Finset.mem_filter.mp hq).1)
        (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hq).2))
    · exact_mod_cast hnm.ne
    · exact hnmt
  have hsplit := Finset.sum_filter_add_sum_filter_not P side (fun p => Real.log p)
  linarith

lemma sum_distanceBin_weight (P : Finset ℕ) (A j : ℕ) (t : ℝ) (hA : 4 ≤ A) (ht : 1 < t)
    (hP : ∀ p ∈ P, p.Prime) (hpA : ∀ p ∈ P, p ≤ A)
    (hpt : ∀ p ∈ P, (p : ℝ) < t / 2) (hj : ∀ p ∈ P, distanceBin p t = j) :
    (∑ p ∈ P, (p : ℝ)) ≤ (4 * A / Real.log A) * Real.log t := by
  have hlA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  calc
    (∑ p ∈ P, (p : ℝ)) ≤ ∑ p ∈ P, (2 * A / Real.log A) * Real.log p :=
      Finset.sum_le_sum fun p hp => prime_weight_le A p hA (hP p hp).two_le (hpA p hp)
    _ = (2 * A / Real.log A) * ∑ p ∈ P, Real.log p := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * A / Real.log A) * (2 * Real.log t) :=
      mul_le_mul_of_nonneg_left (sum_log_distanceBin P t j ht hP hpt hj) (by positivity)
    _ = _ := by ring

lemma block_distance_le (p v : ℕ) (t : ℝ) (hp : 0 < p)
    (hd : 0 < nearestDistance p t) :
    |block p v t| ≤ (p : ℝ) / (2 * nearestDistance p t) := by
  let u : ℝ := t / (2 * (p : ℝ))
  let m : ℤ := round u
  let θ : ℝ := Real.pi * t / (2 * (p : ℝ))
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hdist : nearestDistance p t = (p : ℝ) * |u - (m : ℝ)| :=
    nearestDistance_eq p t hp
  have hsmall : |Real.pi * (u - (m : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have h := mul_le_mul_of_nonneg_left (abs_sub_round u) Real.pi_pos.le
    simpa only [mul_one_div] using h
  have he : Real.pi * (u - (m : ℝ)) = θ - (m : ℝ) * Real.pi := by
    dsimp only [u, θ]
    ring
  have hsin : |Real.sin (Real.pi * (u - (m : ℝ)))| = |Real.sin θ| := by
    rw [he, Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have hlower : 2 * nearestDistance p t / (p : ℝ) ≤ |Real.sin θ| := by
    calc
      _ = 2 * |u - (m : ℝ)| := by rw [hdist]; field_simp
      _ = (2 / Real.pi) * |Real.pi * (u - (m : ℝ))| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        field_simp
      _ ≤ |Real.sin (Real.pi * (u - (m : ℝ)))| := Real.mul_abs_le_abs_sin hsmall
      _ = _ := hsin
  have hs : Real.sin θ ≠ 0 := by
    have hp0 : 0 < 2 * nearestDistance p t / (p : ℝ) := by positivity
    exact abs_pos.mp (hp0.trans_le hlower)
  calc
    |block p v t| ≤ 1 / |Real.sin θ| := block_inv_sin p v t hs
    _ ≤ 1 / (2 * nearestDistance p t / (p : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hlower
    _ = (p : ℝ) / (2 * nearestDistance p t) := by field_simp

lemma block_bin_le (p v j : ℕ) (t : ℝ) (hp : 0 < p) (hj : 0 < j)
    (hbin : distanceBin p t = j) : |block p v t| ≤ (p : ℝ) / (2 * (j : ℝ)) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hfloor := Nat.floor_le (nearestDistance_nonneg p t)
  change (distanceBin p t : ℝ) ≤ nearestDistance p t at hfloor
  rw [hbin] at hfloor
  have hd : 0 < nearestDistance p t := hj'.trans_le hfloor
  exact (block_distance_le p v t hp hd).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith))

lemma harmonic_le_two_log (A : ℕ) (hA : 4 ≤ A) : (harmonic A : ℝ) ≤ 2 * Real.log A := by
  have hlog : (1 : ℝ) ≤ Real.log A := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4)
      (show (4 : ℝ) ≤ A by exact_mod_cast hA)
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9]
  have h := harmonic_le_one_add_log A
  linarith

theorem prime_block_bound (P : Finset ℕ) (A v : ℕ) (t : ℝ)
    (hA : 4 ≤ A) (ht : 1 < t) (hP : ∀ p ∈ P, p.Prime)
    (hpA : ∀ p ∈ P, p ≤ A) (hpt : ∀ p ∈ P, (p : ℝ) < t / 2) :
    (∑ p ∈ P, |block p v t|) ≤
      4 * A * (1 + (v : ℝ) / Real.log A) * Real.log t := by
  classical
  let W : ℝ := (4 * A / Real.log A) * Real.log t
  have hlA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlt : 0 < Real.log t := Real.log_pos ht
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  let B := fun j => P.filter (fun p => distanceBin p t = j)
  have hweight (j : ℕ) : (∑ p ∈ B j, (p : ℝ)) ≤ W := by
    apply sum_distanceBin_weight (B j) A j t hA ht
    · intro p hp
      exact hP p (Finset.mem_filter.mp hp).1
    · intro p hp
      exact hpA p (Finset.mem_filter.mp hp).1
    · intro p hp
      exact hpt p (Finset.mem_filter.mp hp).1
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
  have hbin (j : ℕ) : (∑ p ∈ B j, |block p v t|) ≤
      if j = 0 then W * v else W / (2 * (j : ℝ)) := by
    by_cases hj : j = 0
    · rw [if_pos hj]
      calc
        _ ≤ ∑ p ∈ B j, (p : ℝ) * v := Finset.sum_le_sum fun p _ => block_abs_le p v t
        _ = (∑ p ∈ B j, (p : ℝ)) * v := (Finset.sum_mul _ _ _).symm
        _ ≤ W * v := mul_le_mul_of_nonneg_right (hweight j) (Nat.cast_nonneg v)
    · rw [if_neg hj]
      calc
        _ ≤ ∑ p ∈ B j, (p : ℝ) / (2 * (j : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          exact block_bin_le p v j t (hP p (Finset.mem_filter.mp hp).1).pos
            (Nat.pos_of_ne_zero hj) (Finset.mem_filter.mp hp).2
        _ = (∑ p ∈ B j, (p : ℝ)) / (2 * (j : ℝ)) := (Finset.sum_div _ _ _).symm
        _ ≤ W / (2 * (j : ℝ)) := div_le_div_of_nonneg_right (hweight j) (by positivity)
  have hmaps : ∀ p ∈ P, distanceBin p t ∈ Finset.range (A + 1) := by
    intro p hp
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le ((distanceBin_le p t (hP p hp).pos).trans (hpA p hp))
  have hsum : (∑ j ∈ Finset.range (A + 1),
      if j = 0 then W * v else W / (2 * (j : ℝ))) =
      W * v + W / 2 * (harmonic A : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false]
    rw [add_comm]
    congr 1
    rw [harmonic, Rat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    push_cast
    field_simp
  calc
    (∑ p ∈ P, |block p v t|) = ∑ j ∈ Finset.range (A + 1),
        ∑ p ∈ B j, |block p v t| :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun p => |block p v t|)).symm
    _ ≤ ∑ j ∈ Finset.range (A + 1),
        if j = 0 then W * v else W / (2 * (j : ℝ)) := Finset.sum_le_sum fun j _ => hbin j
    _ = W * v + W / 2 * (harmonic A : ℝ) := hsum
    _ ≤ W * v + W / 2 * (2 * Real.log A) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_le_two_log A hA)
        (show 0 ≤ W / 2 by positivity))
    _ = _ := by
      dsimp only [W]
      field_simp
      ring

end S304

end S304_PrimeEstimates

noncomputable section S304_LevelBasics

namespace S304

lemma level_nonneg {j : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hphase : x / (2 : ℝ) ^ j ≤ 6) : 0 ≤ level j x := by
  apply Finset.sum_nonneg
  intro p hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (prime_mem hp).2.1
  exact block_nonneg p (mult j) (prime_mem hp).1.pos (by positivity) (by linarith)

lemma level_six_gt {x : ℝ} (hx : 0 < x) (hx8 : x ≤ 8) : x < level 6 x := by
  have hp : 131 ∈ primes 6 := by norm_num [primes, Nat.mem_primesLE]
  have hv : (1 : ℝ) ≤ mult 6 := by exact_mod_cast mult_pos 6
  have hv7 : (mult 6 : ℝ) ≤ 7 := by exact_mod_cast mult_le_succ 6
  have hsafe : (mult 6 : ℝ) * (x / (2 : ℝ) ^ 6) ≤ 1 := by norm_num; nlinarith
  have hsmall := block_small_lower 131 (mult 6) (by norm_num) (mult_pos 6)
    (show 0 < x / (2 : ℝ) ^ 6 by positivity) hsafe
  have hsingle : block 131 (mult 6) (x / (2 : ℝ) ^ 6) ≤ level 6 x := by
    change block 131 (mult 6) (x / (2 : ℝ) ^ 6) ≤
      ∑ p ∈ primes 6, block p (mult 6) (x / (2 : ℝ) ^ 6)
    refine Finset.single_le_sum
      (f := fun p : ℕ => block p (mult 6) (x / (2 : ℝ) ^ 6)) ?_ hp
    intro p hmem
    have hthree : (3 : ℝ) ≤ p := by exact_mod_cast (prime_mem hmem).2.1
    apply block_nonneg p (mult 6) (prime_mem hmem).1.pos (by positivity)
    norm_num
    linarith
  have hcoef : 1 < (2 / Real.pi * (mult 6 : ℝ) ^ 2 * 131 / 64) := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (lt_div_iff₀ Real.pi_pos).mpr
    nlinarith [Real.pi_lt_four, sq_nonneg ((mult 6 : ℝ) - 1)]
  have := mul_lt_mul_of_pos_right hcoef hx
  norm_num at hsmall
  nlinarith

lemma level_zero_lower {x : ℝ} (hx : 0 ≤ x) (hx8 : x ≤ 8) : -3 ≤ level 0 x := by
  have h3 : 3 ∈ primes 0 := by norm_num [primes, Nat.mem_primesLE]
  have hrest : 0 ≤ ∑ p ∈ (primes 0).erase 3, block p 1 x := by
    apply Finset.sum_nonneg
    intro p hp
    obtain ⟨hpne, hpmem⟩ := Finset.mem_erase.mp hp
    have hp3 := (prime_mem hpmem).2.1
    have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
    exact block_nonneg p 1 (prime_mem hpmem).1.pos hx (by linarith)
  have hsum := Finset.sum_erase_add (primes 0) (fun p => block p 1 x) h3
  have habs := block_abs_le 3 1 x
  have hneg := neg_abs_le (block 3 1 x)
  simp only [level, mult_zero, pow_zero, div_one]
  norm_num at habs
  linarith

lemma total_pos_bounded (hsum : ∀ x : ℝ, Summable (fun j => level j x))
    {x : ℝ} (hx : 0 < x) (hx8 : x ≤ 8) : 0 < total x := by
  have h6 := level_six_gt hx hx8
  by_cases hx6 : x ≤ 6
  · have hnn : ∀ j, 0 ≤ level j x := by
      intro j
      apply level_nonneg hx.le
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)).mpr
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)
      nlinarith
    have hs := (hsum x).sum_le_tsum {6} (fun j _ => hnn j)
    simp only [Finset.sum_singleton] at hs
    unfold total
    by_cases hx1 : x ≤ 1
    · have hsine : 0 ≤ Real.sin (Real.pi * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      linarith
    · linarith [Real.neg_one_le_sin (Real.pi * x)]
  · have hnn : ∀ j, j ≠ 0 → 0 ≤ level j x := by
      intro j hj
      apply level_nonneg hx.le
      have hpow : (2 : ℝ) ≤ 2 ^ j := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ j by omega)
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)).mpr
      nlinarith
    have hs := (hsum x).sum_le_tsum {0, 6} (by
      intro j hj
      apply hnn j
      exact (not_or.mp (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hj)).1)
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ {6}), Finset.sum_singleton] at hs
    have h0 := level_zero_lower hx.le hx8
    unfold total
    linarith [Real.neg_one_le_sin (Real.pi * x)]

lemma safe_index_exists (x : ℝ) (hx : 0 ≤ x) :
    ∃ r : ℕ, (mult r : ℝ) * x ≤ (2 : ℝ) ^ r := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
  have hlim : Filter.Tendsto (fun r : ℕ => (((r : ℝ) + 1) / 2 ^ r) * x)
      Filter.atTop (nhds 0) := by
    simpa [add_div] using (h1.add h0).mul_const x
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hbound : (mult r : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast mult_le_succ r
  have hr' : ((r : ℝ) + 1) * x < (2 : ℝ) ^ r := by
    apply (div_lt_one (by positivity : (0 : ℝ) < 2 ^ r)).mp
    simpa [div_mul_eq_mul_div] using hr r le_rfl
  exact ⟨r, (mul_le_mul_of_nonneg_right hbound hx).trans hr'.le⟩

lemma balanced_index {x : ℝ} (hx : 8 < x) :
    ∃ r : ℕ, 5 ≤ r ∧ x ≤ (2 : ℝ) ^ r ∧
      (1 / 2 : ℝ) ≤ (mult r : ℝ) * (x / 2 ^ r) ∧
      (mult r : ℝ) * (x / 2 ^ r) ≤ 1 := by
  have hx0 : 0 ≤ x := by linarith
  let ex := safe_index_exists x hx0
  let r := Nat.find ex
  have hsafe : (mult r : ℝ) * x ≤ (2 : ℝ) ^ r := Nat.find_spec ex
  have hmult : (1 : ℝ) ≤ mult r := by exact_mod_cast mult_pos r
  have hr5 : 5 ≤ r := by
    by_contra! hsmall
    by_cases h3 : r ≤ 3
    · have hb := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h3
      norm_num at hb
      nlinarith
    · have hr4 : r = 4 := by omega
      have hlog : (1 : ℝ) ≤ Real.log 5 := by
        have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 5)
        have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        linarith [Real.log_two_gt_d9]
      have hm2 : 2 ≤ mult 4 := by
        have hf : 1 ≤ ⌊Real.log (5 : ℝ)⌋₊ := Nat.le_floor (by simpa using hlog)
        norm_num [mult]
        omega
      have hm2R : (2 : ℝ) ≤ mult 4 := by exact_mod_cast hm2
      rw [hr4] at hsafe
      norm_num at hsafe
      nlinarith
  have hprev : (2 : ℝ) ^ (r - 1) < (mult (r - 1) : ℝ) * x :=
    lt_of_not_ge (Nat.find_min ex (show r - 1 < Nat.find ex by dsimp [r]; omega))
  have hm : (mult (r - 1) : ℝ) ≤ mult r := by exact_mod_cast mult_mono (Nat.sub_le r 1)
  have hpow : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
    calc
      (2 : ℝ) ^ r = 2 ^ ((r - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (r - 1) := by rw [pow_succ]; ring
  refine ⟨r, hr5, by nlinarith, ?_, ?_⟩
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ r)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hm hx0]
  · rw [← mul_div_assoc]
    exact (div_le_one (by positivity)).mpr hsafe

end S304

end S304_LevelBasics

noncomputable section S304_GlobalPositivity

namespace S304

def PrimeBlockEstimate : Prop :=
  ∀ (P : Finset ℕ) (A v : ℕ) (t : ℝ), 4 ≤ A → 1 < t →
    (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ A) →
    (∀ p ∈ P, (p : ℝ) < t / 2) →
    (∑ p ∈ P, |block p v t|) ≤
      4 * (A : ℝ) * (1 + (v : ℝ) / Real.log (A : ℝ)) * Real.log t

def PrimeMassEstimate : Prop :=
  ∀ N : ℕ, 16384 ≤ N →
    (N : ℝ) ^ 2 / (25 * Real.log (N : ℝ)) ≤
      ∑ p ∈ (Nat.primesLE N).erase 2, (p : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma level_lower (hc : PrimeBlockEstimate) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    -(3072 * ((j : ℝ) + 1) ^ 2 * max 0 (Real.log (x / (2 : ℝ) ^ j))) ≤
      level j x := by
  let t := x / (2 : ℝ) ^ j
  let A := 512 * (j + 1) ^ 2
  have hA : 4 ≤ A := by dsimp [A]; nlinarith [Nat.one_le_pow 2 (j + 1) (by omega)]
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  by_cases ht : 1 < t
  · let P := (primes j).filter (fun p : ℕ => (p : ℝ) < t / 2)
    have hlog : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
    have hratio : (mult j : ℝ) / Real.log (A : ℝ) ≤ 1 / 2 := by
      apply (div_le_iff₀ hlog).mpr
      have := twice_mult_le_log j
      change 2 * (mult j : ℝ) ≤ Real.log (A : ℝ) at this
      linarith
    have hbound := hc P A (mult j) t hA ht
      (fun p hp => (prime_mem (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (prime_mem (Finset.mem_filter.mp hp).1).2.2)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    have hlogt : 0 < Real.log t := Real.log_pos ht
    have hcap : (∑ p ∈ P, |block p (mult j) t|) ≤ 6 * (A : ℝ) * Real.log t := by
      have := mul_le_mul_of_nonneg_left hratio
        (show 0 ≤ 4 * (A : ℝ) * Real.log t by positivity)
      nlinarith
    have hl : -(6 * (A : ℝ) * Real.log t) ≤ ∑ p ∈ P, block p (mult j) t := by
      have habs := Finset.abs_sum_le_sum_abs (fun p => block p (mult j) t) P
      have := neg_abs_le (∑ p ∈ P, block p (mult j) t)
      linarith
    have hr : 0 ≤ ∑ p ∈ (primes j).filter (fun p : ℕ => ¬(p : ℝ) < t / 2),
        block p (mult j) t := by
      apply Finset.sum_nonneg
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      apply block_nonneg p (mult j) (prime_mem hpP).1.pos ht0
      have := (Finset.mem_filter.mp hp).2
      linarith
    have heq := Finset.sum_filter_add_sum_filter_not (primes j)
      (fun p : ℕ => (p : ℝ) < t / 2) (fun p => block p (mult j) t)
    have hsum : -(6 * (A : ℝ) * Real.log t) ≤ level j x := by
      change _ ≤ ∑ p ∈ primes j, block p (mult j) t
      change -(6 * (A : ℝ) * Real.log t) ≤
        ∑ p ∈ (primes j).filter (fun p : ℕ => (p : ℝ) < t / 2), block p (mult j) t at hl
      linarith
    change -(3072 * ((j : ℝ) + 1) ^ 2 * max 0 (Real.log t)) ≤ _
    rw [max_eq_right hlogt.le]
    convert hsum using 1 <;> dsimp [A] <;> push_cast <;> ring
  · have hpos : 0 ≤ level j x := level_nonneg hx (by change t ≤ 6; linarith)
    have : 0 ≤ 3072 * ((j : ℝ) + 1) ^ 2 * max 0 (Real.log (x / (2 : ℝ) ^ j)) := by positivity
    linarith

lemma log_phase_bound {r j : ℕ} (hj : j ≤ r) {x : ℝ}
    (hx : 0 ≤ x) (hxr : x ≤ (2 : ℝ) ^ r) :
    max 0 (Real.log (x / (2 : ℝ) ^ j)) ≤ ((r : ℝ) - j) * Real.log 2 := by
  have hnon : 0 ≤ ((r : ℝ) - j) * Real.log 2 := by
    apply mul_nonneg
    · exact sub_nonneg.mpr (by exact_mod_cast hj)
    · exact Real.log_nonneg (by norm_num)
  rcases hx.eq_or_lt with hzero | hpos
  · simp only [← hzero, zero_div, Real.log_zero, max_self]
    exact hnon
  · apply max_le hnon
    have hl := Real.log_le_log (show 0 < x / (2 : ℝ) ^ j by positivity)
      (div_le_div_of_nonneg_right hxr (by positivity : (0 : ℝ) ≤ 2 ^ j))
    have heq : Real.log ((2 : ℝ) ^ r / 2 ^ j) = ((r : ℝ) - j) * Real.log 2 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    rwa [heq] at hl

lemma square_triangle (r : ℕ) :
    (∑ j ∈ Finset.range r, ((j : ℝ) + 1) ^ 2 * ((r : ℝ) - j)) =
      (r : ℝ) * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) / 12 := by
  have hsum (n : ℕ) :
      (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 2 * ((r : ℝ) - j)) =
        ((r : ℝ) + 1) * n * (n + 1) * (2 * n + 1) / 6 -
          ((n : ℝ) * (n + 1)) ^ 2 / 4 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [hsum]
  ring

lemma level_prefix_lower (hc : PrimeBlockEstimate) (r : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hxr : x ≤ (2 : ℝ) ^ r) :
    -(256 * Real.log 2 * (r : ℝ) * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2)) ≤
      ∑ j ∈ Finset.range r, level j x := by
  have hpoint : ∀ j ∈ Finset.range r,
      -(3072 * ((j : ℝ) + 1) ^ 2 * (((r : ℝ) - j) * Real.log 2)) ≤ level j x := by
    intro j hj
    have henv := log_phase_bound (Finset.mem_range.mp hj).le hx hxr
    have hmul := mul_le_mul_of_nonneg_left henv
      (show 0 ≤ 3072 * ((j : ℝ) + 1) ^ 2 by positivity)
    have := level_lower hc j hx
    linarith
  calc
    _ = (-3072 * Real.log 2) *
        (∑ j ∈ Finset.range r, ((j : ℝ) + 1) ^ 2 * ((r : ℝ) - j)) := by
      rw [square_triangle]
      ring
    _ = ∑ j ∈ Finset.range r,
        -(3072 * ((j : ℝ) + 1) ^ 2 * (((r : ℝ) - j) * Real.log 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ _ := Finset.sum_le_sum hpoint

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma level_balanced_lower (hm : PrimeMassEstimate) {r : ℕ} (hr : 5 ≤ r)
    {x : ℝ} (hx : 0 < x)
    (hhalf : (1 / 2 : ℝ) ≤ (mult r : ℝ) * (x / (2 : ℝ) ^ r))
    (hsafe : (mult r : ℝ) * (x / (2 : ℝ) ^ r) ≤ 1) :
    184 * ((r : ℝ) + 1) ^ 4 ≤ level r x := by
  let N := 512 * (r + 1) ^ 2
  let S : ℝ := ∑ p ∈ primes r, (p : ℝ)
  have hN : 16384 ≤ N := by dsimp [N]; nlinarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hmass : (N : ℝ) ^ 2 / (25 * Real.log (N : ℝ)) ≤ S := hm N hN
  have hS : 0 ≤ S := Finset.sum_nonneg (fun p hp => Nat.cast_nonneg p)
  have hlevel : (2 / Real.pi * (mult r : ℝ) ^ 2 * (x / (2 : ℝ) ^ r)) * S ≤ level r x := by
    dsimp only [S, level]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hb := block_small_lower p (mult r) (prime_mem hp).1.pos (mult_pos r)
      (show 0 < x / (2 : ℝ) ^ r by positivity) hsafe
    calc
      (2 / Real.pi * (mult r : ℝ) ^ 2 * (x / (2 : ℝ) ^ r)) * (p : ℝ) =
          2 / Real.pi * (mult r : ℝ) ^ 2 * (p : ℝ) * (x / (2 : ℝ) ^ r) := by ring
      _ ≤ block p (mult r) (x / (2 : ℝ) ^ r) := hb
  clear_value S
  have hbasic : (mult r : ℝ) / Real.pi * S ≤ level r x := by
    have hco :=
      (mul_nonneg
        (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)
          (Nat.cast_nonneg (mult r))) hS)
    calc
      _ = (2 / Real.pi * (mult r : ℝ) * S) * (1 / 2 : ℝ) := by ring
      _ ≤ (2 / Real.pi * (mult r : ℝ) * S) *
          ((mult r : ℝ) * (x / (2 : ℝ) ^ r)) := mul_le_mul_of_nonneg_left hhalf hco
      _ = (2 / Real.pi * (mult r : ℝ) ^ 2 * (x / (2 : ℝ) ^ r)) * S := by ring
      _ ≤ level r x := hlevel
  have hratio : (1 / 14 : ℝ) ≤ (mult r : ℝ) / Real.log (N : ℝ) := by
    apply (le_div_iff₀ hlog).mpr
    have := log_le_fourteen_mult r
    change Real.log (N : ℝ) ≤ 14 * (mult r : ℝ) at this
    linarith
  have hscale : (N : ℝ) ^ 2 / (350 * Real.pi) ≤ level r x := by
    calc
      _ = (1 / 14 : ℝ) * ((N : ℝ) ^ 2 / (25 * Real.pi)) := by ring
      _ ≤ ((mult r : ℝ) / Real.log (N : ℝ)) * ((N : ℝ) ^ 2 / (25 * Real.pi)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = ((mult r : ℝ) / Real.pi) * ((N : ℝ) ^ 2 / (25 * Real.log (N : ℝ))) := by ring
      _ ≤ ((mult r : ℝ) / Real.pi) * S :=
        mul_le_mul_of_nonneg_left hmass (div_nonneg (Nat.cast_nonneg (mult r)) Real.pi_pos.le)
      _ ≤ _ := hbasic
  have hnumeric : 184 * ((r : ℝ) + 1) ^ 4 ≤ (N : ℝ) ^ 2 / (350 * Real.pi) := by
    apply (le_div_iff₀ (by positivity : 0 < 350 * Real.pi)).mpr
    have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (show 0 ≤ ((r : ℝ) + 1) ^ 4 by positivity)
    have heq : (N : ℝ) ^ 2 = 262144 * ((r : ℝ) + 1) ^ 4 := by dsimp [N]; push_cast; ring
    rw [heq]
    nlinarith only [hpi, pow_nonneg (show 0 ≤ (r : ℝ) + 1 by positivity) 4]
  exact hnumeric.trans hscale

theorem total_nonneg
    (hsum : ∀ x : ℝ, Summable (fun j => level j x))
    (hm : PrimeMassEstimate) (hc : PrimeBlockEstimate) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ total x := by
  by_cases hz : x = 0
  · subst x
    simp [total, level, block]
  have hx0 : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  by_cases h8 : x ≤ 8
  · exact (total_pos_bounded hsum hx0 h8).le
  obtain ⟨r, hr, hxr, hhalf, hsafe⟩ := balanced_index (lt_of_not_ge h8)
  have hlarge := level_balanced_lower hm hr hx0 hhalf hsafe
  have hprefix := level_prefix_lower hc r hx hxr
  have htail : ∀ j, j ∉ Finset.range (r + 1) → 0 ≤ level j x := by
    intro j hj
    apply level_nonneg hx
    have hjr : r ≤ j := by simp only [Finset.mem_range] at hj; omega
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjr
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ j)).mpr
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
  have hs := (hsum x).sum_le_tsum (Finset.range (r + 1)) htail
  rw [Finset.sum_range_succ] at hs
  have hpoly : (r : ℝ) * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) ≤ ((r : ℝ) + 1) ^ 4 := by
    nlinarith [sq_nonneg ((r : ℝ) + 1)]
  have hn : 0 ≤ (r : ℝ) * ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) := by positivity
  have hlog : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlogmul := mul_le_mul_of_nonneg_right hlog hn
  have hone : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 4 := by
    apply one_le_pow₀
    have := Nat.cast_nonneg (α := ℝ) r
    linarith
  unfold total
  nlinarith only [hlarge, hprefix, hs, hpoly, hlogmul, hone, Real.neg_one_le_sin (Real.pi * x)]

end S304

end S304_GlobalPositivity

noncomputable section S304_DyadicMoment

namespace S304

lemma summable_shift_pow (k c : ℕ) :
    Summable (fun n : ℕ => (((n + c : ℕ) : ℝ) ^ k) / (2 : ℝ) ^ n) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ k / (2 : ℝ) ^ n) := by
    simpa only [div_eq_mul_inv, one_div, inv_pow] using
      (summable_pow_mul_geometric_of_norm_lt_one k
        (show ‖(2 : ℝ)⁻¹‖ < 1 by norm_num))
  have h' := ((summable_nat_add_iff c).mpr h).mul_left ((2 : ℝ) ^ c)
  apply h'.congr
  intro n
  rw [pow_add]
  field_simp

def fifthPotential (x : ℝ) : ℝ :=
  2*x^5 + 10*x^4 + 60*x^3 + 260*x^2 + 750*x + 1082

lemma fifth_moment (c : ℕ) :
    (∑' n : ℕ, (((n + c : ℕ) : ℝ) ^ 5) / (2 : ℝ) ^ n) =
      fifthPotential c := by
  let u : ℕ → ℝ := fun n => fifthPotential (n + c : ℕ) / (2 : ℝ) ^ n
  have hu : Summable u := by
    have h := (((((summable_shift_pow 5 c).mul_left 2).add
      ((summable_shift_pow 4 c).mul_left 10)).add
      ((summable_shift_pow 3 c).mul_left 60)).add
      ((summable_shift_pow 2 c).mul_left 260)).add
      ((summable_shift_pow 1 c).mul_left 750)
    have h' := h.add ((summable_shift_pow 0 c).mul_left 1082)
    apply h'.congr
    intro n
    dsimp [u, fifthPotential]
    ring
  have hd (n : ℕ) :
      u n - u (n + 1) = (((n + c : ℕ) : ℝ) ^ 5) / (2 : ℝ) ^ n := by
    dsimp [u, fifthPotential]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have hsub := hu.tsum_sub ((summable_nat_add_iff 1).mpr hu)
  have hzero := hu.tsum_eq_zero_add
  calc
    (∑' n : ℕ, (((n + c : ℕ) : ℝ) ^ 5) / (2 : ℝ) ^ n) =
        (∑' n : ℕ, u n) - ∑' n : ℕ, u (n + 1) := by
      rw [← hsub]
      exact tsum_congr fun n => (hd n).symm
    _ = u 0 := by linarith
    _ = fifthPotential c := by simp [u]

lemma fifth_moment_bound (r : ℕ) (hr : 3 ≤ r) :
    (∑' n : ℕ, (((n + (r + 1) : ℕ) : ℝ) ^ 5) / (2 : ℝ) ^ n) ≤
      80 * (r : ℝ) ^ 5 := by
  rw [fifth_moment]
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h : (0 : ℝ) ≤ (r : ℝ) - 3 := by linarith
  have he : 80 * (r : ℝ) ^ 5 - fifthPotential (r + 1 : ℕ) =
      78 * ((r : ℝ)-3)^5 + 1150 * ((r : ℝ)-3)^4 +
      6660 * ((r : ℝ)-3)^3 + 18380 * ((r : ℝ)-3)^2 +
      21570 * ((r : ℝ)-3) + 2750 := by
    simp only [fifthPotential, Nat.cast_add, Nat.cast_one]
    ring
  have hp : 0 ≤ 80 * (r : ℝ) ^ 5 - fifthPotential (r + 1 : ℕ) := by
    rw [he]
    positivity
  linarith

lemma fourth_moment_one :
    (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 4) / (2 : ℝ) ^ n) = 300 := by
  let P : ℝ → ℝ := fun x => 2*x^4 + 8*x^3 + 36*x^2 + 104*x + 150
  let u : ℕ → ℝ := fun n => P (n + 1 : ℕ) / (2 : ℝ)^n
  have hu : Summable u := by
    have h := (((((summable_shift_pow 4 1).mul_left 2).add
      ((summable_shift_pow 3 1).mul_left 8)).add
      ((summable_shift_pow 2 1).mul_left 36)).add
      ((summable_shift_pow 1 1).mul_left 104)).add
      ((summable_shift_pow 0 1).mul_left 150)
    apply h.congr
    intro n
    dsimp [u, P]
    ring
  have hd (n : ℕ) : u n - u (n + 1) = (((n + 1 : ℕ) : ℝ)^4)/(2 : ℝ)^n := by
    dsimp [u, P]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have he := hu.tsum_sub ((summable_nat_add_iff 1).mpr hu)
  have hz := hu.tsum_eq_zero_add
  have hident : (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 4) / (2 : ℝ) ^ n) = u 0 := by
    calc
      _ = (∑' n : ℕ, u n) - ∑' n : ℕ, u (n + 1) := by
        rw [← he]
        exact tsum_congr fun n => (hd n).symm
      _ = u 0 := by linarith
  norm_num [u, P] at hident ⊢
  exact hident

end S304

end S304_DyadicMoment

noncomputable section S304_FrequencyCore

namespace S304

lemma freq_pos (a : Family) : 0 < freq a := by
  rcases a with a | ⟨j, p, i⟩
  · simp [freq]
  · have hp : (0 : ℝ) < (p : ℕ) := by
      exact_mod_cast (prime_mem p.property).1.pos
    dsimp [freq]
    positivity

lemma freq_le_one (a : Family) : freq a ≤ 1 := by
  rcases a with a | ⟨j, p, i⟩
  · simp [freq]
  · have hp : (0 : ℝ) < (p : ℕ) := by
      exact_mod_cast (prime_mem p.property).1.pos
    have hi : (i : ℝ) + 1 ≤ (p : ℕ) * (mult j : ℝ) := by
      exact_mod_cast i.isLt
    have hm : (mult j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast mult_le_pow j
    dsimp [freq]
    apply (div_le_one (by positivity)).mpr
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hm hp.le]

lemma sum_odd_numerators (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 * (i : ℝ) + 1)) = (m : ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

set_option maxRecDepth 2048 in
lemma sum_freq_level (j : ℕ) :
    (∑ a : LevelIndex j, freq (Sum.inr ⟨j, a⟩)) =
      ((∑ p ∈ primes j, (p : ℝ)) * (mult j : ℝ)^2) / (2 : ℝ)^(j+1) := by
  classical
  simp only [LevelIndex, Fintype.sum_sigma]
  have h (p : primes j) :
      (∑ i : Fin ((p : ℕ) * mult j), freq (Sum.inr ⟨j, ⟨p, i⟩⟩)) =
        (p : ℕ) * (mult j : ℝ)^2 / (2 : ℝ)^(j+1) := by
    have hp : (p : ℝ) ≠ 0 := by
      exact_mod_cast (prime_mem p.property).1.ne_zero
    simp only [freq]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (2 * (i : ℝ) + 1) / ((2 : ℝ)^(j+1) * (p : ℕ))),
      ← Finset.sum_div, sum_odd_numerators]
    push_cast
    field_simp [hp]
  rw [Finset.sum_congr rfl (fun p _ => h p),
    Finset.sum_coe_sort (primes j) (fun p : ℕ => (p : ℝ) * (mult j : ℝ)^2 / (2 : ℝ)^(j+1))]
  rw [← Finset.sum_div, ← Finset.sum_mul]

lemma prime_sum_crude (j : ℕ) :
    (∑ p ∈ primes j, (p : ℝ)) ≤ (512 : ℝ)^2 * ((j : ℝ)+1)^4 := by
  let X := 512 * (j + 1)^2
  have hsub : primes j ⊆ Finset.Icc 1 X := by
    intro p hp
    have h := prime_mem hp
    exact Finset.mem_Icc.mpr ⟨by omega, h.2.2⟩
  have hc : (primes j).card ≤ X := by
    simpa using Finset.card_le_card hsub
  have hc' : ((primes j).card : ℝ) ≤ X := by exact_mod_cast hc
  calc
    (∑ p ∈ primes j, (p : ℝ)) ≤ ∑ _p ∈ primes j, (X : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact_mod_cast (prime_mem hp).2.2
    _ = ((primes j).card : ℝ) * X := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X : ℝ)^2 := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg X)
    _ = (512 : ℝ)^2 * ((j : ℝ)+1)^4 := by dsimp [X]; push_cast; ring

lemma sum_freq_level_bound (j : ℕ) :
    (∑ a : LevelIndex j, freq (Sum.inr ⟨j, a⟩)) ≤
      (512 : ℝ)^2 * (((j + 1 : ℕ) : ℝ)^6 / (2 : ℝ)^j) := by
  rw [sum_freq_level]
  have hmass := prime_sum_crude j
  have hm : (mult j : ℝ) ≤ (j : ℝ)+1 := by exact_mod_cast mult_le_succ j
  have hs : (mult j : ℝ)^2 ≤ ((j : ℝ)+1)^2 := by gcongr
  have hnum : (∑ p ∈ primes j, (p : ℝ)) * (mult j : ℝ)^2 ≤
      (512 : ℝ)^2 * ((j : ℝ)+1)^6 := by
    calc
      _ ≤ ((512 : ℝ)^2 * ((j : ℝ)+1)^4) * ((j : ℝ)+1)^2 := by
        gcongr
      _ = _ := by ring
  apply (div_le_iff₀ (by positivity)).mpr
  have he : (512 : ℝ)^2 * (((j + 1 : ℕ) : ℝ)^6 / (2 : ℝ)^j) *
      (2 : ℝ)^(j+1) = 2 * ((512 : ℝ)^2 * ((j : ℝ)+1)^6) := by
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    push_cast
    field_simp
  rw [he]
  nlinarith [show 0 ≤ (512 : ℝ)^2 * ((j : ℝ)+1)^6 by positivity]

lemma summable_freq_tail : Summable (fun a : Σ j : ℕ, LevelIndex j => freq (Sum.inr a)) := by
  rw [summable_sigma_of_nonneg (fun a => (freq_pos (Sum.inr a)).le)]
  refine ⟨fun j => Summable.of_finite, ?_⟩
  simp only [tsum_fintype]
  exact ((summable_shift_pow 6 1).mul_left ((512 : ℝ)^2)).of_nonneg_of_le
    (fun j => Finset.sum_nonneg fun a _ => (freq_pos _).le) sum_freq_level_bound

lemma summable_freq : Summable freq :=
  Summable.sum freq Summable.of_finite summable_freq_tail

lemma summable_sine_freq (x : ℝ) :
    Summable (fun a : Family => Real.sin (Real.pi * x * freq a)) := by
  apply (summable_freq.mul_left |Real.pi * x|).of_norm_bounded
  intro a
  rw [Real.norm_eq_abs]
  calc
    |Real.sin (Real.pi * x * freq a)| ≤ |Real.pi * x * freq a| := Real.abs_sin_le_abs
    _ = |Real.pi * x| * freq a := by rw [abs_mul, abs_of_pos (freq_pos a)]

set_option maxRecDepth 2048 in
lemma sine_freq_level (j : ℕ) (x : ℝ) :
    (∑ a : LevelIndex j, Real.sin (Real.pi * x * freq (Sum.inr ⟨j, a⟩))) =
      level j x := by
  classical
  simp only [LevelIndex, Fintype.sum_sigma, level]
  rw [← Finset.sum_coe_sort (primes j)
    (fun p : ℕ => block p (mult j) (x / (2 : ℝ)^j))]
  apply Finset.sum_congr rfl
  intro p _
  simp only [block, freq]
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ => Real.sin (Real.pi * x *
      ((2 * (i : ℝ) + 1) / ((2 : ℝ)^(j+1) * (p : ℕ)))))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [pow_succ]
  ring

lemma summable_level (x : ℝ) : Summable (fun j : ℕ => level j x) := by
  have h := (summable_sine_freq x).comp_injective Sum.inr_injective
  have hs := h.sigma
  simpa only [Function.comp_apply, tsum_fintype, sine_freq_level] using hs

lemma sine_freq_eq_total (x : ℝ) :
    (∑' a : Family, Real.sin (Real.pi * x * freq a)) = total x := by
  have h := summable_sine_freq x
  have hl := h.comp_injective Sum.inl_injective
  have hr := h.comp_injective Sum.inr_injective
  rw [hl.tsum_sum hr]
  have hs := Summable.tsum_sigma' (fun j => Summable.of_finite) hr
  simp only [Function.comp_apply] at hs
  have hs' : (∑' p : Σ j : ℕ, LevelIndex j, Real.sin (Real.pi*x*freq (Sum.inr p))) =
      ∑' j : ℕ, level j x := by
    rw [hs]
    apply tsum_congr
    intro j
    rw [tsum_fintype]
    exact sine_freq_level j x
  rw [hs']
  simp only [tsum_fintype, total, freq,
    Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul, mul_one]

lemma summable_budget (N : ℕ) : Summable (fun a : Family => min 1 ((N : ℝ) * freq a)) :=
  (summable_freq.mul_left (N : ℝ)).of_nonneg_of_le
    (fun a => le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg N) (freq_pos a).le))
    (fun a => min_le_right _ _)

end S304

end S304_FrequencyCore

noncomputable section S304_Budget

namespace S304

set_option maxRecDepth 2048 in
lemma prime_weighted_count (j : ℕ) :
    (∑ p ∈ primes j, (p : ℝ)) * (mult j : ℝ) ≤
      (5 / 2 : ℝ) * 512^2 * ((j : ℝ)+1)^4 := by
  let X := 512 * (j+1)^2
  have hX : 2 ≤ X := by dsimp [X]; nlinarith [Nat.one_le_pow 2 (j+1) (by omega)]
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hc : (primes j).card ≤ Nat.primeCounting X := by
    calc
      _ ≤ (Nat.primesLE X).card := Finset.card_le_card (Finset.erase_subset _ _)
      _ = _ := Nat.primesLE_card_eq_primeCounting X
  have hsum : (∑ p ∈ primes j, (p : ℝ)) ≤ (X : ℝ) * Nat.primeCounting X := by
    calc
      _ ≤ ∑ _p ∈ primes j, (X : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact_mod_cast (prime_mem hp).2.2
      _ = ((primes j).card : ℝ) * X := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.primeCounting X : ℝ) * X :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg X)
      _ = _ := by ring
  have hpi := (le_div_iff₀ hlog).mp (pi_upper X hX)
  have hs0 : 0 ≤ ∑ p ∈ primes j, (p : ℝ) :=
    Finset.sum_nonneg fun p _ => Nat.cast_nonneg p
  have ht := mul_le_mul_of_nonneg_left (twice_mult_le_log j) hs0
  have hs := mul_le_mul_of_nonneg_right hsum hlog.le
  have hp := mul_le_mul_of_nonneg_left hpi (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
  have hpoly : (X : ℝ)^2 = (512 : ℝ)^2 * ((j : ℝ)+1)^4 := by
    dsimp [X]; push_cast; ring
  change _ ≤ _ at ht
  nlinarith

lemma sum_freq_level_sharp (j : ℕ) :
    (∑ a : LevelIndex j, freq (Sum.inr ⟨j, a⟩)) ≤
      (5 / 4 : ℝ) * 512^2 * (((j+1 : ℕ) : ℝ)^5 / (2 : ℝ)^j) := by
  rw [sum_freq_level]
  have hc := prime_weighted_count j
  have hm : (mult j : ℝ) ≤ (j : ℝ)+1 := by exact_mod_cast mult_le_succ j
  have hh := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (mult j) : (0 : ℝ) ≤ mult j)
  have ht := mul_le_mul_of_nonneg_left hm
    (show (0 : ℝ) ≤ (5/2:ℝ)*512^2*((j:ℝ)+1)^4 by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  have he : ((5/4:ℝ)*512^2*(((j+1:ℕ):ℝ)^5/(2:ℝ)^j)) * (2:ℝ)^(j+1) =
      (5/2:ℝ)*512^2*((j:ℝ)+1)^5 := by
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [he]
  nlinarith

lemma mult_half_linear (j : ℕ) : (mult j : ℝ) ≤ ((j : ℝ)+1)/2 + 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < ((j : ℝ)+1)/2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have h2 : Real.log 2 ≤ (1 : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ)<2 by norm_num)
    norm_num at hh
    exact hh
  linarith [mult_real_le j]

lemma sum_freq_level_refined (j : ℕ) :
    (∑ a : LevelIndex j, freq (Sum.inr ⟨j, a⟩)) ≤
      (5/8:ℝ)*512^2*(((j+1:ℕ):ℝ)^5/(2:ℝ)^j) +
      (5/4:ℝ)*512^2*(((j+1:ℕ):ℝ)^4/(2:ℝ)^j) := by
  rw [sum_freq_level]
  have hh := mul_le_mul_of_nonneg_right (prime_weighted_count j)
    (Nat.cast_nonneg (mult j) : (0 : ℝ) ≤ mult j)
  have ht := mul_le_mul_of_nonneg_left (mult_half_linear j)
    (show (0 : ℝ) ≤ (5/2:ℝ)*512^2*((j:ℝ)+1)^4 by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  have he : ((5/8:ℝ)*512^2*(((j+1:ℕ):ℝ)^5/(2:ℝ)^j) +
      (5/4:ℝ)*512^2*(((j+1:ℕ):ℝ)^4/(2:ℝ)^j)) * (2:ℝ)^(j+1) =
      (5/2:ℝ)*512^2*((j:ℝ)+1)^4*(((j:ℝ)+1)/2+1) := by
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [he]
  nlinarith

noncomputable def levelBudget (N j : ℕ) : ℝ :=
  ∑ a : LevelIndex j, min 1 ((N : ℝ) * freq (Sum.inr ⟨j,a⟩))

lemma levelBudget_nonneg (N j : ℕ) : 0 ≤ levelBudget N j := by
  apply Finset.sum_nonneg
  intro a _
  exact le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg N) (freq_pos _).le)

lemma levelBudget_count (N j : ℕ) :
    levelBudget N j ≤ (5/2:ℝ)*512^2*((j:ℝ)+1)^4 := by
  classical
  have he : (Fintype.card (LevelIndex j) : ℝ) =
      (∑ p ∈ primes j, (p : ℝ)) * (mult j : ℝ) := by
    simp only [LevelIndex, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, Nat.cast_mul]
    rw [Finset.sum_coe_sort (primes j) (fun p : ℕ => (p : ℝ) * (mult j : ℝ)),
      Finset.sum_mul]
  calc
    levelBudget N j ≤ ∑ _a : LevelIndex j, (1 : ℝ) :=
      Finset.sum_le_sum fun a _ => min_le_left _ _
    _ = (Fintype.card (LevelIndex j) : ℝ) := by simp only [Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    _ ≤ _ := by rw [he]; exact prime_weighted_count j

lemma levelBudget_frequency (N j : ℕ) :
    levelBudget N j ≤ (N : ℝ) * ∑ a : LevelIndex j, freq (Sum.inr ⟨j,a⟩) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => min_le_right _ _

lemma levelBudget_small (N j : ℕ) :
    levelBudget N j ≤ (5/4:ℝ)*512^2*(N : ℝ)*
      (((j+1:ℕ):ℝ)^5/(2:ℝ)^j) := by
  have h := mul_le_mul_of_nonneg_left (sum_freq_level_sharp j) (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  calc
    _ ≤ (N : ℝ) * ∑ a : LevelIndex j, freq (Sum.inr ⟨j,a⟩) := levelBudget_frequency N j
    _ ≤ _ := by nlinarith

lemma summable_levelBudget (N : ℕ) : Summable (levelBudget N) := by
  change Summable (fun j => levelBudget N j)
  have h := (summable_budget N).comp_injective Sum.inr_injective
  simpa only [Function.comp_apply, tsum_fintype, levelBudget] using h.sigma

lemma budget_eq_levels (N : ℕ) (hN : 0 < N) :
    budget N = 1 + ∑' j, levelBudget N j := by
  have h := summable_budget N
  have hl := h.comp_injective Sum.inl_injective
  have hr := h.comp_injective Sum.inr_injective
  unfold budget
  rw [hl.tsum_sum hr]
  have hs := Summable.tsum_sigma' (fun j => Summable.of_finite) hr
  simp only [Function.comp_apply] at hs
  rw [hs]
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  simp only [tsum_fintype, levelBudget, freq, mul_one,
    min_eq_left hn, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]

lemma budget_head (N r : ℕ) :
    (∑ j ∈ Finset.range r, levelBudget N j) ≤ (5/2:ℝ)*512^2*(r:ℝ)^5 := by
  calc
    _ ≤ ∑ _j ∈ Finset.range r, ((5/2:ℝ)*512^2*(r:ℝ)^4) := by
      apply Finset.sum_le_sum
      intro j hj
      apply (levelBudget_count N j).trans
      have hj' : (j:ℝ)+1 ≤ r := by exact_mod_cast Finset.mem_range.mp hj
      gcongr
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

lemma budget_tail (N r : ℕ) (hr : 3 ≤ r) (hNr : (N:ℝ)/(2:ℝ)^r ≤ 1/2) :
    (∑' j : ℕ, levelBudget N (j+r)) ≤ 50*512^2*(r:ℝ)^5 := by
  let C : ℝ := (5/4:ℝ)*512^2*((N:ℝ)/(2:ℝ)^r)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (j : ℕ) : levelBudget N (j+r) ≤
      C * ((((j+(r+1):ℕ):ℝ)^5)/(2:ℝ)^j) := by
    have h := levelBudget_small N (j+r)
    convert h using 1
    dsimp [C]
    simp only [pow_add]
    push_cast
    ring
  have hs := ((summable_nat_add_iff r).mpr (summable_levelBudget N)).tsum_le_tsum
    hpoint ((summable_shift_pow 5 (r+1)).mul_left C)
  rw [tsum_mul_left] at hs
  have hmoment := mul_le_mul_of_nonneg_left (fifth_moment_bound r hr) hC
  have htail := mul_le_mul_of_nonneg_left hNr
    (show (0:ℝ) ≤ 100*512^2*(r:ℝ)^5 by positivity)
  dsimp [C] at hs hmoment
  nlinarith

def budgetCutoff (N : ℕ) : ℕ := Nat.log 2 N + 2

lemma budgetCutoff_three (N : ℕ) (hN : 2 ≤ N) : 3 ≤ budgetCutoff N := by
  have h := Nat.le_log_of_pow_le (show 1<2 by decide) (show 2^1 ≤ N by simpa using hN)
  dsimp [budgetCutoff]
  omega

lemma budgetCutoff_size (N : ℕ) : (N:ℝ)/(2:ℝ)^(budgetCutoff N) ≤ 1/2 := by
  have h : (N:ℝ) ≤ (2:ℝ)^(Nat.log 2 N+1) :=
    by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
  apply (div_le_iff₀ (by positivity)).mpr
  unfold budgetCutoff
  rw [show Nat.log 2 N+2 = (Nat.log 2 N+1)+1 by omega, pow_succ]
  linarith

lemma budgetCutoff_log (N : ℕ) (hN : 0<N) :
    (budgetCutoff N : ℝ) ≤ 2*(1+Real.log (N:ℝ)) := by
  have hp : (2:ℝ)^(Nat.log 2 N) ≤ (N:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2^Nat.log 2 N) hp
  rw [Real.log_pow] at hl
  have hh := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (Nat.log 2 N) : (0:ℝ) ≤ Nat.log 2 N)
  unfold budgetCutoff
  push_cast
  nlinarith

lemma budget_bound_large (N : ℕ) (hN : 2≤N) :
    budget N ≤ (2:ℝ)^29*(1+Real.log (N:ℝ))^5 := by
  let r := budgetCutoff N
  have hr : 3≤r := budgetCutoff_three N hN
  have hb := budget_head N r
  have ht := budget_tail N r hr (budgetCutoff_size N)
  have he := (summable_levelBudget N).sum_add_tsum_nat_add r
  have h1 : (1:ℝ) ≤ 512^2*(r:ℝ)^5 := by
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1≤r by omega)
    nlinarith [one_le_pow₀ hr' (n:=5)]
  have hc : budget N ≤ 64*512^2*(r:ℝ)^5 := by
    rw [budget_eq_levels N (by omega)]
    nlinarith
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg r) (budgetCutoff_log N (by omega)) 5
  calc
    _ ≤ 64*512^2*(r:ℝ)^5 := hc
    _ ≤ 64*512^2*(2*(1+Real.log (N:ℝ)))^5 := by gcongr
    _ = _ := by ring

lemma budget_bound_one : budget 1 ≤ (2:ℝ)^29 := by
  have href (j : ℕ) : levelBudget 1 j ≤
      (5/8:ℝ)*512^2*(((j+1:ℕ):ℝ)^5/(2:ℝ)^j) +
      (5/4:ℝ)*512^2*(((j+1:ℕ):ℝ)^4/(2:ℝ)^j) := by
    have h := levelBudget_frequency 1 j
    simp only [Nat.cast_one, one_mul] at h
    exact h.trans (sum_freq_level_refined j)
  have h5 := (summable_shift_pow 5 1).mul_left ((5/8:ℝ)*512^2)
  have h4 := (summable_shift_pow 4 1).mul_left ((5/4:ℝ)*512^2)
  have h := (summable_levelBudget 1).tsum_le_tsum href (h5.add h4)
  rw [h5.tsum_add h4, tsum_mul_left, tsum_mul_left, fifth_moment, fourth_moment_one] at h
  rw [budget_eq_levels 1 (by decide)]
  norm_num [fifthPotential] at h ⊢
  linarith

lemma budget_bound (N : ℕ) (hN : 0<N) :
    budget N ≤ (2:ℝ)^29*(1+Real.log (N:ℝ))^5 := by
  by_cases hn : N=1
  · subst N
    simpa using budget_bound_one
  · exact budget_bound_large N (by omega)

end S304

end S304_Budget

noncomputable section S304_CosineProfiles

open Finset
open scoped BigOperators


namespace S304

def floorProfile {ι : Type*} (F : Finset ι) (f : ι → ℝ) (m k : ℕ) : ℕ :=
  (F.filter fun i => k < ⌊(m : ℝ) * f i⌋₊).card

def floorMass {ι : Type*} (F : Finset ι) (f : ι → ℝ) (m : ℕ) : ℕ :=
  ∑ i ∈ F, ⌊(m : ℝ) * f i⌋₊

lemma floorProfile_antitone {ι : Type*} (F : Finset ι) (f : ι → ℝ) (m : ℕ) :
    Antitone (floorProfile F f m) := by
  classical
  intro k l hkl
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiF, hi⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hiF, lt_of_le_of_lt hkl hi⟩

lemma floorProfile_mass {ι : Type*} (F : Finset ι) (f : ι → ℝ) (m J : ℕ)
    (hJ : ∀ i ∈ F, ⌊(m : ℝ) * f i⌋₊ ≤ J) :
    (∑ k ∈ Finset.range J, floorProfile F f m k) = floorMass F f m := by
  classical
  unfold floorProfile floorMass
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  have he : (Finset.range J).filter (fun k => k < ⌊(m : ℝ) * f i⌋₊) =
      Finset.range ⌊(m : ℝ) * f i⌋₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact And.right
    · intro hk
      exact ⟨hk.trans_le (hJ i hi), hk⟩
  rw [he]
  simp

lemma floorProfile_weighted {ι : Type*} (F : Finset ι) (f : ι → ℝ) (m J : ℕ)
    (hJ : ∀ i ∈ F, ⌊(m : ℝ) * f i⌋₊ ≤ J) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range J, (floorProfile F f m k : ℝ) * g k) =
      ∑ i ∈ F, ∑ k ∈ Finset.range ⌊(m : ℝ) * f i⌋₊, g k := by
  classical
  have hc (k : ℕ) : (floorProfile F f m k : ℝ) =
      ∑ i ∈ F, if k < ⌊(m : ℝ) * f i⌋₊ then 1 else 0 := by
    simp [floorProfile]
  simp_rw [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have he : (Finset.range J).filter (fun k => k < ⌊(m : ℝ) * f i⌋₊) =
      Finset.range ⌊(m : ℝ) * f i⌋₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact And.right
    · intro hk
      exact ⟨hk.trans_le (hJ i hi), hk⟩
  rw [he]

lemma floorMass_step {ι : Type*} (F : Finset ι) (f : ι → ℝ)
    (hpos : ∀ i ∈ F, 0 ≤ f i) (hle : ∀ i ∈ F, f i ≤ 1) (m : ℕ) :
    floorMass F f (m + 1) ≤ floorMass F f m + F.card := by
  classical
  unfold floorMass
  have hpoint : ∀ i ∈ F, ⌊((m + 1 : ℕ) : ℝ) * f i⌋₊ ≤
      ⌊(m : ℝ) * f i⌋₊ + 1 := by
    intro i hi
    calc
      _ ≤ ⌊(m : ℝ) * f i + 1⌋₊ := by
        apply Nat.floor_mono
        push_cast
        nlinarith [hle i hi]
      _ = _ := Nat.floor_add_one (mul_nonneg (Nat.cast_nonneg _) (hpos i hi))
  have h := Finset.sum_le_sum hpoint
  simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] using h

lemma exists_floorMass_cutoff {ι : Type*} (F : Finset ι) (f : ι → ℝ)
    (hpos : ∀ i ∈ F, 0 ≤ f i) (hle : ∀ i ∈ F, f i ≤ 1)
    (hone : ∃ i ∈ F, f i = 1) (J : ℕ) :
    ∃ m ≤ J, floorMass F f m ≤ J ∧ J - floorMass F f m ≤ F.card := by
  classical
  have hmass : J < floorMass F f (J + 1) := by
    obtain ⟨i, hiF, hi⟩ := hone
    have hterm : J + 1 ≤ floorMass F f (J + 1) := by
      calc
        J + 1 = ⌊((J + 1 : ℕ) : ℝ) * f i⌋₊ := by rw [hi, mul_one, Nat.floor_natCast]
        _ ≤ _ := by
          unfold floorMass
          exact Finset.single_le_sum (f := fun j => ⌊((J + 1 : ℕ) : ℝ) * f j⌋₊) (fun j hj => Nat.zero_le _) hiF
    omega
  have hex : ∃ M, J < floorMass F f M := ⟨J + 1, hmass⟩
  let M := Nat.find hex
  have hM : J < floorMass F f M := Nat.find_spec hex
  have hMle : M ≤ J + 1 := Nat.find_min' hex hmass
  have hMpos : 0 < M := by
    by_contra h
    have he : M = 0 := by omega
    simp [he, floorMass] at hM
  have hprev : floorMass F f (M - 1) ≤ J := by
    have h := Nat.find_min hex (show M - 1 < M by omega)
    omega
  refine ⟨M - 1, by omega, hprev, ?_⟩
  have hstep := floorMass_step F f hpos hle (M - 1)
  have he : M - 1 + 1 = M := by omega
  rw [he] at hstep
  omega

end S304

end S304_CosineProfiles

noncomputable section S304_CosineTransfer

open Finset Filter
open scoped BigOperators


namespace S304

def cosBlock (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * θ)

lemma cosBlock_identity (n : ℕ) (θ : ℝ) :
    2 * Real.sin (θ / 2) * cosBlock n θ =
      Real.sin (((n : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2) := by
  induction n with
  | zero => simp [cosBlock, div_eq_mul_inv, mul_comm]
  | succ n ih =>
    have ht : Real.sin (((n : ℝ) + 3 / 2) * θ) -
        Real.sin (((n : ℝ) + 1 / 2) * θ) =
        2 * Real.sin (θ / 2) * Real.cos (((n : ℝ) + 1) * θ) := by
      rw [Real.sin_sub_sin]
      have h1 : ((((n : ℝ) + 3 / 2) * θ + ((n : ℝ) + 1 / 2) * θ) / 2) =
          ((n : ℝ) + 1) * θ := by ring
      have h2 : ((((n : ℝ) + 3 / 2) * θ - ((n : ℝ) + 1 / 2) * θ) / 2) =
          θ / 2 := by ring
      rw [h1, h2]
    have hb : cosBlock (n + 1) θ = cosBlock n θ +
        Real.cos (((n : ℝ) + 1) * θ) := by
      simp [cosBlock, Finset.sum_range_succ]
    rw [hb]
    push_cast
    have he : ((n : ℝ) + 1 + 1 / 2) * θ = ((n : ℝ) + 3 / 2) * θ := by ring
    rw [he]
    nlinarith

lemma sine_floor_bound (t θ : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ) :
    Real.sin (t * θ) ≤ 2 * Real.sin (θ / 2) * cosBlock ⌊t⌋₊ θ + θ * min 1 t := by
  by_cases ht1 : 1 ≤ t
  · rw [min_eq_left ht1]
    have hf := Nat.floor_le ht
    have hfu := Nat.lt_floor_add_one t
    have hab : |t * θ - ((⌊t⌋₊ : ℝ) + 1 / 2) * θ| ≤ θ / 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith
    have hs := (le_abs_self (Real.sin (t * θ) -
      Real.sin (((⌊t⌋₊ : ℝ) + 1 / 2) * θ))).trans
        ((Real.abs_sin_sub_sin_le _ _).trans hab)
    have hhalf := Real.sin_le (show 0 ≤ θ / 2 by positivity)
    have hi := cosBlock_identity ⌊t⌋₊ θ
    nlinarith
  · have hf : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge ht1)
    rw [hf, min_eq_right (le_of_not_ge ht1)]
    simpa [cosBlock, mul_comm] using Real.sin_le (mul_nonneg ht hθ)

lemma angle_le_four_sin_half {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    θ ≤ 4 * Real.sin (θ / 2) := by
  have hs := Real.mul_le_sin (show 0 ≤ θ / 2 by positivity)
    (show θ / 2 ≤ Real.pi / 2 by linarith)
  have hpi := Real.pi_lt_four
  have hspos : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h := (mul_le_mul_of_nonneg_left hs Real.pi_pos.le)
  field_simp [Real.pi_ne_zero] at h
  nlinarith

lemma cos_nat_mul_reduced (n : ℕ) (θ : ℝ) :
    Real.cos ((n : ℝ) * Real.arccos (Real.cos θ)) = Real.cos ((n : ℝ) * θ) := by
  have h := Polynomial.Chebyshev.T_real_cos (Real.arccos (Real.cos θ)) (n : ℤ)
  have h' := Polynomial.Chebyshev.T_real_cos θ (n : ℤ)
  rw [Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)] at h
  simpa only [Int.cast_natCast] using h.symm.trans h'

lemma abs_cosBlock_le (n : ℕ) (θ : ℝ) : |cosBlock n θ| ≤ (n : ℝ) := by
  unfold cosBlock
  calc
    _ ≤ ∑ k ∈ Finset.range n, |Real.cos (((k + 1 : ℕ) : ℝ) * θ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      exact Real.abs_cos_le_one _
    _ = _ := by simp

def frequencyBudget {ι : Type*} (f : ι → ℝ) (m : ℕ) : ℝ :=
  ∑' i, min 1 ((m : ℝ) * f i)

lemma frequencyBudget_summable {ι : Type*} (f : ι → ℝ)
    (hpos : ∀ i, 0 ≤ f i) (hs : Summable f) (m : ℕ) :
    Summable (fun i => min 1 ((m : ℝ) * f i)) := by
  apply (hs.mul_left (m : ℝ)).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hpos i)))]
  exact min_le_right _ _

lemma frequencyBudget_nonneg {ι : Type*} (f : ι → ℝ)
    (hpos : ∀ i, 0 ≤ f i) (m : ℕ) : 0 ≤ frequencyBudget f m := by
  apply tsum_nonneg
  intro i
  exact le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hpos i))

lemma frequencyBudget_mono {ι : Type*} (f : ι → ℝ)
    (hpos : ∀ i, 0 ≤ f i) (hs : Summable f) {m J : ℕ} (hmJ : m ≤ J) :
    frequencyBudget f m ≤ frequencyBudget f J := by
  apply (frequencyBudget_summable f hpos hs m).tsum_le_tsum _
    (frequencyBudget_summable f hpos hs J)
  intro i
  apply min_le_min_left
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmJ) (hpos i)

lemma exists_frequency_active {ι : Type*} (f : ι → ℝ) (hs : Summable f) (J : ℕ) :
    ∃ F : Finset ι, ∀ i, i ∈ F ↔ 1 ≤ (J : ℝ) * f i := by
  classical
  have ht : ∀ᶠ i in Filter.cofinite, (J : ℝ) * f i < 1 :=
    (hs.mul_left (J : ℝ)).tendsto_cofinite_zero.eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hfin : {i | 1 ≤ (J : ℝ) * f i}.Finite := by
    simpa only [not_lt] using Filter.eventually_cofinite.mp ht
  exact ⟨hfin.toFinset, by simp⟩

lemma frequency_active_card_le {ι : Type*} (f : ι → ℝ)
    (hpos : ∀ i, 0 ≤ f i) (hs : Summable f) (J : ℕ) (F : Finset ι)
    (hF : ∀ i, i ∈ F ↔ 1 ≤ (J : ℝ) * f i) :
    (F.card : ℝ) ≤ frequencyBudget f J := by
  have he : (F.card : ℝ) = ∑ i ∈ F, min 1 ((J : ℝ) * f i) := by
    symm
    calc
      _ = ∑ i ∈ F, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact min_eq_left ((hF i).mp hi)
      _ = _ := by simp
  rw [he]
  apply (frequencyBudget_summable f hpos hs J).sum_le_tsum
  intro i hi
  exact le_min (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hpos i))

lemma cosine_family_summable {ι : Type*} (f : ι → ℝ)
    (hpos : ∀ i, 0 ≤ f i) (hs : Summable f) (m : ℕ) (θ : ℝ) :
    Summable (fun i => cosBlock ⌊(m : ℝ) * f i⌋₊ θ) := by
  apply (hs.mul_left (m : ℝ)).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_cosBlock_le _ _).trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hpos i)))

lemma sine_family_summable {ι : Type*} (f : ι → ℝ)
    (hpos : ∀ i, 0 ≤ f i) (hs : Summable f) (m : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    Summable (fun i => Real.sin (((m : ℝ) * f i) * θ)) := by
  apply ((hs.mul_left (m : ℝ)).mul_right θ).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs]
  exact Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hpos i)) hθ))

lemma frequency_cosine_sum_ineq {ι : Type*} (f : ι → ℝ)
    (hpos : ∀ i, 0 ≤ f i) (hs : Summable f)
    (hsine : ∀ x : ℝ, 0 ≤ x → 0 ≤ ∑' i, Real.sin (Real.pi * x * f i))
    (m : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    0 ≤ 2 * Real.sin (θ / 2) * (∑' i, cosBlock ⌊(m : ℝ) * f i⌋₊ θ) +
      θ * frequencyBudget f m := by
  have hcos := cosine_family_summable f hpos hs m θ
  have hbud := frequencyBudget_summable f hpos hs m
  have hsin := sine_family_summable f hpos hs m θ hθ
  have hle := hsin.tsum_le_tsum
    (fun i => sine_floor_bound ((m : ℝ) * f i) θ
      (mul_nonneg (Nat.cast_nonneg _) (hpos i)) hθ)
    ((hcos.mul_left (2 * Real.sin (θ / 2))).add (hbud.mul_left θ))
  have hnonneg : 0 ≤ ∑' i, Real.sin (((m : ℝ) * f i) * θ) := by
    have hp := hsine ((m : ℝ) * θ / Real.pi) (by positivity)
    convert hp using 1
    congr 1
    ext i
    congr 1
    field_simp
  have hr : (∑' i, (2 * Real.sin (θ / 2) * cosBlock ⌊(m : ℝ) * f i⌋₊ θ +
        θ * min 1 ((m : ℝ) * f i))) =
      2 * Real.sin (θ / 2) * (∑' i, cosBlock ⌊(m : ℝ) * f i⌋₊ θ) +
        θ * frequencyBudget f m := by
    rw [(hcos.mul_left _).tsum_add (hbud.mul_left _), tsum_mul_left, tsum_mul_left]
    rfl
  exact hnonneg.trans (hle.trans_eq hr)

lemma frequency_cosine_nonneg_interval {ι : Type*} (f : ι → ℝ)
    (hpos : ∀ i, 0 ≤ f i) (hs : Summable f)
    (hsine : ∀ x : ℝ, 0 ≤ x → 0 ≤ ∑' i, Real.sin (Real.pi * x * f i))
    (m : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    0 ≤ 2 * frequencyBudget f m + ∑' i, cosBlock ⌊(m : ℝ) * f i⌋₊ θ := by
  have hB := frequencyBudget_nonneg f hpos m
  rcases eq_or_lt_of_le hθ with hzero | hθpos
  · subst θ
    apply add_nonneg (by positivity)
    apply tsum_nonneg
    intro i
    simp [cosBlock]
  · have hi := frequency_cosine_sum_ineq f hpos hs hsine m θ hθ
    have hangle := angle_le_four_sin_half hθ hπ
    have hspos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hb := mul_le_mul_of_nonneg_right hangle hB
    nlinarith

lemma frequency_cosine_nonneg {ι : Type*} (f : ι → ℝ)
    (hpos : ∀ i, 0 ≤ f i) (hs : Summable f)
    (hsine : ∀ x : ℝ, 0 ≤ x → 0 ≤ ∑' i, Real.sin (Real.pi * x * f i))
    (m : ℕ) (θ : ℝ) :
    0 ≤ 2 * frequencyBudget f m + ∑' i, cosBlock ⌊(m : ℝ) * f i⌋₊ θ := by
  have hi := frequency_cosine_nonneg_interval f hpos hs hsine m
    (Real.arccos (Real.cos θ)) (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have he : (∑' i, cosBlock ⌊(m : ℝ) * f i⌋₊ (Real.arccos (Real.cos θ))) =
      ∑' i, cosBlock ⌊(m : ℝ) * f i⌋₊ θ := by
    apply tsum_congr
    intro i
    unfold cosBlock
    apply Finset.sum_congr rfl
    intro k hk
    exact cos_nat_mul_reduced (k + 1) θ
  rwa [he] at hi

lemma floorProfile_cosine_eq {ι : Type*} (f : ι → ℝ)
    (hpos : ∀ i, 0 ≤ f i) (hle : ∀ i, f i ≤ 1)
    (J m : ℕ) (hmJ : m ≤ J) (F : Finset ι)
    (hF : ∀ i, i ∈ F ↔ 1 ≤ (J : ℝ) * f i) (θ : ℝ) :
    (∑ k ∈ Finset.range J, (floorProfile F f m k : ℝ) *
        Real.cos (((k + 1 : ℕ) : ℝ) * θ)) =
      ∑' i, cosBlock ⌊(m : ℝ) * f i⌋₊ θ := by
  have hf : ∀ i ∈ F, ⌊(m : ℝ) * f i⌋₊ ≤ J := by
    intro i hi
    apply Nat.floor_le_of_le
    calc
      (m : ℝ) * f i ≤ (m : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (hle i) (Nat.cast_nonneg _)
      _ ≤ (J : ℝ) := by simpa using (show (m : ℝ) ≤ J by exact_mod_cast hmJ)
  rw [floorProfile_weighted F f m J hf]
  symm
  apply tsum_eq_sum
  intro i hi
  have hJ : (J : ℝ) * f i < 1 := lt_of_not_ge (by simpa only [← hF i] using hi)
  have hm : (m : ℝ) * f i < 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hmJ) (hpos i)).trans_lt hJ
  simp [cosBlock, Nat.floor_eq_zero.mpr hm]

theorem cosine_from_frequency {ι : Type*} (f : ι → ℝ)
    (hpos : ∀ i, 0 < f i) (hle : ∀ i, f i ≤ 1) (hs : Summable f)
    (hone : ∃ i, f i = 1)
    (hsine : ∀ x : ℝ, 0 ≤ x → 0 ≤ ∑' i, Real.sin (Real.pi * x * f i))
    (hbudget : ∀ N : ℕ, 0 < N →
      (∑' i, min 1 ((N : ℝ) * f i)) ≤ (2 : ℝ)^29 * (1 + Real.log (N : ℝ))^5) :
    ∀ J : ℕ, 0 < J → ∃ w : ℕ → ℕ, ∃ a : ℝ,
      AntitoneOn w (Set.Iio J) ∧
      (∑ i ∈ Finset.range J, w i) = J ∧
      (∀ θ : ℝ, 0 ≤ a + ∑ i ∈ Finset.range J,
        (w i : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * θ)) ∧
      a ≤ (2 : ℝ)^32 * (1 + Real.log (J : ℝ))^5 := by
  classical
  intro J hJ
  have hnonneg : ∀ i, 0 ≤ f i := fun i => (hpos i).le
  obtain ⟨F, hF⟩ := exists_frequency_active f hs J
  have honeF : ∃ i ∈ F, f i = 1 := by
    obtain ⟨i, hi⟩ := hone
    refine ⟨i, (hF i).mpr ?_, hi⟩
    rw [hi, mul_one]
    exact_mod_cast hJ
  obtain ⟨m, hmJ, hmass, hdeficit⟩ :=
    exists_floorMass_cutoff F f (fun i hi => hnonneg i) (fun i hi => hle i) honeF J
  let d := J - floorMass F f m
  let w : ℕ → ℕ := fun k => floorProfile F f m k + if k = 0 then d else 0
  have hfloors : ∀ i ∈ F, ⌊(m : ℝ) * f i⌋₊ ≤ J := by
    intro i hi
    apply Nat.floor_le_of_le
    calc
      (m : ℝ) * f i ≤ (m : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (hle i) (Nat.cast_nonneg _)
      _ ≤ (J : ℝ) := by simpa using (show (m : ℝ) ≤ J by exact_mod_cast hmJ)
  have hanti : AntitoneOn w (Set.Iio J) := by
    intro i hi j hj hij
    have hh := floorProfile_antitone F f m hij
    by_cases hj0 : j = 0
    · have hi0 : i = 0 := by omega
      simp [hi0, hj0]
    · by_cases hi0 : i = 0
      · simp only [w, hi0, if_neg hj0, add_zero] at *
        omega
      · simpa [w, hi0, hj0] using hh
  have hsum : (∑ k ∈ Finset.range J, w k) = J := by
    simp only [w, Finset.sum_add_distrib]
    rw [floorProfile_mass F f m J hfloors]
    simp only [Finset.sum_ite_eq', Finset.mem_range, hJ, if_true]
    dsimp [d]
    omega
  have hcos (θ : ℝ) :
      (∑ k ∈ Finset.range J, (w k : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) =
        (∑ k ∈ Finset.range J, (floorProfile F f m k : ℝ) *
          Real.cos (((k + 1 : ℕ) : ℝ) * θ)) + (d : ℝ) * Real.cos θ := by
    calc
      _ = ∑ k ∈ Finset.range J,
          ((floorProfile F f m k : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) +
            if k = 0 then (d : ℝ) * Real.cos θ else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hk0 : k = 0
        · subst k
          simp [w, add_mul]
        · simp [w, hk0]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [hJ]
  have hcard := frequency_active_card_le f hnonneg hs J F hF
  have hdB : (d : ℝ) ≤ frequencyBudget f J :=
    (show (d : ℝ) ≤ (F.card : ℝ) by exact_mod_cast hdeficit).trans hcard
  refine ⟨w, 2 * frequencyBudget f J + (d : ℝ), hanti, hsum, ?_, ?_⟩
  · intro θ
    rw [hcos, floorProfile_cosine_eq f hnonneg hle J m hmJ F hF θ]
    have hc := frequency_cosine_nonneg f hnonneg hs hsine m θ
    have hb := frequencyBudget_mono f hnonneg hs hmJ
    have he := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    nlinarith
  · have hb : frequencyBudget f J ≤ (2 : ℝ)^29 * (1 + Real.log (J : ℝ))^5 :=
      hbudget J hJ
    have hB := frequencyBudget_nonneg f hnonneg J
    have hL : 0 ≤ (1 + Real.log (J : ℝ))^5 := by
      have hl : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg (by exact_mod_cast hJ)
      positivity
    norm_num at hb ⊢
    nlinarith

end S304

end S304_CosineTransfer

noncomputable section S304_Target

namespace S304

theorem step_statement : OMA.R_Erdos345_erdos_345_R1_H2_R1.H1 := by
  apply cosine_from_frequency freq freq_pos freq_le_one summable_freq
  · exact ⟨Sum.inl (), rfl⟩
  · intro x hx
    rw [sine_freq_eq_total]
    exact total_nonneg summable_level odd_prime_mass_lower prime_block_bound x hx
  · exact budget_bound

end S304

end S304_Target

theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H2_R1.H1 := by
  exact S304.step_statement
