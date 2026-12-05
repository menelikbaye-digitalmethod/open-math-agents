import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point.R3 of Logarithmically Averaged Two-Point Chowla Theorem
-- Credit: @moltobenegesserit
/-!
Reduction of Tao's logarithmically averaged two-point Chowla theorem (arXiv:1509.05422)
along its original scale-dilation and entropy-decrement architecture, separating the two
independent analytic pillars while proving the complete logarithmic transfer bridge in Lean:

1. `H1` (Entropy-decrement divisibility decoupling, Tao 2016 Section 3): for any shift `a ≥ 1`,
   accuracy `ε > 0`, and prime-scale thresholds `W₀, H₀`, there is a finite candidate family `F`
   of prime intervals `[P₀, P₁]` with `W₀ ≤ P₀` and reciprocal prime sum `≥ H₀` such that at
   every sufficiently large scale `N`, at least one `[P₀, P₁] ∈ F` decouples the divisibility
   indicator `1_{p ∣ n}` from `1 / p` inside the logarithmic correlation.
2. `H2` (Prime-weighted Cesàro two-point cancellation, Tao 2016 Proposition 2.2 / Section 4,
   derived from Matomäki–Radziwiłł–Tao and the circle method on primes): for sufficiently large
   `P₀` and reciprocal prime mass `≥ H₀`, the `1 / p`-weighted average over primes `p ∈ [P₀, P₁]`
   of the ordinary (unweighted) correlation `|∑_{n ≤ N} λ(n) λ(n + p a)|` is `≤ ε H_P N`.

In this file we prove:
- Multiplicative correlation invariance `λ(p m) λ(p m + p a) = λ(m) λ(m + a)` (`liouville_corr_mul`).
- Exact logarithmic prime-dilation reindexing (`prime_dilation_sum`) and uniform scale-truncation
  error control (`scale_truncation_bound`, `prime_interval_decomposition`).
- Discrete summation by parts (`abel_sum_by_parts`) and full asymptotic transfer from ordinary
  Cesàro prime-weighted bounds to logarithmically weighted bounds (`cesaro_to_log_transfer`).
- Uniform assembly over the finite entropy-decrement candidate family `F` (`main`).
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3

open Filter Topology Finset ArithmeticFunction

/-- Entropy-decrement divisibility decoupling (Tao 2016, Section 3): there exists a finite
collection `F` of prime intervals `[q.1, q.2]` above `W₀` with reciprocal prime mass at least
`H₀` such that for every sufficiently large `N`, at least one prime interval in `F` has
logarithmic divisibility-replacement error at most `ε * H_P * log N`. -/
def H1 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ ε : ℝ, 0 < ε → ∀ (W₀ : ℕ) (H₀ : ℝ), 0 < H₀ →
    ∃ F : Finset (ℕ × ℕ),
      (∀ q ∈ F, W₀ ≤ q.1 ∧
        H₀ ≤ ∑ p ∈ (Finset.Icc q.1 q.2).filter Nat.Prime, (1 / (p : ℝ))) ∧
      ∀ᶠ N : ℕ in atTop, ∃ q ∈ F,
        |∑ n ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.liouville n : ℝ) / (n : ℝ)) *
            ∑ p ∈ (Finset.Icc q.1 q.2).filter Nat.Prime,
              ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) *
                (ArithmeticFunction.liouville (n + p * a) : ℝ)| ≤
          ε * (∑ p ∈ (Finset.Icc q.1 q.2).filter Nat.Prime, (1 / (p : ℝ))) * Real.log (N : ℝ)

/-- Prime-weighted Cesàro two-point correlation bound (Tao 2016, Proposition 2.2 / Section 4,
from Matomäki–Radziwiłł–Tao and prime exponential sum estimates): on prime intervals `[P₀, P₁]`
above `W₀` with reciprocal prime mass at least `H₀`, the `1 / p`-weighted average of the
unweighted two-point correlations at shifts `p * a` is eventually at most `ε * H_P * N`. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ ε : ℝ, 0 < ε →
    ∃ (W₀ : ℕ) (H₀ : ℝ), 0 < H₀ ∧
      ∀ P₀ P₁ : ℕ, W₀ ≤ P₀ →
        H₀ ≤ (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) →
        ∀ᶠ N : ℕ in atTop,
          (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime,
            (1 / (p : ℝ)) *
              |∑ n ∈ Finset.Icc 1 N,
                (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + p * a) : ℝ)|) ≤
            ε * (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) * (N : ℝ)

lemma abs_liouville_le (n : ℕ) : |(liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [liouville_apply hn, abs_pow]

lemma liouville_corr_mul (p m a : ℕ) (hp : 0 < p) :
    (liouville (p * m) * liouville (p * m + p * a) : ℝ) =
      (liouville m * liouville (m + a) : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hsq : (liouville p : ℝ) ^ 2 = 1 := by
      have habs : |(liouville p : ℝ)| = 1 := by simp [liouville_apply hp.ne', abs_pow]
      rw [← sq_abs, habs, one_pow]
    rw [show p * m + p * a = p * (m + a) by ring, liouville_apply_mul, liouville_apply_mul]
    push_cast
    linear_combination (liouville m : ℝ) * (liouville (m + a) : ℝ) * hsq

lemma prime_dilation_sum (a p N : ℕ) (hp : 0 < p) :
    (∑ n ∈ Icc 1 N,
      ((liouville n : ℝ) / (n : ℝ)) *
        ((if p ∣ n then (1 : ℝ) else 0) * (liouville (n + p * a) : ℝ))) =
      (1 / (p : ℝ)) *
        ∑ m ∈ Icc 1 (N / p), (liouville m * liouville (m + a) : ℝ) / (m : ℝ) := by
  have himg : (Icc 1 (N / p)).image (fun m => p * m) = (Icc 1 N).filter (p ∣ ·) := by
    ext n
    simp only [mem_image, mem_Icc, mem_filter]
    constructor
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p m⟩
      · exact (Nat.le_mul_of_pos_left m hp).trans' hm1
      · rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hp).mp hm2
    · rintro ⟨⟨hn1, hn2⟩, m, rfl⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · by_contra hm0
        simp only [not_le, Nat.lt_one_iff] at hm0
        subst hm0
        omega
      · rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
        exact hn2
  have hinj : Set.InjOn (fun m : ℕ => p * m) (Icc 1 (N / p)) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  have hfilt :
      (∑ n ∈ Icc 1 N,
        ((liouville n : ℝ) / (n : ℝ)) *
          ((if p ∣ n then (1 : ℝ) else 0) * (liouville (n + p * a) : ℝ))) =
      ∑ n ∈ (Icc 1 N).filter (p ∣ ·),
        (liouville n * liouville (n + p * a) : ℝ) / (n : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [hfilt, ← himg, sum_image hinj, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [liouville_corr_mul p m a hp, Nat.cast_mul]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

lemma scale_truncation_bound (a p N : ℕ) (hp : 0 < p) :
    |(1 / (p : ℝ)) * (∑ n ∈ Icc 1 N, (liouville n * liouville (n + a) : ℝ) / (n : ℝ)) -
      (1 / (p : ℝ)) * (∑ m ∈ Icc 1 (N / p), (liouville m * liouville (m + a) : ℝ) / (m : ℝ))| ≤ 1 := by
  by_cases hN : N = 0
  · subst hN; simp
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hle : N / p ≤ N := Nat.div_le_self N p
  have hd0 : 0 ≤ N / p := Nat.zero_le _
  have hunion : Icc 1 (N / p) ∪ Ioc (N / p) N = Icc 1 N := by
    ext m
    simp only [mem_union, mem_Icc, mem_Ioc]
    have _ := hle
    have _ := hd0
    omega
  have hdisj : Disjoint (Icc 1 (N / p)) (Ioc (N / p) N) := by
    rw [disjoint_left]
    intro m hm1 hm2
    have := (mem_Icc.mp hm1).2
    have := (mem_Ioc.mp hm2).1
    omega
  have hdiff :
      (∑ n ∈ Icc 1 N, (liouville n * liouville (n + a) : ℝ) / (n : ℝ)) -
        (∑ m ∈ Icc 1 (N / p), (liouville m * liouville (m + a) : ℝ) / (m : ℝ)) =
      ∑ m ∈ Ioc (N / p) N, (liouville m * liouville (m + a) : ℝ) / (m : ℝ) := by
    rw [← hunion, sum_union hdisj]
    ring
  rw [← mul_sub, hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (p : ℝ))]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  rw [one_div, inv_mul_le_iff₀ hpR, mul_one]
  calc
    |∑ m ∈ Ioc (N / p) N, (liouville m * liouville (m + a) : ℝ) / (m : ℝ)|
      ≤ ∑ m ∈ Ioc (N / p) N, |(liouville m * liouville (m + a) : ℝ) / (m : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Ioc (N / p) N, (p : ℝ) / (N : ℝ) := by
        refine sum_le_sum fun m hm => ?_
        have hm_gt : N / p < m := (mem_Ioc.mp hm).1
        have hm1 : N / p + 1 ≤ m := Nat.succ_le_of_lt hm_gt
        have hpm : N < p * m := by
          calc
            N < N / p * p + p := Nat.lt_div_mul_add hp
            _ = p * (N / p + 1) := by ring
            _ ≤ p * m := Nat.mul_le_mul_left p hm1
        have hmpos_nat : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hm_gt
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hmpos_nat
        rw [abs_div, abs_mul, abs_of_pos hmpos]
        have hnum : |(liouville m : ℝ)| * |(liouville (m + a) : ℝ)| ≤ 1 := by
          simpa using mul_le_mul (abs_liouville_le m) (abs_liouville_le (m + a))
            (abs_nonneg _) zero_le_one
        calc
          |(liouville m : ℝ)| * |(liouville (m + a) : ℝ)| / (m : ℝ)
            ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right hnum hmpos.le
          _ ≤ (p : ℝ) / (N : ℝ) := by
            rw [div_le_div_iff₀ hmpos hNR, one_mul]
            exact_mod_cast hpm.le
    _ = ((Ioc (N / p) N).card : ℝ) * ((p : ℝ) / (N : ℝ)) := by simp
    _ ≤ (N : ℝ) * ((p : ℝ) / (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Nat.card_Ioc]
        exact_mod_cast Nat.sub_le N (N / p)
    _ = (p : ℝ) := by field_simp

lemma prime_interval_decomposition (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (a N : ℕ) :
    |(∑ p ∈ P, (1 / (p : ℝ))) *
        (∑ n ∈ Icc 1 N, (liouville n * liouville (n + a) : ℝ) / (n : ℝ)) -
      ((∑ n ∈ Icc 1 N, ((liouville n : ℝ) / (n : ℝ)) *
          ∑ p ∈ P, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) * (liouville (n + p * a) : ℝ)) +
        (∑ p ∈ P, (1 / (p : ℝ)) *
          ∑ n ∈ Icc 1 N, (liouville n * liouville (n + p * a) : ℝ) / (n : ℝ)))| ≤
      (P.card : ℝ) := by
  have hsplit :
      (∑ n ∈ Icc 1 N, ((liouville n : ℝ) / (n : ℝ)) *
          ∑ p ∈ P, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) * (liouville (n + p * a) : ℝ)) +
        (∑ p ∈ P, (1 / (p : ℝ)) *
          ∑ n ∈ Icc 1 N, (liouville n * liouville (n + p * a) : ℝ) / (n : ℝ)) =
      ∑ p ∈ P, ∑ n ∈ Icc 1 N,
        ((liouville n : ℝ) / (n : ℝ)) *
          ((if p ∣ n then (1 : ℝ) else 0) * (liouville (n + p * a) : ℝ)) := by
    have h1 :
        (∑ n ∈ Icc 1 N, ((liouville n : ℝ) / (n : ℝ)) *
            ∑ p ∈ P, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) * (liouville (n + p * a) : ℝ)) =
        ∑ p ∈ P, ∑ n ∈ Icc 1 N,
          ((liouville n : ℝ) / (n : ℝ)) *
            (((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) * (liouville (n + p * a) : ℝ)) := by
      simp_rw [mul_sum]
      exact sum_comm
    rw [h1]
    simp_rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun n _ => ?_
    ring
  rw [hsplit, sum_mul, ← sum_sub_distrib]
  calc
    |∑ p ∈ P, ((1 / (p : ℝ)) * (∑ n ∈ Icc 1 N, (liouville n * liouville (n + a) : ℝ) / (n : ℝ)) -
        ∑ n ∈ Icc 1 N, ((liouville n : ℝ) / (n : ℝ)) *
          ((if p ∣ n then (1 : ℝ) else 0) * (liouville (n + p * a) : ℝ)))|
      ≤ ∑ p ∈ P, |(1 / (p : ℝ)) * (∑ n ∈ Icc 1 N, (liouville n * liouville (n + a) : ℝ) / (n : ℝ)) -
          ∑ n ∈ Icc 1 N, ((liouville n : ℝ) / (n : ℝ)) *
            ((if p ∣ n then (1 : ℝ) else 0) * (liouville (n + p * a) : ℝ))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, (1 : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        rw [prime_dilation_sum a p N (hP p hp)]
        exact scale_truncation_bound a p N (hP p hp)
    _ = (P.card : ℝ) := by simp

lemma abel_sum_by_parts (c : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, c n / (n : ℝ)) =
      (∑ n ∈ Icc 1 N, c n) / (N : ℝ) +
        ∑ k ∈ range (N - 1),
          (∑ n ∈ Icc 1 (k + 1), c n) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction M with
  | zero =>
    simp
  | succ M ih =>
    have hM1 : 1 ≤ M + 1 := Nat.succ_pos M
    have hspec := ih hM1
    have hsplit : Icc 1 (M + 1 + 1) = insert (M + 1 + 1) (Icc 1 (M + 1)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnotmem : M + 1 + 1 ∉ Icc 1 (M + 1) := by
      simp only [mem_Icc]
      omega
    rw [hsplit, sum_insert hnotmem, sum_insert hnotmem]
    simp only [Nat.add_sub_cancel] at hspec ⊢
    rw [sum_range_succ, add_comm (c (M + 1 + 1) / _), hspec]
    have h1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((M + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast : ((M + 2 : ℕ) : ℝ) = ((M + 1 + 1 : ℕ) : ℝ) := by rfl
    rw [hcast]
    field_simp
    push_cast
    ring

lemma telescoping_inv_bound (M : ℕ) :
    (∑ k ∈ range M, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) ≤ 1 := by
  have hterm (k : ℕ) :
      (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) =
        1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 1 + 1 : ℕ) : ℝ) := by
    have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) := by rfl
    rw [hcast]
    field_simp
    push_cast
    ring
  simp_rw [hterm]
  rw [sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) M]
  have hnonneg : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
  simp only [Nat.zero_add, Nat.cast_one, div_one]
  linarith

lemma cesaro_to_log_transfer (P : Finset ℕ) (a : ℕ) {c : ℝ} (hc : 0 < c)
    (hces : ∀ᶠ k : ℕ in atTop,
      (∑ p ∈ P, (1 / (p : ℝ)) *
        |∑ n ∈ Icc 1 k, (liouville n * liouville (n + p * a) : ℝ)|) ≤ c * (k : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      |∑ p ∈ P, (1 / (p : ℝ)) *
        ∑ n ∈ Icc 1 N, (liouville n * liouville (n + p * a) : ℝ) / (n : ℝ)| ≤
        2 * c * Real.log (N : ℝ) := by
  let B : ℕ → ℝ := fun k =>
    ∑ p ∈ P, (1 / (p : ℝ)) * |∑ n ∈ Icc 1 k, (liouville n * liouville (n + p * a) : ℝ)|
  have hbdd_ev : ∀ᶠ k : ℕ in atTop, B k - c * (k : ℝ) ≤ 0 :=
    hces.mono fun k hk => sub_nonpos.mpr hk
  obtain ⟨D₀, hD₀⟩ := (isBoundedUnder_of_eventually_le hbdd_ev).bddAbove_range
  let D : ℝ := max D₀ 0
  have hD_nonneg : 0 ≤ D := le_max_right D₀ 0
  have hB_all (k : ℕ) : B k ≤ c * (k : ℝ) + D := by
    have hk : B k - c * (k : ℝ) ≤ D₀ := hD₀ (Set.mem_range_self k)
    have hDle : D₀ ≤ D := le_max_left D₀ 0
    linarith
  let Kγ : ℝ := max (Real.eulerMascheroniConstant + 1) 1
  have hharm_log : ∀ᶠ N : ℕ in atTop, (harmonic N : ℝ) - Real.log (N : ℝ) ≤ Kγ := by
    refine Real.tendsto_harmonic_sub_log.eventually (ge_mem_nhds ?_)
    have : Real.eulerMascheroniConstant < Real.eulerMascheroniConstant + 1 := by linarith
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hharm_log,
    hlog_top.eventually_ge_atTop (((Kγ + 1) * c + 2 * D) / c)] with N hN2 hhl hlog_big
  have hN1 : 1 ≤ N := by omega
  have hNR : (0 : ℝ) < N := by positivity
  have habs_p (p : ℕ) :
      |∑ n ∈ Icc 1 N, (liouville n * liouville (n + p * a) : ℝ) / (n : ℝ)| ≤
        |∑ n ∈ Icc 1 N, (liouville n * liouville (n + p * a) : ℝ)| / (N : ℝ) +
          ∑ k ∈ range (N - 1),
            |∑ n ∈ Icc 1 (k + 1), (liouville n * liouville (n + p * a) : ℝ)| /
              (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
    rw [abel_sum_by_parts (fun n => (liouville n * liouville (n + p * a) : ℝ)) N hN1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hNR]
    gcongr
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine sum_congr rfl fun k _ => ?_
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) :=
      mul_pos (by positivity) (by positivity)
    rw [abs_div, abs_of_pos hkpos]
  have hsum_abs :
      |∑ p ∈ P, (1 / (p : ℝ)) *
        ∑ n ∈ Icc 1 N, (liouville n * liouville (n + p * a) : ℝ) / (n : ℝ)| ≤
      B N / (N : ℝ) +
        ∑ k ∈ range (N - 1), B (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
    calc
      |∑ p ∈ P, (1 / (p : ℝ)) *
          ∑ n ∈ Icc 1 N, (liouville n * liouville (n + p * a) : ℝ) / (n : ℝ)|
        ≤ ∑ p ∈ P, (1 / (p : ℝ)) *
            |∑ n ∈ Icc 1 N, (liouville n * liouville (n + p * a) : ℝ) / (n : ℝ)| := by
            refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine sum_congr rfl fun p _ => ?_
            rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ∑ p ∈ P, (1 / (p : ℝ)) *
            (|∑ n ∈ Icc 1 N, (liouville n * liouville (n + p * a) : ℝ)| / (N : ℝ) +
              ∑ k ∈ range (N - 1),
                |∑ n ∈ Icc 1 (k + 1), (liouville n * liouville (n + p * a) : ℝ)| /
                  (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) := by
            refine sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_left (habs_p p) (by positivity)
      _ = B N / (N : ℝ) +
            ∑ k ∈ range (N - 1), B (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
            simp only [B, mul_add, sum_add_distrib, sum_div, mul_div_assoc, mul_sum]
            rw [sum_comm]
  have hBN : B N / (N : ℝ) ≤ c + D := by
    calc
      B N / (N : ℝ) ≤ (c * (N : ℝ) + D) / (N : ℝ) :=
        div_le_div_of_nonneg_right (hB_all N) hNR.le
      _ = c + D / (N : ℝ) := by field_simp
      _ ≤ c + D := by
        have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        have hDN : D / (N : ℝ) ≤ D / 1 := div_le_div_of_nonneg_left hD_nonneg zero_lt_one h1N
        linarith
  have hBsum :
      (∑ k ∈ range (N - 1), B (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) ≤
        c * (harmonic N : ℝ) + D := by
    calc
      (∑ k ∈ range (N - 1), B (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)))
        ≤ ∑ k ∈ range (N - 1),
            (c / ((k + 1 : ℕ) : ℝ) +
              D * ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)))) := by
          refine sum_le_sum fun k _ => ?_
          have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          calc
            B (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))
              ≤ (c * ((k + 1 : ℕ) : ℝ) + D) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_right (hB_all (k + 1)) (mul_pos hk1 hk2).le
            _ = c / ((k + 2 : ℕ) : ℝ) +
                  D * ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) := by
                field_simp
            _ ≤ c / ((k + 1 : ℕ) : ℝ) +
                  D * ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) := by
                have hcdiv : c / ((k + 2 : ℕ) : ℝ) ≤ c / ((k + 1 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_left hc.le hk1 (by exact_mod_cast Nat.le_succ (k + 1))
                linarith
      _ = c * (∑ k ∈ range (N - 1), ((k : ℝ) + 1)⁻¹) +
            D * (∑ k ∈ range (N - 1), (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) := by
          simp only [sum_add_distrib, ← mul_sum, div_eq_mul_inv, one_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ c * (harmonic N : ℝ) + D * 1 := by
          have hharmN : (harmonic N : ℝ) = ∑ k ∈ range N, ((k : ℝ) + 1)⁻¹ := by
            simp [harmonic]
          have hsub : (∑ k ∈ range (N - 1), ((k : ℝ) + 1)⁻¹) ≤ (harmonic N : ℝ) := by
            rw [hharmN]
            refine sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => ((k : ℝ) + 1)⁻¹)
              (range_mono (Nat.sub_le N 1)) ?_
            intro i _ _
            positivity
          have htel := telescoping_inv_bound (N - 1)
          nlinarith
      _ = c * (harmonic N : ℝ) + D := by ring
  have hharm_le : c * (harmonic N : ℝ) ≤ c * Real.log (N : ℝ) + Kγ * c := by
    have : (harmonic N : ℝ) ≤ Real.log (N : ℝ) + Kγ := by linarith
    nlinarith
  have h2D : (Kγ + 1) * c + 2 * D ≤ c * Real.log (N : ℝ) := by
    have := (div_le_iff₀ hc).mp hlog_big
    linarith
  linarith [hsum_abs, hBN, hBsum, hharm_le, h2D]

theorem main : H1 → H2 →
    type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point := by
  intro h1 h2 a ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / 5
  have hη : 0 < η := by positivity
  obtain ⟨W₀, H₀, hH₀, h2_spec⟩ := h2 a ha η hη
  obtain ⟨F, hF_valid, h1_ev⟩ := h1 a ha η hη W₀ H₀ hH₀
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hF_ev : ∀ᶠ N : ℕ in atTop, ∀ q ∈ F,
      let P := (Icc q.1 q.2).filter Nat.Prime
      let HP := ∑ p ∈ P, (1 / (p : ℝ))
      (P.card : ℝ) ≤ η * HP * Real.log (N : ℝ) ∧
        |∑ p ∈ P, (1 / (p : ℝ)) *
          ∑ n ∈ Icc 1 N, (liouville n * liouville (n + p * a) : ℝ) / (n : ℝ)| ≤
          2 * η * HP * Real.log (N : ℝ) := by
    rw [Finset.eventually_all]
    intro q hq
    obtain ⟨hqW, hqH⟩ := hF_valid q hq
    let P := (Icc q.1 q.2).filter Nat.Prime
    let HP := ∑ p ∈ P, (1 / (p : ℝ))
    have hHP_pos : 0 < HP := lt_of_lt_of_le hH₀ hqH
    have hηHP : 0 < η * HP := mul_pos hη hHP_pos
    have hcard_ev : ∀ᶠ N : ℕ in atTop, (P.card : ℝ) ≤ η * HP * Real.log (N : ℝ) := by
      filter_upwards [hlog_top.eventually_ge_atTop ((P.card : ℝ) / (η * HP))] with N hN
      have := (div_le_iff₀ hηHP).mp hN
      linarith
    have hces := h2_spec q.1 q.2 hqW hqH
    have hlog_ev := cesaro_to_log_transfer P a hηHP hces
    filter_upwards [hcard_ev, hlog_ev] with N h1N h2N
    exact ⟨h1N, by simpa only [mul_assoc] using h2N⟩
  filter_upwards [hlog_top.eventually_gt_atTop 0, h1_ev, hF_ev] with N hlog_pos h1N hFN
  obtain ⟨q, hqF, h1q⟩ := h1N
  obtain ⟨_, hqH⟩ := hF_valid q hqF
  obtain ⟨hcard_q, h2q⟩ := hFN q hqF
  let P := (Icc q.1 q.2).filter Nat.Prime
  let HP := ∑ p ∈ P, (1 / (p : ℝ))
  have hHP_pos : 0 < HP := lt_of_lt_of_le hH₀ hqH
  have hP_pos : ∀ p ∈ P, 0 < p := fun p hp => (mem_filter.mp hp).2.pos
  have hdecomp := prime_interval_decomposition P hP_pos a N
  let S := ∑ n ∈ Icc 1 N, (liouville n * liouville (n + a) : ℝ) / (n : ℝ)
  let E1 := ∑ n ∈ Icc 1 N, ((liouville n : ℝ) / (n : ℝ)) *
    ∑ p ∈ P, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) * (liouville (n + p * a) : ℝ)
  let E2 := ∑ p ∈ P, (1 / (p : ℝ)) *
    ∑ n ∈ Icc 1 N, (liouville n * liouville (n + p * a) : ℝ) / (n : ℝ)
  have htri : |HP * S| ≤ |HP * S - (E1 + E2)| + |E1| + |E2| := by
    have h12 : |HP * S - (E1 + E2) + (E1 + E2)| ≤ |HP * S - (E1 + E2)| + |E1 + E2| :=
      abs_add_le _ _
    have h23 : |E1 + E2| ≤ |E1| + |E2| := abs_add_le _ _
    have hid : HP * S - (E1 + E2) + (E1 + E2) = HP * S := sub_add_cancel _ _
    rw [hid] at h12
    linarith
  have hHPS : HP * |S| ≤ 4 * η * HP * Real.log (N : ℝ) := by
    have habs_mul : |HP * S| = HP * |S| := by
      rw [abs_mul, abs_of_pos hHP_pos]
    rw [← habs_mul]
    have hd : |HP * S - (E1 + E2)| ≤ (P.card : ℝ) := hdecomp
    have he1 : |E1| ≤ η * HP * Real.log (N : ℝ) := h1q
    have he2 : |E2| ≤ 2 * η * HP * Real.log (N : ℝ) := h2q
    linarith
  have hS_le : |S| ≤ 4 * η * Real.log (N : ℝ) := by
    have : HP * |S| ≤ HP * (4 * η * Real.log (N : ℝ)) := by linarith
    exact le_of_mul_le_mul_left this hHP_pos
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog_pos]
  have hdiv : |S| / Real.log (N : ℝ) ≤ 4 * η := (div_le_iff₀ hlog_pos).mpr hS_le
  have h45 : 4 * η < ε := by
    dsimp [η]
    linarith
  exact lt_of_le_of_lt hdiv h45

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3
