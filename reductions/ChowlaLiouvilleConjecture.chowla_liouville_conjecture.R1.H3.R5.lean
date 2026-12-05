import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3
-- Credit: @chunter18

/-!
# Odd-order Cesàro Chowla from window smoothing and the Tao–Teräväinen machinery

Write `A_c(N) = (1/N) ∑_{n ≤ N} λ(n) ∏_{i<k} λ(n + c g_i)` for the Cesàro correlation of `k + 1`
values of the Liouville function with the shifts dilated by `c`, and `avg_P` for the
`1/p`-weighted average over the primes of a window `P = (H, H']`.

This sharpens reduction `R1.H3.R4` (scale invariance). Tracking the scales honestly in the
Tao–Teräväinen sign argument (*Odd order cases of the logarithmically averaged Chowla
conjecture*, J. Théor. Nombres Bordeaux 30 (2018)), the entropy decrement relates `A_{ap}(N)` to
`A_a(N/p)` at every scale with no hypothesis, and the only additional input needed is that the
correlation at scale `N` is close to its average over the nearby scales `N/p`:

* `H2` (window smoothing, the only open input for the odd case):
  `A_1(N) - avg_{p ∈ (H₁, H₂]} A_1(⌊N/p⌋) → 0` for long prime windows. This follows from scale
  invariance, and it is exactly what excludes correlations supported on sparse windows of scales,
  the obstruction left by the methods (the exceptional set of Tao–Teräväinen, Algebra & Number
  Theory 13 (2019)).
* `H3` (entropy decrement, Cesàro, before any change of scale; Tao–Teräväinen 2018,
  Propositions 4.2–4.3) and `H4` (their comparison (11), via Theorem 3.2 and the Gowers uniformity
  of the W-tricked von Mangoldt function of Green, Tao and Ziegler), as in `R1.H3.R4`.

`H1` is the even-order case, which this route does not touch.

`main` proves:
1. the exact identity `T_p(a, N) + A_{ap}(N) + (p/N) ∑_{m ≤ N/p} λ(m) ∏ λ(m + a g_i) = 0`, where
   `T_p(a, N) = (1/N) ∑_{n ≤ N} (p 1_{p ∣ n} - 1) λ(n) ∏ λ(n + a p g_i)`; hence
   `T_p(a, N) + A_a(⌊N/p⌋) + A_{ap}(N) → 0` for fixed `a, p`, with no hypothesis;
2. the uniform choice of windows `P₁ = (H₁, H₂]`, `P₂ = (H₃, H₄]` and of the scale;
3. the sign argument at honest scales. With `G = avg_{p ∈ P₂} A_1(⌊N/p⌋)`:
   `G ≈ avg_{p ∈ P₂} avg_{q ∈ P₁} A_1(⌊⌊N/p⌋/q⌋)` (`H2` on `P₁` at the scales `⌊N/p⌋`)
   `≈ -avg_p avg_q A_q(⌊N/p⌋)` (`H3`, `a = 1`, on `P₁` at the scales `⌊N/p⌋`)
   `≈ avg_q avg_p A_{qp}(N)` (`H3`, `a = q`, on `P₂` at the scale `N`)
   `≈ avg_{p ∈ P₂} A_p(N)` (`H4`) `≈ -G` (`H3`, `a = 1`, on `P₂`), so `G ≈ 0`, and `A_1(N) ≈ G`
   by `H2` on `P₂`. Hence `|A_1(N)| ≤ 5ε`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5

open Filter Topology

/-- Chowla's conjecture for an even number `k + 1 ≥ 4` of points (not addressed here). -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ))
      atTop (𝓝 0)



/-- Window smoothing: the correlation at scale `N` is close to its `1/p`-weighted average over the
scales `⌊N/p⌋`, `p` a prime in a long window. -/
def H2 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ H₁ : ℕ, L ≤ H₁ → ∃ L' : ℕ, ∀ H₂ : ℕ, L' ≤ H₂ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |(∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ) -
          (∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
            ((∑ n ∈ Finset.Icc 1 (N / p), (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / ((N / p : ℕ) : ℝ)) / p) /
            (∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ))| ≤ ε

/-- Entropy decrement for Cesàro averages (Tao–Teräväinen), before any change of scale. -/
def H3 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∀ a : ℕ, 1 ≤ a → ∃ L : ℕ, ∀ H₁ : ℕ, L ≤ H₁ → ∃ L' : ℕ, ∀ H₂ : ℕ, L' ≤ H₂ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
          |(∑ n ∈ Finset.Icc 1 N, ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) *
              (ArithmeticFunction.liouville n : ℝ) *
                ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ)) / (N : ℝ)| / p ≤
          ε * ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ)

/-- Comparison of single and double prime averages (Tao–Teräväinen 2018, (11)), for Cesàro
correlations. -/
def H4 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ L₁ : ℕ, ∀ H₁ : ℕ, L₁ ≤ H₁ → ∃ L₂ : ℕ, ∀ H₂ : ℕ, L₂ ≤ H₂ →
      ∃ L₃ : ℕ, ∀ H₃ : ℕ, L₃ ≤ H₃ → ∃ L₄ : ℕ, ∀ H₄ : ℕ, L₄ ≤ H₄ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |(∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime,
            ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) / (N : ℝ)) / p) /
            (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ)) -
          (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
            ((∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime,
              ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
                ∏ i : Fin k, (ArithmeticFunction.liouville (n + q * p * g i) : ℝ)) / (N : ℝ)) / p) /
              (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ))) / q) /
            (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (q : ℝ))| ≤ ε

/-- Finitely many eventual thresholds can be taken uniform. -/
lemma finset_uniform {α : Type*} (S : Finset α) (Q : α → ℕ → Prop)
    (h : ∀ a ∈ S, ∃ L : ℕ, ∀ H : ℕ, L ≤ H → Q a H) :
    ∃ L : ℕ, ∀ a ∈ S, ∀ H : ℕ, L ≤ H → Q a H := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨L1, h1⟩ := h a (Finset.mem_insert_self a S)
    obtain ⟨L2, h2⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ⟨max L1 L2, fun b hb H hH => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact h1 H (le_trans (le_max_left _ _) hH)
    · exact h2 b hb H (le_trans (le_max_right _ _) hH)

/-- Weighted averages split over sums. -/
lemma wavg_add (S : Finset ℕ) (F G : ℕ → ℝ) (W : ℝ) :
    (∑ p ∈ S, (F p + G p) / p) / W = (∑ p ∈ S, F p / p) / W + (∑ p ∈ S, G p / p) / W := by
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => add_div _ _ _)

/-- The weighted average of a constant. -/
lemma wavg_const (S : Finset ℕ) (c : ℝ) (hW : (∑ p ∈ S, 1 / (p : ℝ)) ≠ 0) :
    (∑ p ∈ S, c / p) / (∑ p ∈ S, 1 / (p : ℝ)) = c := by
  have : ∑ p ∈ S, c / (p : ℝ) = c * ∑ p ∈ S, 1 / (p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [this, mul_div_assoc, div_self hW, mul_one]

/-- `|avg F| ≤ avg |F|`. -/
lemma abs_wavg_le (S : Finset ℕ) (F : ℕ → ℝ) :
    |(∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ))| ≤
      (∑ p ∈ S, |F p| / p) / (∑ p ∈ S, 1 / (p : ℝ)) := by
  have hW : 0 ≤ ∑ p ∈ S, 1 / (p : ℝ) := Finset.sum_nonneg (fun p _ => by positivity)
  rw [abs_div, abs_of_nonneg hW]
  apply div_le_div_of_nonneg_right _ hW
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl (fun p _ => by rw [abs_div, Nat.abs_cast])

/-- A pointwise bound passes to the weighted average. -/
lemma wavg_le (S : Finset ℕ) (F : ℕ → ℝ) (c : ℝ) (hW : 0 < ∑ p ∈ S, 1 / (p : ℝ))
    (hF : ∀ p ∈ S, F p ≤ c) :
    (∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ)) ≤ c := by
  rw [div_le_iff₀ hW, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have h1 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_right (hF p hp) h1
  calc F p / p = F p * (1 / p) := by ring
    _ ≤ c * (1 / p) := this

/-- A prime window `(H, 2H]` is nonempty (Bertrand). -/
lemma primes_nonempty {H H' : ℕ} (hH : 1 ≤ H) (hH' : 2 * H ≤ H') :
    ((Finset.Ioc H H').filter Nat.Prime).Nonempty := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul H (by omega)
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, le_trans hle hH'⟩, hp⟩⟩

lemma wsum_pos {H H' : ℕ} (hH : 1 ≤ H) (hH' : 2 * H ≤ H') :
    0 < ∑ p ∈ (Finset.Ioc H H').filter Nat.Prime, 1 / (p : ℝ) := by
  apply Finset.sum_pos _ (primes_nonempty hH hH')
  intro p hp
  have := (Finset.mem_filter.mp hp).2.pos
  positivity

/-- `λ(p m) = -λ(m)` for a prime `p`. -/
lemma liouville_prime_mul {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (ArithmeticFunction.liouville (p * m) : ℝ) = -(ArithmeticFunction.liouville m : ℝ) := by
  rw [ArithmeticFunction.liouville_apply_mul,
    ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp]
  push_cast
  ring

/-- `|λ(n)| ≤ 1`. -/
lemma abs_liouville_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ArithmeticFunction.liouville_apply hn.ne']
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

/-- Each term of a correlation sum has absolute value at most `1`. -/
lemma abs_term_le_one {k : ℕ} (s : Fin k → ℕ) (n : ℕ) :
    |(ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + s i) : ℝ)| ≤ 1 := by
  rw [abs_mul, Finset.abs_prod]
  have h1 := abs_liouville_le_one n
  have h2 : ∏ i : Fin k, |(ArithmeticFunction.liouville (n + s i) : ℝ)| ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => abs_liouville_le_one _)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one
    _ = 1 := one_mul 1

/-- Partial sums of a sequence bounded by `1` grow by at most `1` per step. -/
lemma abs_sum_Icc_sub_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (N d : ℕ) :
    |∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n| ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
    calc |∑ n ∈ Finset.Icc 1 (N + d), f n + f (N + d + 1) - ∑ n ∈ Finset.Icc 1 N, f n|
        = |(∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n) + f (N + d + 1)| := by
          ring_nf
      _ ≤ |∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n| + |f (N + d + 1)| :=
          abs_add_le _ _
      _ ≤ d + 1 := add_le_add ih (hf _)
      _ = ((d + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Lipschitz bound for Cesàro averages of a sequence bounded by `1`. -/
lemma abs_avg_sub_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) {N N' : ℕ} (hNN : N ≤ N') (hN : 0 < N) :
    |(∑ n ∈ Finset.Icc 1 N', f n) / (N' : ℝ) - (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ)| ≤
      2 * ((N' : ℝ) - N) / N' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN'r : (0 : ℝ) < ((N + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + d by omega)
  set S := ∑ n ∈ Finset.Icc 1 N, f n with hS
  set S' := ∑ n ∈ Finset.Icc 1 (N + d), f n with hS'
  have hdiff : |S' - S| ≤ d := abs_sum_Icc_sub_le f hf N d
  have hSN : |S| ≤ N := by
    have := abs_sum_Icc_sub_le f hf 0 N
    simpa using this
  have hcast : ((N + d : ℕ) : ℝ) = (N : ℝ) + d := by push_cast; ring
  rw [div_sub_div _ _ hN'r.ne' hNr.ne', abs_div, abs_of_pos (mul_pos hN'r hNr),
    div_le_div_iff₀ (mul_pos hN'r hNr) hN'r, hcast]
  have key : S' * N - ((N : ℝ) + d) * S = (S' - S) * N - d * S := by ring
  rw [key]
  have h1 : |(S' - S) * N| ≤ d * N := by
    rw [abs_mul, abs_of_pos hNr]
    exact mul_le_mul_of_nonneg_right hdiff hNr.le
  have h2 : |(d : ℝ) * S| ≤ d * N := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    exact mul_le_mul_of_nonneg_left hSN (Nat.cast_nonneg d)
  have h3 := abs_sub _ _ |>.trans (add_le_add h1 h2)
  have hpos : (0 : ℝ) ≤ (N : ℝ) + d := by positivity
  calc |(S' - S) * N - d * S| * ((N : ℝ) + d) ≤ (d * N + d * N) * ((N : ℝ) + d) :=
        mul_le_mul_of_nonneg_right h3 hpos
    _ = 2 * ((N : ℝ) + d - N) * (((N : ℝ) + d) * N) := by ring

/-- The exact dilation identity for an odd number of points. -/
lemma dilation_identity {k : ℕ} (hk : Even k) (s : Fin k → ℕ) {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * s i) : ℝ) =
      -∑ m ∈ Finset.Icc 1 M,
        (ArithmeticFunction.liouville m : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (m + s i) : ℝ) := by
  have hset : (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n) =
      (Finset.Icc 1 M).map ⟨(p * ·), mul_right_injective₀ hp.ne_zero⟩ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at h1
        · exact hm
      · exact Nat.le_of_mul_le_mul_left h2 hp.pos
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by omega)),
        Nat.mul_le_mul_left p h2⟩, dvd_mul_right p m⟩
  rw [hset, Finset.sum_map, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Function.Embedding.coeFn_mk]
  have hprod : ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * s i) : ℝ) =
      ∏ i : Fin k, (ArithmeticFunction.liouville (m + s i) : ℝ) := by
    simp_rw [← mul_add, liouville_prime_mul hp]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hk.neg_one_pow, one_mul]
  rw [hprod, liouville_prime_mul hp]
  ring



/-- Partial sums of a sequence bounded by `1` are at most `M` in absolute value. -/
lemma abs_sum_Icc_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (M : ℕ) :
    |∑ n ∈ Finset.Icc 1 M, f n| ≤ M := by
  have h := abs_sum_Icc_sub_le f hf 0 M
  simpa using h


/-- The two orders of a weighted double average agree. -/
lemma wavg_swap (P Q : Finset ℕ) (f : ℕ → ℕ → ℝ) (WP WQ : ℝ) :
    (∑ q ∈ Q, ((∑ p ∈ P, f q p / p) / WP) / q) / WQ =
      (∑ p ∈ P, ((∑ q ∈ Q, f q p / q) / WQ) / p) / WP := by
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- A pointwise bound on `|F|` bounds the absolute value of the weighted average. -/
lemma abs_wavg_le_of (S : Finset ℕ) (F : ℕ → ℝ) (c : ℝ) (hW : 0 < ∑ p ∈ S, 1 / (p : ℝ))
    (hF : ∀ p ∈ S, |F p| ≤ c) :
    |(∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ))| ≤ c :=
  (abs_wavg_le S F).trans (wavg_le S (fun p => |F p|) c hW hF)

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1.H3 := by
  intro heven hwin hent hcomp k hk g hg hpos
  rcases Nat.even_or_odd k with hke | hko
  swap
  · have hk3 : 3 ≤ k := by
      obtain ⟨m, rfl⟩ := hko
      omega
    exact heven k hk3 hko g hg hpos
  -- an odd number `k + 1` of points
  set S : ℕ → ℕ → ℝ := fun c M => ∑ n ∈ Finset.Icc 1 M,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ) with hS
  set A : ℕ → ℕ → ℝ := fun c N => (∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ) with hA
  set T : ℕ → ℕ → ℕ → ℝ := fun a p N => (∑ n ∈ Finset.Icc 1 N,
      ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) * (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ)) / (N : ℝ) with hT
  have hAS : ∀ c N, A c N = S c N / N := fun _ _ => rfl
  have hSbd : ∀ c M, |S c M| ≤ M := fun c M =>
    abs_sum_Icc_le _ (fun n => abs_term_le_one (fun i => c * g i) n) M
  -- step 1: the exact identity
  have hid : ∀ a p N : ℕ, p.Prime →
      T a p N + A a N + A (a * p) N = (S a N - p * S a (N / p)) / N := by
    intro a p N hp
    have hfilt : (Finset.Icc 1 N).filter (fun n => p ∣ n) =
        (Finset.Icc 1 (p * (N / p))).filter (fun n => p ∣ n) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩
        refine ⟨⟨h1, Nat.mul_le_mul_left p ?_⟩, dvd_mul_right p t⟩
        exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact h2)
      · rintro ⟨⟨h1, h2⟩, hd⟩
        exact ⟨⟨h1, le_trans h2 (Nat.mul_div_le N p)⟩, hd⟩
    have hfsum : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ) = -S a (N / p) := by
      rw [hfilt]
      calc ∑ n ∈ (Finset.Icc 1 (p * (N / p))).filter (fun n => p ∣ n),
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ)
          = ∑ n ∈ (Finset.Icc 1 (p * (N / p))).filter (fun n => p ∣ n),
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * (a * g i)) : ℝ) := by
            apply Finset.sum_congr rfl
            intro n _
            congr 1
            apply Finset.prod_congr rfl
            intro i _
            rw [show a * p * g i = p * (a * g i) by ring]
        _ = -∑ m ∈ Finset.Icc 1 (N / p), (ArithmeticFunction.liouville m : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (m + a * g i) : ℝ) :=
            dilation_identity hke (fun i => a * g i) hp (N / p)
        _ = -S a (N / p) := rfl
    have hsum : ∑ n ∈ Finset.Icc 1 N, ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) *
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ) =
        (p : ℝ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ) - S (a * p) N := by
      rw [Finset.sum_filter, Finset.mul_sum]
      simp only [hS]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> ring
    simp only [hT, hA]
    rw [hsum, hfsum]
    simp only [hS]
    ring
  -- step 1': with scale invariance, `T_p(a, N) + A_a(N) + A_{ap}(N) → 0`
  -- step 1: `T_p(a, N) + A_a(⌊N/p⌋) + A_{ap}(N) → 0`, with no hypothesis
  have hpt : ∀ a : ℕ, 1 ≤ a → ∀ p : ℕ, p.Prime →
      Tendsto (fun N : ℕ => T a p N + A a (N / p) + A (a * p) N) atTop (𝓝 0) := by
    intro a _ p hp
    have h3 : Tendsto (fun N : ℕ => A a (N / p) - p * S a (N / p) / N) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ))
      filter_upwards [eventually_ge_atTop p] with N hN
      have hMpos : 0 < N / p := Nat.div_pos hN hp.pos
      have hMr : (0 : ℝ) < ((N / p : ℕ) : ℝ) := by exact_mod_cast hMpos
      have hNr : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hp.pos hN)
      have hle : (p : ℝ) * ((N / p : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N p
      have hlt : (N : ℝ) < p * ((N / p : ℕ) : ℝ) + p := by
        have := Nat.lt_div_mul_add (a := N) hp.pos
        have h' : N < p * (N / p) + p := by linarith [mul_comm (N / p) p]
        exact_mod_cast h'
      rw [Real.norm_eq_abs, hAS]
      have key : S a (N / p) / ((N / p : ℕ) : ℝ) - p * S a (N / p) / N =
          S a (N / p) * (1 / ((N / p : ℕ) : ℝ) - p / N) := by ring
      rw [key, abs_mul]
      have hnn : 0 ≤ 1 / ((N / p : ℕ) : ℝ) - p / N := by
        rw [sub_nonneg, div_le_div_iff₀ hNr hMr]
        linarith
      rw [abs_of_nonneg hnn]
      calc |S a (N / p)| * (1 / ((N / p : ℕ) : ℝ) - p / N)
          ≤ ((N / p : ℕ) : ℝ) * (1 / ((N / p : ℕ) : ℝ) - p / N) :=
            mul_le_mul_of_nonneg_right (hSbd a (N / p)) hnn
        _ = (N - p * ((N / p : ℕ) : ℝ)) / N := by field_simp
        _ ≤ p / N := by
            apply div_le_div_of_nonneg_right _ hNr.le
            linarith
    refine h3.congr (fun N => ?_)
    have := hid a p N hp
    rw [hAS a N] at this
    linear_combination -this
  -- the target, in terms of `A 1`
  have hA1 : ∀ M : ℕ, (∑ n ∈ Finset.Icc 1 M,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (M : ℝ) = A 1 M := by
    intro M
    simp only [hA, one_mul]
  simp_rw [hA1]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / 10 with hη
  have hη0 : 0 < η := by positivity
  -- step 2: windows `P₁ = (H₁, H₂]`, `P₂ = (H₃, H₄]` and the scale
  obtain ⟨L₁, hL₁⟩ := hcomp k hke g hg hpos η hη0
  obtain ⟨La, hLa⟩ := hent k hke g hg hpos η hη0 1 le_rfl
  obtain ⟨LW, hLW⟩ := hwin k hke g hg hpos η hη0
  set H₁ := max (max L₁ La) (max LW 1) with hH₁
  have hH₁1 : 1 ≤ H₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨L₂, hL₂⟩ := hL₁ H₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨La', hLa'⟩ := hLa H₁ (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨LW', hLW'⟩ := hLW H₁ (le_trans (le_max_left _ _) (le_max_right _ _))
  set H₂ := max (max L₂ La') (max LW' (2 * H₁)) with hH₂
  have hH₂H₁ : 2 * H₁ ≤ H₂ := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨L₃, hL₃⟩ := hL₂ H₂ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Na, hNa⟩ := hLa' H₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨NW1, hNW1⟩ := hLW' H₂ (le_trans (le_max_left _ _) (le_max_right _ _))
  set P₁ := (Finset.Ioc H₁ H₂).filter Nat.Prime with hP₁
  obtain ⟨LP, hLP⟩ := finset_uniform P₁ (fun q H₃ => ∃ L' : ℕ, ∀ H₄ : ℕ, L' ≤ H₄ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, |T q p N| / p ≤
          η * ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ))
    (fun q hq => hent k hke g hg hpos η hη0 q (Finset.mem_filter.mp hq).2.one_lt.le)
  set H₃ := max (max L₃ La) (max (max LP LW) (2 * H₂)) with hH₃
  have hH₃1 : 1 ≤ H₃ := by
    have : 1 ≤ 2 * H₂ := by omega
    exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨L₄, hL₄⟩ := hL₃ H₃ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Lb', hLb'⟩ := hLa H₃ (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨LW'', hLW''⟩ := hLW H₃
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨LP', hLP'⟩ := finset_uniform P₁ (fun q H₄ => ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, |T q p N| / p ≤
          η * ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ))
    (fun q hq => hLP q hq H₃
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
  set H₄ := max (max L₄ Lb') (max (max LP' LW'') (2 * H₃)) with hH₄
  have hH₄H₃ : 2 * H₃ ≤ H₄ := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨Nc, hNc⟩ := hL₄ H₄ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Nb, hNb⟩ := hLb' H₄ (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨NW2, hNW2⟩ := hLW'' H₄
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  set P₂ := (Finset.Ioc H₃ H₄).filter Nat.Prime with hP₂
  obtain ⟨NP, hNP⟩ := finset_uniform P₁ (fun q N =>
        ∑ p ∈ P₂, |T q p N| / p ≤ η * ∑ p ∈ P₂, 1 / (p : ℝ))
    (fun q hq => hLP' q hq H₄
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hW₁ : 0 < ∑ p ∈ P₁, 1 / (p : ℝ) := wsum_pos hH₁1 hH₂H₁
  have hW₂ : 0 < ∑ p ∈ P₂, 1 / (p : ℝ) := wsum_pos hH₃1 hH₄H₃
  set W₁ := ∑ p ∈ P₁, 1 / (p : ℝ) with hW₁def
  set W₂ := ∑ p ∈ P₂, 1 / (p : ℝ) with hW₂def
  -- pointwise bounds for the finitely many `(a, p)` involved
  have hev1 : ∀ᶠ N in atTop, ∀ p ∈ P₂, |T 1 p N + A 1 (N / p) + A (1 * p) N| < η := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have := Metric.tendsto_nhds.mp (hpt 1 le_rfl p (Finset.mem_filter.mp hp).2) η hη0
    filter_upwards [this] with N hN
    rw [Real.dist_eq, sub_zero] at hN
    exact hN
  have hev2 : ∀ᶠ N in atTop, ∀ qp ∈ P₁ ×ˢ P₂,
      |T qp.1 qp.2 N + A qp.1 (N / qp.2) + A (qp.1 * qp.2) N| < η := by
    rw [Filter.eventually_all_finset]
    intro qp hqp
    have hq := (Finset.mem_filter.mp (Finset.mem_product.mp hqp).1).2
    have hp := (Finset.mem_filter.mp (Finset.mem_product.mp hqp).2).2
    have := Metric.tendsto_nhds.mp (hpt qp.1 hq.one_lt.le qp.2 hp) η hη0
    filter_upwards [this] with N hN
    rw [Real.dist_eq, sub_zero] at hN
    exact hN
  have hev3 : ∀ᶠ M in atTop, ∀ q ∈ P₁, |T 1 q M + A 1 (M / q) + A (1 * q) M| < η := by
    rw [Filter.eventually_all_finset]
    intro q hq
    have := Metric.tendsto_nhds.mp (hpt 1 le_rfl q (Finset.mem_filter.mp hq).2) η hη0
    filter_upwards [this] with M hM
    rw [Real.dist_eq, sub_zero] at hM
    exact hM
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp (hev1.and hev2)
  obtain ⟨Me, hMe⟩ := eventually_atTop.mp hev3
  set M₀ := max (max Me Na) NW1 with hM₀
  refine ⟨max (max (max Nb Nc) (max NP NW2)) (max Ne ((M₀ + 1) * H₄)), fun N hN => ?_⟩
  have hNb' : Nb ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN
  have hNc' : Nc ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN
  have hNP' : NP ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hN
  have hNW2' : NW2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hN
  have hNe' : Ne ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNM : (M₀ + 1) * H₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNp : ∀ p ∈ P₂, M₀ ≤ N / p := by
    intro p hp
    have hpH : p ≤ H₄ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.pos
    rw [Nat.le_div_iff_mul_le hp0]
    calc M₀ * p ≤ M₀ * H₄ := Nat.mul_le_mul_left _ hpH
      _ ≤ (M₀ + 1) * H₄ := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ N := hNM
  obtain ⟨hp1, hp2⟩ := hNe N hNe'
  have hp3 : ∀ p ∈ P₂, ∀ q ∈ P₁, |T 1 q (N / p) + A 1 (N / p / q) + A (1 * q) (N / p)| < η :=
    fun p hp => hMe (N / p) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hNp p hp))
  -- entropy, comparison and window bounds at the relevant scales
  have eE1P2 : ∑ p ∈ P₂, |T 1 p N| / p ≤ η * W₂ := hNb N hNb'
  have eEqP2 : ∀ q ∈ P₁, ∑ p ∈ P₂, |T q p N| / p ≤ η * W₂ := fun q hq => hNP q hq N hNP'
  have eE1P1 : ∀ p ∈ P₂, ∑ q ∈ P₁, |T 1 q (N / p)| / q ≤ η * W₁ :=
    fun p hp => hNa (N / p) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hNp p hp))
  have eC : |(∑ p ∈ P₂, A p N / p) / W₂ -
      (∑ q ∈ P₁, ((∑ p ∈ P₂, A (q * p) N / p) / W₂) / q) / W₁| ≤ η := hNc N hNc'
  have eW2 : |A 1 N - (∑ p ∈ P₂, A 1 (N / p) / p) / W₂| ≤ η := by
    have := hNW2 N hNW2'
    simp only [hA1] at this
    exact this
  have eW1 : ∀ p ∈ P₂, |A 1 (N / p) - (∑ q ∈ P₁, A 1 (N / p / q) / q) / W₁| ≤ η := by
    intro p hp
    have := hNW1 (N / p) (le_trans (le_max_right _ _) (hNp p hp))
    simp only [hA1] at this
    exact this
  -- step 3: the local relation `|avg_p A_{qp}(M) + avg_p A_q(⌊M/p⌋)| ≤ 2η`
  have hlocal : ∀ (P : Finset ℕ) (q M : ℕ), 0 < ∑ p ∈ P, 1 / (p : ℝ) →
      ∑ p ∈ P, |T q p M| / p ≤ η * ∑ p ∈ P, 1 / (p : ℝ) →
      (∀ p ∈ P, |T q p M + A q (M / p) + A (q * p) M| < η) →
      |(∑ p ∈ P, A (q * p) M / p) / (∑ p ∈ P, 1 / (p : ℝ)) +
        (∑ p ∈ P, A q (M / p) / p) / (∑ p ∈ P, 1 / (p : ℝ))| ≤ 2 * η := by
    intro P q M hW hTb hptw
    set W := ∑ p ∈ P, 1 / (p : ℝ) with hWdef
    have hsplit : (∑ p ∈ P, A (q * p) M / p) / W + (∑ p ∈ P, A q (M / p) / p) / W =
        (∑ p ∈ P, (A (q * p) M + A q (M / p)) / p) / W := by
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [hsplit]
    have hbd : ∀ p ∈ P, |A (q * p) M + A q (M / p)| ≤ |T q p M| + η := by
      intro p hp
      have h' : A (q * p) M + A q (M / p) = (T q p M + A q (M / p) + A (q * p) M) - T q p M := by
        ring
      rw [h']
      have := hptw p hp
      have := abs_sub (T q p M + A q (M / p) + A (q * p) M) (T q p M)
      linarith
    have hTavg : (∑ p ∈ P, |T q p M| / p) / W ≤ η := by
      rw [div_le_iff₀ hW]
      exact hTb
    calc |(∑ p ∈ P, (A (q * p) M + A q (M / p)) / p) / W|
        ≤ (∑ p ∈ P, |A (q * p) M + A q (M / p)| / p) / W :=
          abs_wavg_le P (fun p => A (q * p) M + A q (M / p))
      _ ≤ (∑ p ∈ P, (|T q p M| + η) / p) / W := by
          apply div_le_div_of_nonneg_right _ hW.le
          apply Finset.sum_le_sum
          intro p hp
          exact div_le_div_of_nonneg_right (hbd p hp) (Nat.cast_nonneg p)
      _ = (∑ p ∈ P, |T q p M| / p) / W + η := by
          have : ∑ p ∈ P, (|T q p M| + η) / p = ∑ p ∈ P, |T q p M| / p + η * W := by
            rw [hWdef, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro p _
            ring
          rw [this, add_div, mul_div_assoc, div_self hW.ne', mul_one]
      _ ≤ η + η := by linarith
      _ = 2 * η := by ring
  have h1p : ∀ p M, A (1 * p) M = A p M := fun p M => by rw [one_mul]
  -- the averaged quantities
  set X₂ := (∑ p ∈ P₂, A p N / p) / W₂ with hX₂
  set G := (∑ p ∈ P₂, A 1 (N / p) / p) / W₂ with hG
  set Y := (∑ q ∈ P₁, ((∑ p ∈ P₂, A (q * p) N / p) / W₂) / q) / W₁ with hY
  set Z := (∑ q ∈ P₁, ((∑ p ∈ P₂, A q (N / p) / p) / W₂) / q) / W₁ with hZ
  set Zs := (∑ p ∈ P₂, ((∑ q ∈ P₁, A q (N / p) / q) / W₁) / p) / W₂ with hZs
  set V := (∑ p ∈ P₂, ((∑ q ∈ P₁, A 1 (N / p / q) / q) / W₁) / p) / W₂ with hV
  -- (9): `|X₂ + G| ≤ 2η`
  have r9 : |X₂ + G| ≤ 2 * η := by
    have := hlocal P₂ 1 N hW₂ eE1P2 hp1
    simpa only [h1p] using this
  -- (10): `|Y + Z| ≤ 2η`
  have r10 : |Y + Z| ≤ 2 * η := by
    have hq : ∀ q ∈ P₁, |(∑ p ∈ P₂, A (q * p) N / p) / W₂ + (∑ p ∈ P₂, A q (N / p) / p) / W₂| ≤
        2 * η := fun q hq => hlocal P₂ q N hW₂ (eEqP2 q hq)
          (fun p hp => hp2 (q, p) (Finset.mem_product.mpr ⟨hq, hp⟩))
    have hsplit : Y + Z = (∑ q ∈ P₁, ((∑ p ∈ P₂, A (q * p) N / p) / W₂ +
        (∑ p ∈ P₂, A q (N / p) / p) / W₂) / q) / W₁ := by
      rw [hY, hZ, ← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hsplit]
    exact abs_wavg_le_of P₁ _ (2 * η) hW₁ hq
  -- (8): `|Zs + V| ≤ 2η`, from the entropy relation on `P₁` at the scales `⌊N/p⌋`
  have r8 : |Zs + V| ≤ 2 * η := by
    have hp : ∀ p ∈ P₂, |(∑ q ∈ P₁, A q (N / p) / q) / W₁ + (∑ q ∈ P₁, A 1 (N / p / q) / q) / W₁| ≤
        2 * η := by
      intro p hp
      have := hlocal P₁ 1 (N / p) hW₁ (eE1P1 p hp) (hp3 p hp)
      simpa only [h1p] using this
    have hsplit : Zs + V = (∑ p ∈ P₂, ((∑ q ∈ P₁, A q (N / p) / q) / W₁ +
        (∑ q ∈ P₁, A 1 (N / p / q) / q) / W₁) / p) / W₂ := by
      rw [hZs, hV, ← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [hsplit]
    exact abs_wavg_le_of P₂ _ (2 * η) hW₂ hp
  -- window smoothing on `P₁` at the scales `⌊N/p⌋`: `|G - V| ≤ η`
  have rW1 : |G - V| ≤ η := by
    have hsplit : G - V = (∑ p ∈ P₂, (A 1 (N / p) -
        (∑ q ∈ P₁, A 1 (N / p / q) / q) / W₁) / p) / W₂ := by
      rw [hG, hV, ← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [hsplit]
    exact abs_wavg_le_of P₂ _ η hW₂ eW1
  -- the two orders of the double average agree
  have hZZ : Z = Zs := wavg_swap P₂ P₁ (fun q p => A q (N / p)) W₂ W₁
  -- combine: `2 |G| ≤ 8η`, then `|A_1(N)| ≤ 5η`
  have hG8 : |2 * G| ≤ 8 * η := by
    have hcomb : 2 * G = (G - V) + (Zs + V) - (Y + Z) + (Y - X₂) + (X₂ + G) := by
      rw [hZZ]
      ring
    rw [hcomb]
    have t1 := abs_add_le ((G - V) + (Zs + V) - (Y + Z) + (Y - X₂)) (X₂ + G)
    have t2 := abs_add_le ((G - V) + (Zs + V) - (Y + Z)) (Y - X₂)
    have t3 := abs_sub ((G - V) + (Zs + V)) (Y + Z)
    have t4 := abs_add_le (G - V) (Zs + V)
    have t5 : |Y - X₂| = |X₂ - Y| := abs_sub_comm _ _
    linarith
  rw [abs_mul, abs_two] at hG8
  rw [Real.dist_eq, sub_zero]
  have hfin : |A 1 N| ≤ |A 1 N - G| + |G| := by
    have := abs_add_le (A 1 N - G) G
    simpa using this
  rw [hη] at hG8 eW2
  linarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5
