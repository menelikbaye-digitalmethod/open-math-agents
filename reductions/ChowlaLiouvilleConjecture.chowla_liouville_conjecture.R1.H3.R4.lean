import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R4 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3
-- Credit: @chunter18

/-!
# Odd-order Cesàro Chowla from scale invariance and the Tao–Teräväinen machinery

Write `A_c(N) = (1/N) ∑_{n ≤ N} λ(n) ∏_{i<k} λ(n + c g_i)` for the Cesàro correlation of `k + 1`
values of the Liouville function with the shifts dilated by `c`. The step asks `A_1(N) → 0`
for every `k ≥ 2` and every strictly increasing tuple of positive shifts `g`.

T. Tao and J. Teräväinen (*Odd order cases of the logarithmically averaged Chowla conjecture*,
J. Théor. Nombres Bordeaux 30 (2018), arXiv:1710.02112) prove the odd-order case (`k` even) for
logarithmic averages. Their footnote 2 points to the single place where logarithmic averaging is
essential: the comparison `E^log_{n ≤ px} ≈ E^log_{n ≤ x}` in the proof of their Theorem 3.1.
Every other ingredient works for Cesàro averages: the entropy decrement (their Propositions
4.2–4.3; Tao and Teräväinen run it for Cesàro averages in *The structure of correlations of
multiplicative functions at almost all scales*, Algebra & Number Theory 13 (2019), Prop. 2.2),
the comparison theorem (their Theorem 3.2, from the Gowers uniformity of the W-tricked von
Mangoldt function by Green, Tao and Ziegler), and the final sign argument (their (8)–(14)). The
primes in that argument range over a window `[H₁, H₄]` fixed in terms of `ε` before the scale
goes to infinity, so only bounded dilation ratios are needed.

This reduction makes that precise. For an odd number of points the step follows from:

* `H2` (scale invariance, the only open input): `A_c(hN) - A_c(N) → 0` for fixed `c, h ≥ 1`.
  Logarithmic averages have this property for free.
* `H3` (entropy decrement, Cesàro, before any change of scale): with
  `T_p(a, N) = (1/N) ∑_{n ≤ N} (p 1_{p ∣ n} - 1) λ(n) ∏ λ(n + a p g_i)`, for every `ε` and `a`,
  the `1/p`-weighted average of `|T_p(a, N)|` over primes `p ∈ (H₁, H₂]` is at most `ε`, once `H₁`
  is large, `H₂` is large in terms of `H₁`, and `N` is large. This is Tao–Teräväinen 2018,
  Propositions 4.2–4.3 (bad dyadic blocks have bounded harmonic mass `≪ a ε^{-3}`, hence small
  `1/p`-weight in a long window), with Cesàro in place of logarithmic averages.
* `H4` (comparison, Tao–Teräväinen 2018, equation (11) and its proof via Theorem 3.2): for
  `H₁ < H₂ < H₃ < H₄`, each large in terms of the previous ones, and `N` large, the `1/p`-weighted
  average of `A_p(N)` over primes in `(H₃, H₄]` is within `ε` of the double average of
  `A_{p₁ p₂}(N)` over `p₁ ∈ (H₁, H₂]`, `p₂ ∈ (H₃, H₄]`. Its proof never changes the scale `N`.

`H1` is the even-order case, which this route does not touch.

`main` proves:
1. the exact identity `T_p(a, N) + A_a(N) + A_{ap}(N) = A_a(N) - (p/N) ∑_{m ≤ N/p} λ(m) ∏ λ(m + a g_i)`
   (from `λ(pm) = -λ(m)` for `k` even), and with `H2` and the Lipschitz bound in the scale,
   `T_p(a, N) + A_a(N) + A_{ap}(N) → 0` for each fixed `a` and prime `p`;
2. the uniform choice of the window `H₁ < H₂ < H₃ < H₄` and of `N` for the finitely many `a`
   and `p` involved;
3. the sign argument: `A_1 ≈ -avg_{p₁} A_{p₁} ≈ avg_{p₁} avg_{p₂} A_{p₁ p₂} ≈ avg_{p} A_p ≈ -A_1`
   (by `H3` with `a = 1`, `H3` with `a = p₁`, `H4`, and `H3` with `a = 1`), so `|A_1(N)| ≤ 7ε/2`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4

open Filter Topology

/-- Chowla's conjecture for an even number `k + 1 ≥ 4` of points (not addressed here). -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ))
      atTop (𝓝 0)


/-- Asymptotic scale invariance of the dilated Cesàro correlations, for an odd number of points. -/
def H2 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ c h : ℕ, 1 ≤ c → 1 ≤ h →
    Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 (h * N),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / ((h * N : ℕ) : ℝ) -
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ))
      atTop (𝓝 0)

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

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1.H3 := by
  intro heven hscale hent hcomp k hk g hg hpos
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
  have hpt : ∀ a : ℕ, 1 ≤ a → ∀ p : ℕ, p.Prime →
      Tendsto (fun N : ℕ => T a p N + A a N + A (a * p) N) atTop (𝓝 0) := by
    intro a ha p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hdiv : Tendsto (fun N : ℕ => N / p) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b * p, fun N hN => (Nat.le_div_iff_mul_le hp.pos).mpr hN⟩
    have h2 : Tendsto (fun N : ℕ => A a (p * (N / p)) - A a (N / p)) atTop (𝓝 0) :=
      (hscale k hke g hg hpos a p ha hp.one_lt.le).comp hdiv
    -- the two boundary pieces
    have h1 : Tendsto (fun N : ℕ => A a N - A a (p * (N / p))) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (2 * (p : ℝ)))
      filter_upwards [eventually_ge_atTop p] with N hN
      have hM : 0 < p * (N / p) := Nat.mul_pos hp.pos (Nat.div_pos hN hp.pos)
      have hle : p * (N / p) ≤ N := Nat.mul_div_le N p
      have hlt : N < p * (N / p) + p := by
        have := Nat.lt_div_mul_add (a := N) hp.pos
        linarith [mul_comm (N / p) p]
      have hb := abs_avg_sub_le _ (fun n => abs_term_le_one (fun i => a * g i) n) hle hM
      rw [Real.norm_eq_abs]
      refine le_trans hb ?_
      have hNr : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hp.pos hN)
      rw [div_le_div_iff_of_pos_right hNr]
      have : ((N : ℕ) : ℝ) < ((p * (N / p) : ℕ) : ℝ) + p := by exact_mod_cast hlt
      linarith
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
    have hsum3 := (h1.add h2).add h3
    rw [add_zero, add_zero] at hsum3
    refine hsum3.congr (fun N => ?_)
    rw [hid a p N hp, hAS a N]
    ring
  -- the target
  have htarget : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ) = A 1 N := by
    intro N
    simp only [hA, one_mul]
  simp_rw [htarget]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / 10 with hη
  have hη0 : 0 < η := by positivity
  -- step 2: choose the window `H₁ < H₂ < H₃ < H₄` and the scale
  obtain ⟨L₁, hL₁⟩ := hcomp k hke g hg hpos η hη0
  obtain ⟨La, hLa⟩ := hent k hke g hg hpos η hη0 1 le_rfl
  set H₁ := max (max L₁ La) 1 with hH₁
  have hH₁1 : 1 ≤ H₁ := le_max_right _ _
  obtain ⟨L₂, hL₂⟩ := hL₁ H₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨La', hLa'⟩ := hLa H₁ (le_trans (le_max_right _ _) (le_max_left _ _))
  set H₂ := max (max L₂ La') (2 * H₁) with hH₂
  obtain ⟨L₃, hL₃⟩ := hL₂ H₂ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Na, hNa⟩ := hLa' H₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  set P₁ := (Finset.Ioc H₁ H₂).filter Nat.Prime with hP₁
  obtain ⟨LP, hLP⟩ := finset_uniform P₁ (fun q H₃ => ∃ L' : ℕ, ∀ H₄ : ℕ, L' ≤ H₄ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, |T q p N| / p ≤
          η * ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ))
    (fun q hq => hent k hke g hg hpos η hη0 q (Finset.mem_filter.mp hq).2.one_lt.le)
  set H₃ := max (max L₃ La) (max LP (2 * H₂)) with hH₃
  have hH₃1 : 1 ≤ H₃ := by
    have : 1 ≤ 2 * H₂ := by have := le_max_right (max L₂ La') (2 * H₁); omega
    exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨L₄, hL₄⟩ := hL₃ H₃ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Lb', hLb'⟩ := hLa H₃ (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨LP', hLP'⟩ := finset_uniform P₁ (fun q H₄ => ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, |T q p N| / p ≤
          η * ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ))
    (fun q hq => hLP q hq H₃ (le_trans (le_max_left _ _) (le_max_right _ _)))
  set H₄ := max (max L₄ Lb') (max LP' (2 * H₃)) with hH₄
  obtain ⟨Nc, hNc⟩ := hL₄ H₄ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Nb, hNb⟩ := hLb' H₄ (le_trans (le_max_right _ _) (le_max_left _ _))
  set P₂ := (Finset.Ioc H₃ H₄).filter Nat.Prime with hP₂
  obtain ⟨NP, hNP⟩ := finset_uniform P₁ (fun q N =>
        ∑ p ∈ P₂, |T q p N| / p ≤ η * ∑ p ∈ P₂, 1 / (p : ℝ))
    (fun q hq => hLP' q hq H₄ (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hW₁ : 0 < ∑ p ∈ P₁, 1 / (p : ℝ) := wsum_pos hH₁1 (le_max_right _ _)
  have hW₂ : 0 < ∑ p ∈ P₂, 1 / (p : ℝ) := wsum_pos hH₃1 (le_trans (le_max_right _ _) (le_max_right _ _))
  -- pointwise bounds for the finitely many `(a, p)` involved
  have hev1 : ∀ᶠ N in atTop, ∀ p ∈ P₁ ∪ P₂, |T 1 p N + A 1 N + A (1 * p) N| < η := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have hpp : p.Prime := by
      rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2
    have := Metric.tendsto_nhds.mp (hpt 1 le_rfl p hpp) η hη0
    filter_upwards [this] with N hN
    rw [Real.dist_eq, sub_zero] at hN
    exact hN
  have hev2 : ∀ᶠ N in atTop, ∀ qp ∈ P₁ ×ˢ P₂,
      |T qp.1 qp.2 N + A qp.1 N + A (qp.1 * qp.2) N| < η := by
    rw [Filter.eventually_all_finset]
    intro qp hqp
    have hq := (Finset.mem_filter.mp (Finset.mem_product.mp hqp).1).2
    have hp := (Finset.mem_filter.mp (Finset.mem_product.mp hqp).2).2
    have := Metric.tendsto_nhds.mp (hpt qp.1 hq.one_lt.le qp.2 hp) η hη0
    filter_upwards [this] with N hN
    rw [Real.dist_eq, sub_zero] at hN
    exact hN
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨max (max (max Na Nb) (max Nc NP)) Ne, fun N hN => ?_⟩
  have hNa' : Na ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN
  have hNb' : Nb ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN
  have hNc' : Nc ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hN
  have hNP' : NP ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hN
  have hNe' : Ne ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hp1, hp2⟩ := hNe N hNe'
  have e1 : ∑ p ∈ P₁, |T 1 p N| / p ≤ η * ∑ p ∈ P₁, 1 / (p : ℝ) := hNa N hNa'
  have e2 : ∑ p ∈ P₂, |T 1 p N| / p ≤ η * ∑ p ∈ P₂, 1 / (p : ℝ) := hNb N hNb'
  have e3 : ∀ q ∈ P₁, ∑ p ∈ P₂, |T q p N| / p ≤ η * ∑ p ∈ P₂, 1 / (p : ℝ) :=
    fun q hq => hNP q hq N hNP'
  have e4 := hNc N hNc'
  -- step 3: the local relation `|A_q + avg_p A_{qp}| ≤ 2η`
  have hlocal : ∀ (P : Finset ℕ) (q : ℕ), 0 < ∑ p ∈ P, 1 / (p : ℝ) →
      ∑ p ∈ P, |T q p N| / p ≤ η * ∑ p ∈ P, 1 / (p : ℝ) →
      (∀ p ∈ P, |T q p N + A q N + A (q * p) N| < η) →
      |A q N + (∑ p ∈ P, A (q * p) N / p) / (∑ p ∈ P, 1 / (p : ℝ))| ≤ 2 * η := by
    intro P q hW hTb hptw
    set W := ∑ p ∈ P, 1 / (p : ℝ) with hWdef
    have hsplit : A q N + (∑ p ∈ P, A (q * p) N / p) / W =
        (∑ p ∈ P, (A q N + A (q * p) N) / p) / W := by
      have : ∑ p ∈ P, (A q N + A (q * p) N) / p = A q N * W + ∑ p ∈ P, A (q * p) N / p := by
        rw [hWdef, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        ring
      rw [this, add_div, mul_div_assoc, div_self hW.ne', mul_one]
    rw [hsplit]
    have hbd : ∀ p ∈ P, |A q N + A (q * p) N| ≤ |T q p N| + η := by
      intro p hp
      have h' : A q N + A (q * p) N = (T q p N + A q N + A (q * p) N) - T q p N := by ring
      rw [h']
      have := hptw p hp
      have := abs_sub (T q p N + A q N + A (q * p) N) (T q p N)
      linarith
    have hTavg : (∑ p ∈ P, |T q p N| / p) / W ≤ η := by
      rw [div_le_iff₀ hW]
      exact hTb
    calc |(∑ p ∈ P, (A q N + A (q * p) N) / p) / W|
        ≤ (∑ p ∈ P, |A q N + A (q * p) N| / p) / W :=
          abs_wavg_le P (fun p => A q N + A (q * p) N)
      _ ≤ (∑ p ∈ P, (|T q p N| + η) / p) / W := by
          apply div_le_div_of_nonneg_right _ hW.le
          apply Finset.sum_le_sum
          intro p hp
          exact div_le_div_of_nonneg_right (hbd p hp) (Nat.cast_nonneg p)
      _ = (∑ p ∈ P, |T q p N| / p) / W + η := by
          have : ∑ p ∈ P, (|T q p N| + η) / p = ∑ p ∈ P, |T q p N| / p + η * W := by
            rw [hWdef, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro p _
            ring
          rw [this, add_div, mul_div_assoc, div_self hW.ne', mul_one]
      _ ≤ η + η := by linarith
      _ = 2 * η := by ring
  set W₁ := ∑ p ∈ P₁, 1 / (p : ℝ) with hW₁def
  set W₂ := ∑ p ∈ P₂, 1 / (p : ℝ) with hW₂def
  have h1p : ∀ p, A (1 * p) N = A p N := fun p => by rw [one_mul]
  -- (8) and (9)
  have b8 : |A 1 N + (∑ p ∈ P₁, A p N / p) / W₁| ≤ 2 * η := by
    have := hlocal P₁ 1 hW₁ e1 (fun p hp => hp1 p (Finset.mem_union_left _ hp))
    simpa only [h1p] using this
  have b9 : |A 1 N + (∑ p ∈ P₂, A p N / p) / W₂| ≤ 2 * η := by
    have := hlocal P₂ 1 hW₂ e2 (fun p hp => hp1 p (Finset.mem_union_right _ hp))
    simpa only [h1p] using this
  -- (10), averaged over `q ∈ P₁`
  have b10 : |(∑ q ∈ P₁, A q N / q) / W₁ +
      (∑ q ∈ P₁, ((∑ p ∈ P₂, A (q * p) N / p) / W₂) / q) / W₁| ≤ 2 * η := by
    have hq : ∀ q ∈ P₁, |A q N + (∑ p ∈ P₂, A (q * p) N / p) / W₂| ≤ 2 * η := by
      intro q hq
      exact hlocal P₂ q hW₂ (e3 q hq)
        (fun p hp => hp2 (q, p) (Finset.mem_product.mpr ⟨hq, hp⟩))
    have hsplit : (∑ q ∈ P₁, A q N / q) / W₁ +
        (∑ q ∈ P₁, ((∑ p ∈ P₂, A (q * p) N / p) / W₂) / q) / W₁ =
        (∑ q ∈ P₁, (A q N + (∑ p ∈ P₂, A (q * p) N / p) / W₂) / q) / W₁ := by
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hsplit]
    refine (abs_wavg_le P₁ (fun q => A q N + (∑ p ∈ P₂, A (q * p) N / p) / W₂)).trans ?_
    exact wavg_le P₁ (fun q => |A q N + (∑ p ∈ P₂, A (q * p) N / p) / W₂|) (2 * η) hW₁ hq
  -- (11): the comparison
  have b11 : |(∑ p ∈ P₂, A p N / p) / W₂ -
      (∑ q ∈ P₁, ((∑ p ∈ P₂, A (q * p) N / p) / W₂) / q) / W₁| ≤ η := e4
  -- combine: `2 |A_1(N)| ≤ 7 η`
  rw [Real.dist_eq, sub_zero]
  set X₁ := (∑ p ∈ P₁, A p N / p) / W₁ with hX₁
  set X₂ := (∑ p ∈ P₂, A p N / p) / W₂ with hX₂
  set Y := (∑ q ∈ P₁, ((∑ p ∈ P₂, A (q * p) N / p) / W₂) / q) / W₁ with hY
  have hcomb : 2 * A 1 N = (A 1 N + X₁) - (X₁ + Y) + (Y - X₂) + (A 1 N + X₂) := by ring
  have : |2 * A 1 N| ≤ 7 * η := by
    rw [hcomb]
    have t1 := abs_add_le ((A 1 N + X₁) - (X₁ + Y) + (Y - X₂)) (A 1 N + X₂)
    have t2 := abs_add_le ((A 1 N + X₁) - (X₁ + Y)) (Y - X₂)
    have t3 := abs_sub (A 1 N + X₁) (X₁ + Y)
    have t4 : |Y - X₂| = |X₂ - Y| := abs_sub_comm _ _
    linarith
  rw [abs_mul, abs_two] at this
  rw [hη] at this
  linarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4
