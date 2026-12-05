import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3
-- Credit: @chunter18

/-!
# Odd-order Chowla from dilation and shift structure at every scale

Write `A_c(N) = (1/N) ∑_{n ≤ N} λ(n) ∏_{i<k} λ(n + c g_i)` for the Cesàro correlation of `k + 1`
values of the Liouville function with the shifts dilated by `c`. The step asks `A_1(N) → 0`
for every `k ≥ 2` and every strictly increasing tuple of positive shifts `g`.

Tao and Teräväinen (*The structure of correlations of multiplicative functions at almost all
scales*, Algebra & Number Theory 13 (2019)) prove the odd-order case (`k` even) at all scales
outside a set of logarithmic density zero. Their two inputs are a dilation relation
`A_{pc}(pN) ≈ -A_c(N)` (from `λ(pm) = -λ(m)` and an entropy decrement argument) and structure
of the correlations in the dilation variable `a ↦ A_a(N)`. Both are only available at almost
all scales. The model `f_d(a) = λ(a) φ(d a)`, with `φ` slowly varying, satisfies the dilation
relation exactly at every scale. So the dilation relation alone cannot give the conjecture, and
the structure in `a` is needed at every scale as well.

This reduction makes that precise. For an odd number of points the step follows from two
statements at every scale:

* `H2` (dilation input): for every prime `p`, the correlation with shifts `p g` restricted to
  multiples of `p` carries a `1/p` share of the total. Their entropy decrement argument gives an
  analogue of this averaged over `p` and valid at almost all scales.
* `H3` (structure in the dilation variable): for every `ε > 0` there is a modulus `q` such that,
  for bounded `a, b` with `a ≡ b (mod q)`, `|A_a(N) - A_b(N)| ≤ ε` for all large `N`.

`H1` is the even-order case, which this route does not touch: there `λ(p)^{k+1} = +1` and the
dilation relation carries no sign.

`main` proves, with no further input beyond Mathlib (Dirichlet's theorem):
1. the exact identity `∑_{n ≤ pM, p ∣ n} λ(n) ∏ λ(n + p c g_i) = -∑_{m ≤ M} λ(m) ∏ λ(m + c g_i)`
   for `k` even;
2. with `H2`, `A_{pc}(pM) + A_c(M) → 0` for every prime `p`, and by induction on the prime
   factorization `A_a(aM) - λ(a) A_1(M) → 0` for every `a ≥ 1`;
3. the Lipschitz bound `|A(N') - A(N)| ≤ 2 (N' - N) / N'` for `N ≤ N'`;
4. `λ` is not eventually constant on `1 + qℕ`: a constant value would be `λ(t²) = 1` and also
   `λ(t p) = -λ(t)` for a prime `p ≡ 1 (mod q)` (Dirichlet). So there are arbitrarily large `N`
   with `λ(a) = -λ(b)` for `a = 1 + qN`, `b = 1 + q(N+1)`;
5. the conclusion: `A_1(M) ≈ λ(a) A_a(aM) ≈ λ(a) A_b(aM) ≈ λ(a) A_b(bM) ≈ λ(a) λ(b) A_1(M)
   = -A_1(M)` by 2, `H3` (as `a ≡ b`), 3 (as `b / a → 1`) and 2. So `|A_1(M)|` is eventually small.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2

open Filter Topology

/-- Chowla's conjecture for an even number `k + 1 ≥ 4` of points (not addressed here). -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ))
      atTop (𝓝 0)

/-- Dilation input at every scale: for an odd number of points and every prime `p`, the
correlation with shifts `p g` restricted to `n ≡ 0 (mod p)` carries a `1/p` share. -/
def H2 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ p : ℕ, p.Prime →
    Tendsto
      (fun M : ℕ ↦
        (∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) / ((p * M : ℕ) : ℝ) -
        (∑ n ∈ Finset.Icc 1 (p * M),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) /
          ((p : ℝ) * ((p * M : ℕ) : ℝ)))
      atTop (𝓝 0)

/-- Structure in the dilation variable at every scale: dilations `a ≡ b (mod q)` give nearly
equal correlations, uniformly for bounded `a, b` and large `N`. -/
def H3 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ q : ℕ, 0 < q ∧ ∀ R : ℕ, ∃ N₀ : ℕ, ∀ N a b : ℕ, N₀ ≤ N →
      1 ≤ a → a ≤ R → 1 ≤ b → b ≤ R → a ≡ b [MOD q] →
      |(∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * g i) : ℝ)) / (N : ℝ) -
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + b * g i) : ℝ)) / (N : ℝ)| ≤ ε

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


/-- `λ(n) ^ 2 = 1` for `n ≠ 0`. -/
lemma liouville_sq {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville n : ℝ) = 1 := by
  rw [ArithmeticFunction.liouville_apply hn]
  push_cast
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- `λ` is not eventually constant on the progression `1 + qℕ`. -/
lemma exists_liouville_ne {q : ℕ} (hq : 0 < q) (N₁ : ℕ) :
    ∃ N, N₁ ≤ N ∧ (ArithmeticFunction.liouville (1 + q * N) : ℝ) ≠
      (ArithmeticFunction.liouville (1 + q * (N + 1)) : ℝ) := by
  by_contra hcon
  push Not at hcon
  set c : ℝ := (ArithmeticFunction.liouville (1 + q * N₁) : ℝ) with hc
  have hconst : ∀ j : ℕ, (ArithmeticFunction.liouville (1 + q * (N₁ + j)) : ℝ) = c := by
    intro j
    induction j with
    | zero => simp [hc]
    | succ j ih =>
      rw [← ih, show N₁ + (j + 1) = (N₁ + j) + 1 by ring]
      exact (hcon (N₁ + j) (Nat.le_add_right _ _)).symm
  have hge : ∀ N, N₁ ≤ N → (ArithmeticFunction.liouville (1 + q * N) : ℝ) = c := by
    intro N hN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact hconst j
  set t := 1 + q * N₁ with ht
  have ht0 : t ≠ 0 := by omega
  -- `t * t` lies in the progression, so `c = λ(t)² = 1`
  have htt : t * t = 1 + q * (2 * N₁ + q * N₁ * N₁) := by rw [ht]; ring
  have hc1 : c = 1 := by
    have h1 := hge (2 * N₁ + q * N₁ * N₁) (by nlinarith)
    rw [← htt, ArithmeticFunction.liouville_apply_mul] at h1
    push_cast at h1
    rw [liouville_sq ht0] at h1
    exact h1.symm
  -- `t * p` for a prime `p ≡ 1 (mod q)` lies in the progression, and `λ(t p) = -λ(t)`
  obtain ⟨p, -, hp, hpq⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hq.ne' (Nat.coprime_one_left q)
  obtain ⟨s, hs⟩ : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hpq.symm
  have hp' : p = 1 + q * s := by have := hp.one_lt; omega
  have htp : t * p = 1 + q * (s + N₁ + q * N₁ * s) := by rw [hp', ht]; ring
  have h2 := hge (s + N₁ + q * N₁ * s) (by nlinarith)
  rw [← htp, mul_comm, liouville_prime_mul hp] at h2
  have : (ArithmeticFunction.liouville t : ℝ) = c := rfl
  rw [this, hc1] at h2
  norm_num at h2

theorem main : H1 → H2 → H3 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1.H3 := by
  intro heven hdil hstr k hk g hg hpos
  rcases Nat.even_or_odd k with hke | hko
  swap
  · have hk3 : 3 ≤ k := by
      obtain ⟨m, rfl⟩ := hko
      omega
    exact heven k hk3 hko g hg hpos
  -- an odd number `k + 1` of points
  set A : ℕ → ℕ → ℝ := fun c N => (∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ) with hA
  have hsm : ∀ c : ℕ, 0 < c → StrictMono (fun i => c * g i) :=
    fun c hc i j hij => Nat.mul_lt_mul_of_pos_left (hg hij) hc
  have hps : ∀ c : ℕ, 0 < c → ∀ i, 0 < c * g i := fun c hc i => Nat.mul_pos hc (hpos i)
  -- step 2: `A_{pc}(pM) + A_c(M) → 0`
  have L2 : ∀ c : ℕ, 0 < c → ∀ p : ℕ, p.Prime →
      Tendsto (fun M : ℕ => A (p * c) (p * M) + A c M) atTop (𝓝 0) := by
    intro c hc p hp
    have h := hdil k hke (fun i => c * g i) (hsm c hc) (hps c hc) p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hval : ∀ M : ℕ, A (p * c) (p * M) + A c M = -(p : ℝ) *
        ((∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * (c * g i)) : ℝ)) /
              ((p * M : ℕ) : ℝ) -
        (∑ n ∈ Finset.Icc 1 (p * M),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * (c * g i)) : ℝ)) /
          ((p : ℝ) * ((p * M : ℕ) : ℝ))) := by
      intro M
      rw [dilation_identity hke (fun i => c * g i) hp M]
      simp only [hA, mul_assoc]
      push_cast
      field_simp
      ring
    have hlim := h.const_mul (-(p : ℝ))
    rw [mul_zero] at hlim
    exact hlim.congr (fun M => (hval M).symm)
  -- step 2': `A_a(aM) - λ(a) A_1(M) → 0` for every `a ≥ 1`
  have chain : ∀ a : ℕ, 1 ≤ a → Tendsto (fun M : ℕ => A a (a * M) -
      (ArithmeticFunction.liouville a : ℝ) * A 1 M) atTop (𝓝 0) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha
      by_cases ha1 : a = 1
      · subst ha1
        simp only [one_mul, ArithmeticFunction.liouville_apply_one, Int.cast_one, sub_self]
        exact tendsto_const_nhds
      have hp := Nat.minFac_prime ha1
      set p := a.minFac with hp_def
      set a' := a / p with ha'_def
      have hpa : a = p * a' := (Nat.mul_div_cancel' (Nat.minFac_dvd a)).symm
      have ha'pos : 0 < a' := by
        rcases Nat.eq_zero_or_pos a' with h0 | h0
        · rw [h0, mul_zero] at hpa; omega
        · exact h0
      have ha'lt : a' < a := by
        rw [hpa]
        exact lt_mul_left ha'pos hp.one_lt
      have ih' := ih a' ha'lt ha'pos
      have hmul : Tendsto (fun M : ℕ => a' * M) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b, fun M hM => le_trans hM (Nat.le_mul_of_pos_left M ha'pos)⟩
      have hstep := (L2 a' ha'pos p hp).comp hmul
      have hsum := hstep.sub ih'
      rw [sub_zero] at hsum
      refine hsum.congr (fun M => ?_)
      simp only [Function.comp_apply]
      have e1 : p * (a' * M) = a * M := by rw [hpa]; ring
      rw [e1, ← hpa]
      have e2 : (ArithmeticFunction.liouville a : ℝ) = -(ArithmeticFunction.liouville a' : ℝ) := by
        rw [hpa, liouville_prime_mul hp]
      rw [e2]
      ring
  have htarget : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ) = A 1 N := by
    intro N
    simp only [hA, one_mul]
  simp_rw [htarget]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / 8 with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨q, hq, hR⟩ := hstr k hke g hg hpos η hηpos
  -- consecutive terms `a = 1 + qN`, `b = 1 + q(N+1)` with `λ(a) = -λ(b)` and `b / a` close to 1
  obtain ⟨N, hN, hne⟩ := exists_liouville_ne hq (⌈1 / η⌉₊ + 1)
  set a := 1 + q * N with ha
  set b := 1 + q * (N + 1) with hb
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hbq : b = a + q := by rw [ha, hb]; ring
  have hab : a ≤ b := by omega
  have habq : a ≡ b [MOD q] := by
    rw [hbq]
    exact (Nat.add_modEq_right).symm
  have hla := liouville_sq (show a ≠ 0 by omega)
  have hlb := liouville_sq (show b ≠ 0 by omega)
  set la : ℝ := (ArithmeticFunction.liouville a : ℝ) with hla_def
  set lb : ℝ := (ArithmeticFunction.liouville b : ℝ) with hlb_def
  have hlab : la * lb = -1 := by
    have h0 : (la - lb) * (la + lb) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · have : lb = -la := by linarith
      rw [this]
      linarith
  have habs_la : |la| = 1 := by
    have h2 : |la| * |la| = 1 := by rw [← abs_mul, hla, abs_one]
    have h3 : 0 ≤ |la| := abs_nonneg la
    nlinarith
  -- `q ≤ η b`, so the scales `aM` and `bM` are close
  have hqb : (q : ℝ) ≤ η * b := by
    have hN' : (1 / η : ℝ) ≤ N := by
      have := Nat.le_ceil (1 / η)
      have h2 : ((⌈1 / η⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
      push_cast at h2
      linarith
    have h1 : (1 : ℝ) ≤ η * N := by
      rw [div_le_iff₀ hηpos] at hN'
      linarith
    have hbN : (q : ℝ) * N ≤ b := by
      rw [hb]
      push_cast
      nlinarith
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  obtain ⟨N₀, hN₀⟩ := hR b
  obtain ⟨Ma, hMa⟩ := Metric.tendsto_atTop.mp (chain a ha1) η hηpos
  obtain ⟨Mb, hMb⟩ := Metric.tendsto_atTop.mp (chain b hb1) η hηpos
  refine ⟨max (max Ma Mb) (max N₀ 1), fun M hM => ?_⟩
  have hMa' : Ma ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMb' : Mb ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hMN : N₀ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM1 : 1 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have e1 := hMa M hMa'
  have e2 := hMb M hMb'
  simp only [Real.dist_eq, sub_zero] at e1 e2
  -- structure: `A_a(aM) ≈ A_b(aM)`
  have e3 : |A a (a * M) - A b (a * M)| ≤ η :=
    hN₀ (a * M) a b (le_trans hMN (Nat.le_mul_of_pos_left M (by omega))) ha1 hab hb1 le_rfl habq
  -- Lipschitz: `A_b(aM) ≈ A_b(bM)`
  have haMbM : a * M ≤ b * M := Nat.mul_le_mul_right M hab
  have haMpos : 0 < a * M := Nat.mul_pos (by omega) (by omega)
  have e4 := abs_avg_sub_le (fun n => (ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + b * g i) : ℝ))
    (fun n => abs_term_le_one _ n) haMbM haMpos
  have e4' : |A b (b * M) - A b (a * M)| ≤ 2 * η := by
    refine le_trans e4 ?_
    have hbr : (0 : ℝ) < ((b * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
    rw [div_le_iff₀ hbr]
    have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hbr' : (b : ℝ) = (a : ℝ) + q := by rw [hbq]; push_cast; ring
    have hqM : (q : ℝ) * M ≤ η * b * M := mul_le_mul_of_nonneg_right hqb hMr
    push_cast
    rw [hbr'] at hqM ⊢
    nlinarith
  -- combine
  rw [Real.dist_eq, sub_zero]
  set x := A 1 M with hx
  have key : 2 * x = la * (A b (b * M) - lb * x) - la * (A a (a * M) - la * x) -
      la * (A b (b * M) - A b (a * M)) + la * (A a (a * M) - A b (a * M)) := by
    linear_combination x * hlab - x * hla
  have hbound : |2 * x| ≤ 5 * η := by
    rw [key]
    have t1 := abs_add_le (la * (A b (b * M) - lb * x) - la * (A a (a * M) - la * x) -
      la * (A b (b * M) - A b (a * M))) (la * (A a (a * M) - A b (a * M)))
    have t2 := abs_sub (la * (A b (b * M) - lb * x) - la * (A a (a * M) - la * x))
      (la * (A b (b * M) - A b (a * M)))
    have t3 := abs_sub (la * (A b (b * M) - lb * x)) (la * (A a (a * M) - la * x))
    simp only [abs_mul, habs_la, one_mul] at t1 t2 t3
    linarith
  rw [abs_mul, abs_two] at hbound
  rw [hη] at hbound
  linarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2
