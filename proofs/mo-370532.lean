import OMAStatements.S_mo_370532
import Mathlib

/-
Disproof of `OMA.S_mo_370532.main` (the claim that every continuous `L^p` vector field on the
unit ball of `ℝ^d`, `d ≥ 2`, has a Radon measure as distributional divergence). We follow the
idea of the comment by TaQ on the question: take `d = 2`, `p = 1` and the field
`F(x) = (f(x₀), 0)` with a continuous `f` that is not of bounded variation.

1. One-variable building blocks. `b` is a smooth bump on `ℝ` with `0 ≤ b ≤ 1`, `b(1/2) = 1` and
   support in `[1/4, 3/4]`; `b'` is its derivative (continuous, bounded by some `M`, supported
   in `[1/4, 3/4]`, and not identically zero, so `cc = ∫ b'^2 > 0`).
   For `n : ℕ` put `g n s = b'(s 2^(n+2) - 1)` and `h n = 1/(n+1)`. The supports of the
   functions `s ↦ b(s 2^(n+2) - 1)` (and so of the `g n`) are pairwise disjoint: if
   `s 2^(m+2) - 1` and `s 2^(n+2) - 1` both lie in `[1/4, 3/4]` then `m = n`, since doubling
   `s 2^(m+2) ≥ 5/4` already exceeds `7/4`.
2. `f s = ∑' n, h n * g n s`. At every point at most one term is nonzero, so `f s = h n * g n s`
   when `g n s ≠ 0`, and the partial sums converge uniformly (the tail is at most
   `M/(N+1)`), so `f` is continuous (and bounded by `M`).
3. Test functions in one variable: `a N s = ∑_{n<N} b(s 2^(n+2) - 1)`. It is smooth, takes
   values in `[0, 1]` (disjoint supports), vanishes outside `[0, 1/2]`, and
   `(a N)' = ∑_{n<N} 2^(n+2) g n`. Pointwise `f (a N)' = ∑_{n<N} h n 2^(n+2) (g n)^2`, and the
   substitution `t = s 2^(n+2) - 1` gives `∫ f (a N)' = (∑_{n<N} 1/(n+1)) * cc`.
4. In the plane: `β` is a smooth bump with `0 ≤ β ≤ 1` supported in `[-1/4, 1/4]` and
   `∫ β > 0`. The test function `φ N x = a N (x₀) β(x₁)` is smooth, satisfies `|φ N| ≤ 1`, and
   vanishes outside the closed ball `K` of radius `3/4`, which is a compact subset of the unit
   ball. The field is `F x = f(x₀) e₀`; it is continuous and bounded, hence in `L^1` of the
   ball. Its pairing is `fderiv φ_N x (F x) = f(x₀) (a N)'(x₀) β(x₁)`, and by Fubini (through
   the measure preserving maps `ℝ² → (Fin 2 → ℝ) → ℝ × ℝ`)
   `∫_Ω F · ∇φ_N = (∑_{n<N} 1/(n+1)) * cc * ∫ β`.
5. If the divergence were `μ₁ - μ₂` with `μ₁ K, μ₂ K < ∞`, then
   `|∫ φ_N dμ₁ - ∫ φ_N dμ₂| ≤ μ₁(K) + μ₂(K)` for all `N`, a bound independent of `N`, while the
   harmonic sums tend to infinity. This contradiction refutes `main`.
-/

namespace OMA.P370532

open MeasureTheory Metric Set Filter Topology

noncomputable def bb : ContDiffBump (1/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
noncomputable def b : ℝ → ℝ := fun t => bb t
noncomputable def b' : ℝ → ℝ := deriv b
noncomputable def g (n : ℕ) (s : ℝ) : ℝ := b' (s * 2 ^ (n + 2) - 1)
noncomputable def h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
noncomputable def f (s : ℝ) : ℝ := ∑' n, h n * g n s
noncomputable def a (N : ℕ) (s : ℝ) : ℝ := ∑ n ∈ Finset.range N, b (s * 2 ^ (n + 2) - 1)

lemma b_contDiff : ContDiff ℝ (⊤ : ℕ∞) b := bb.contDiff

lemma tsupport_b : tsupport b ⊆ Icc (1/4 : ℝ) (3/4) := by
  have : tsupport b = closedBall (1/2 : ℝ) (1/4) := bb.tsupport_eq
  rw [this, Real.closedBall_eq_Icc]; norm_num

lemma b_mem {t : ℝ} (ht : b t ≠ 0) : t ∈ Icc (1/4 : ℝ) (3/4) :=
  tsupport_b (subset_tsupport _ ht)

lemma b'_mem {t : ℝ} (ht : b' t ≠ 0) : t ∈ Icc (1/4 : ℝ) (3/4) :=
  tsupport_b (support_deriv_subset ht)

lemma b_nonneg (t : ℝ) : 0 ≤ b t := bb.nonneg
lemma b_le_one (t : ℝ) : b t ≤ 1 := bb.le_one

lemma disj {s : ℝ} {m n : ℕ} (hm : s * 2 ^ (m + 2) - 1 ∈ Icc (1/4 : ℝ) (3/4))
    (hn : s * 2 ^ (n + 2) - 1 ∈ Icc (1/4 : ℝ) (3/4)) : m = n := by
  have key : ∀ m n : ℕ, m < n → s * 2 ^ (m + 2) - 1 ∈ Icc (1/4 : ℝ) (3/4) →
      s * 2 ^ (n + 2) - 1 ∈ Icc (1/4 : ℝ) (3/4) → False := by
    intro m n hmn hm hn
    have h1 : (2 : ℝ) * 2 ^ (m + 2) ≤ 2 ^ (n + 2) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hs : 0 < s := by
      by_contra hs; push Not at hs
      have : s * 2 ^ (m + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs (by positivity)
      linarith [hm.1]
    have : s * (2 * 2 ^ (m + 2)) ≤ s * 2 ^ (n + 2) := mul_le_mul_of_nonneg_left h1 hs.le
    nlinarith [hm.1, hn.2]
  rcases lt_trichotomy m n with h | h | h
  · exact (key m n h hm hn).elim
  · exact h
  · exact (key n m h hn hm).elim

lemma g_disj {s : ℝ} {m n : ℕ} (hm : g m s ≠ 0) (hn : g n s ≠ 0) : m = n :=
  disj (b'_mem hm) (b'_mem hn)

lemma f_eq_single {s : ℝ} {n : ℕ} (hn : g n s ≠ 0) : f s = h n * g n s := by
  unfold f
  rw [tsum_eq_single n]
  intro m hm
  by_cases hg : g m s = 0
  · simp [hg]
  · exact absurd (g_disj hg hn) hm

lemma f_eq_zero {s : ℝ} (h0 : ∀ n, g n s = 0) : f s = 0 := by
  unfold f; simp [h0]

lemma b'_cont : Continuous b' := b_contDiff.continuous_deriv (by simp)

lemma b'_bdd : ∃ M, ∀ t, |b' t| ≤ M := by
  have hc : HasCompactSupport b' := (bb.hasCompactSupport).deriv
  obtain ⟨C, hC⟩ := b'_cont.bounded_above_of_compact_support hc
  exact ⟨C, fun t => by simpa [Real.norm_eq_abs] using hC t⟩

lemma g_cont (n : ℕ) : Continuous (g n) := by
  unfold g; exact b'_cont.comp (by fun_prop)

lemma f_cont : Continuous f := by
  obtain ⟨M, hM⟩ := b'_bdd
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  let FN : ℕ → ℝ → ℝ := fun N s => ∑ n ∈ Finset.range N, h n * g n s
  have bound : ∀ N s, |f s - FN N s| ≤ M / ((N : ℝ) + 1) := by
    intro N s
    by_cases hex : ∃ m, g m s ≠ 0
    · obtain ⟨m, hm⟩ := hex
      have hFN : FN N s = if m < N then h m * g m s else 0 := by
        simp only [FN]
        split_ifs with hmN
        · rw [Finset.sum_eq_single m]
          · intro k _ hk
            by_cases hg : g k s = 0
            · simp [hg]
            · exact absurd (g_disj hg hm) hk
          · intro hk; exact absurd (Finset.mem_range.mpr hmN) hk
        · apply Finset.sum_eq_zero
          intro k hk
          by_cases hg : g k s = 0
          · simp [hg]
          · exact absurd ((g_disj hg hm) ▸ Finset.mem_range.mp hk) hmN
      rw [hFN, f_eq_single hm]
      split_ifs with hmN
      · simp; positivity
      · push Not at hmN
        simp only [sub_zero, h, abs_mul]
        have h1 : |1 / ((m : ℝ) + 1)| = 1 / ((m : ℝ) + 1) := abs_of_pos (by positivity)
        rw [h1]
        have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right hmN 1
        calc 1 / ((m : ℝ) + 1) * |g m s| ≤ 1 / ((N : ℝ) + 1) * M :=
              mul_le_mul h2 (hM _) (abs_nonneg _) (by positivity)
          _ = M / ((N : ℝ) + 1) := by ring
    · push Not at hex
      have : FN N s = 0 := Finset.sum_eq_zero (fun k _ => by simp [hex k])
      rw [f_eq_zero hex, this]; simp; positivity
  apply TendstoUniformly.continuous (F := FN) (p := atTop)
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (M / ε)
    filter_upwards [eventually_ge_atTop N0] with N hN s
    rw [Real.dist_eq]
    calc |f s - FN N s| ≤ M / ((N : ℝ) + 1) := bound N s
      _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
        rw [div_lt_iff₀ hε] at hN0
        nlinarith
  · exact Frequently.of_forall (fun N => by
      simp only [FN]; exact continuous_finsetSum _ (fun n _ => continuous_const.mul (g_cont n)))


lemma b_diff : Differentiable ℝ b := b_contDiff.differentiable (by simp)

lemma a_contDiff (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a N) := by
  unfold a
  exact ContDiff.sum (fun n _ => b_contDiff.comp (by fun_prop))

lemma a_hasDeriv (N : ℕ) (s : ℝ) :
    HasDerivAt (a N) (∑ n ∈ Finset.range N, 2 ^ (n + 2) * g n s) s := by
  unfold a
  have := HasDerivAt.fun_sum (u := Finset.range N)
    (A := fun n s => b (s * 2 ^ (n + 2) - 1))
    (A' := fun n => 2 ^ (n + 2) * g n s) (x := s) (fun n _hn => by
      have h1 : HasDerivAt (fun s : ℝ => s * 2 ^ (n + 2) - 1) (1 * 2 ^ (n + 2)) s :=
        ((hasDerivAt_id s).mul_const _).sub_const _
      have h2 := (b_diff (s * 2 ^ (n + 2) - 1)).hasDerivAt.comp s h1
      simp only [g, b']
      have h3 : (2 : ℝ) ^ (n + 2) * deriv b (s * 2 ^ (n + 2) - 1) =
          deriv b (s * 2 ^ (n + 2) - 1) * (1 * 2 ^ (n + 2)) := by ring
      rw [h3]; exact h2)
  exact this

lemma deriv_a (N : ℕ) (s : ℝ) : deriv (a N) s = ∑ n ∈ Finset.range N, 2 ^ (n + 2) * g n s :=
  (a_hasDeriv N s).deriv

lemma a_nonneg (N : ℕ) (s : ℝ) : 0 ≤ a N s :=
  Finset.sum_nonneg (fun n _ => b_nonneg _)

lemma a_le_one (N : ℕ) (s : ℝ) : a N s ≤ 1 := by
  unfold a
  by_cases hex : ∃ m ∈ Finset.range N, b (s * 2 ^ (m + 2) - 1) ≠ 0
  · obtain ⟨m, hmN, hm⟩ := hex
    rw [Finset.sum_eq_single m]
    · exact b_le_one _
    · intro k _ hk
      by_contra hg
      exact hk (disj (b_mem hg) (b_mem hm))
    · intro hk; exact absurd hmN hk
  · push Not at hex
    rw [Finset.sum_eq_zero hex]; norm_num

lemma a_supp (N : ℕ) {s : ℝ} (hs : a N s ≠ 0) : s ∈ Icc (0 : ℝ) (1/2) := by
  unfold a at hs
  obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hm := b_mem hn
  have hp : (4 : ℝ) ≤ 2 ^ (n + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hs0 : 0 ≤ s := by
    by_contra h0; push Not at h0
    have : s * 2 ^ (n + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le (by positivity)
    linarith [hm.1]
  refine ⟨hs0, ?_⟩
  by_contra h1; push Not at h1
  have : s * 4 ≤ s * 2 ^ (n + 2) := mul_le_mul_of_nonneg_left hp hs0
  linarith [hm.2]

lemma scale (G : ℝ → ℝ) {c : ℝ} (hc : 0 < c) : ∫ s, c * G (s * c - 1) = ∫ t, G t := by
  rw [integral_const_mul]
  have h1 : (fun s => G (s * c - 1)) = fun s => (fun u => G (u - 1)) (c * s) := by
    funext s; rw [mul_comm]
  rw [h1, Measure.integral_comp_mul_left (fun u => G (u - 1)) c, integral_sub_right_eq_self]
  rw [abs_of_pos (inv_pos.mpr hc), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

noncomputable def cc : ℝ := ∫ t, b' t ^ 2

lemma g_supp {n : ℕ} {s : ℝ} (hs : g n s ≠ 0) : s ∈ Icc (0 : ℝ) 1 := by
  have hm := b'_mem hs
  have hp : (4 : ℝ) ≤ 2 ^ (n + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hs0 : 0 ≤ s := by
    by_contra h0; push Not at h0
    have : s * 2 ^ (n + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le (by positivity)
    linarith [hm.1]
  refine ⟨hs0, ?_⟩
  by_contra h1; push Not at h1
  have : s * 4 ≤ s * 2 ^ (n + 2) := mul_le_mul_of_nonneg_left hp hs0
  linarith [hm.2]

lemma integral_f_da (N : ℕ) :
    ∫ s, f s * deriv (a N) s = (∑ n ∈ Finset.range N, h n) * cc := by
  have hpt : ∀ s, f s * deriv (a N) s =
      ∑ n ∈ Finset.range N, h n * (2 ^ (n + 2) * g n s ^ 2) := by
    intro s
    rw [deriv_a, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hg : g n s = 0
    · simp [hg]
    · rw [f_eq_single hg]; ring
  simp_rw [hpt]
  rw [integral_finsetSum]
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [integral_const_mul]
    congr 1
    exact scale (fun t => b' t ^ 2) (by positivity)
  · intro n _
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.mul (continuous_const.mul ((g_cont n).pow 2))
    · apply HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      intro s hs
      by_cases hg : g n s = 0
      · simp [hg]
      · exact absurd (g_supp hg) hs

lemma cc_pos : 0 < cc := by
  have hex : ∃ x, b' x ≠ 0 := by
    by_contra hcon; push Not at hcon
    have h1 := is_const_of_deriv_eq_zero b_diff hcon (1/2) 2
    have e1 : b (1/2) = 1 := bb.one_of_mem_closedBall (by simp; show (0:ℝ) ≤ 1/8; norm_num)
    have e2 : b 2 = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm; have := tsupport_b hm; norm_num at this
    rw [e1, e2] at h1; norm_num at h1
  obtain ⟨x, hx⟩ := hex
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x)
  · exact b'_cont.pow 2
  · apply HasCompactSupport.intro (isCompact_Icc (a := (1/4 : ℝ)) (b := 3/4))
    intro t ht
    by_cases hb : b' t = 0
    · simp [hb]
    · exact absurd (b'_mem hb) ht
  · intro t; simp only [Pi.zero_apply]; positivity
  · simpa using hx


noncomputable def ββ : ContDiffBump (0 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
noncomputable def β : ℝ → ℝ := fun t => ββ t

lemma β_contDiff : ContDiff ℝ (⊤ : ℕ∞) β := ββ.contDiff
lemma β_diff : Differentiable ℝ β := β_contDiff.differentiable (by simp)
lemma β_nonneg (t : ℝ) : 0 ≤ β t := ββ.nonneg
lemma β_le_one (t : ℝ) : β t ≤ 1 := ββ.le_one

lemma β_mem {t : ℝ} (ht : β t ≠ 0) : t ∈ Icc (-1/4 : ℝ) (1/4) := by
  have h1 : tsupport β = closedBall (0 : ℝ) (1/4) := ββ.tsupport_eq
  have := subset_tsupport _ ht
  rw [h1, Real.closedBall_eq_Icc] at this
  convert this using 2 <;> norm_num

lemma β_int_pos : 0 < ∫ t, β t := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
  · exact β_contDiff.continuous
  · exact ββ.hasCompactSupport
  · intro t; exact β_nonneg t
  · have : β 0 = 1 := ββ.one_of_mem_closedBall (by simp; show (0:ℝ) ≤ 1/8; norm_num)
    rw [this]; norm_num

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def φ (N : ℕ) (x : E2) : ℝ := a N (x 0) * β (x 1)

noncomputable def FF (x : E2) : E2 := f (x 0) • EuclideanSpace.single 0 (1 : ℝ)

lemma φ_contDiff (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ N) := by
  unfold φ
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E2 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E2 => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((a_contDiff N).comp h0).mul (β_contDiff.comp h1)

lemma φ_supp (N : ℕ) {x : E2} (hx : φ N x ≠ 0) : x ∈ closedBall (0 : E2) (3/4) := by
  unfold φ at hx
  have ha : a N (x 0) ≠ 0 := left_ne_zero_of_mul hx
  have hb : β (x 1) ≠ 0 := right_ne_zero_of_mul hx
  have h0 := a_supp N ha
  have h1 := β_mem hb
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  have e0 : x.ofLp 0 = x 0 := rfl
  have e1 : x.ofLp 1 = x 1 := rfl
  rw [e0, e1]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

lemma φ_test (N : ℕ) : OMA.S_mo_370532.IsTestFunction 2 (φ N) := by
  refine ⟨φ_contDiff N, ?_, ?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : E2) (3/4))
    intro x hx
    by_contra h
    exact hx (φ_supp N h)
  · have : tsupport (φ N) ⊆ closedBall (0 : E2) (3/4) :=
      closure_minimal (fun x hx => φ_supp N hx) isClosed_closedBall
    exact this.trans (closedBall_subset_ball (by norm_num))

lemma φ_abs (N : ℕ) (x : E2) : ‖φ N x‖ ≤ 1 := by
  unfold φ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (a_nonneg _ _) (β_nonneg _))]
  calc a N (x 0) * β (x 1) ≤ 1 * 1 :=
        mul_le_mul (a_le_one _ _) (β_le_one _) (β_nonneg _) (by norm_num)
    _ = 1 := by norm_num

lemma fderiv_φ (N : ℕ) (x : E2) :
    fderiv ℝ (φ N) x (FF x) = f (x 0) * deriv (a N) (x 0) * β (x 1) := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have ha := a_hasDeriv N (x 0)
  rw [← deriv_a N (x 0)] at ha
  have h0 : HasFDerivAt (fun y : E2 => a N (y 0)) (deriv (a N) (x 0) • p0) x :=
    HasDerivAt.comp_hasFDerivAt (f := p0) x
      (show HasDerivAt (a N) (deriv (a N) (x 0)) (p0 x) from ha) p0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : E2 => β (y 1)) (deriv β (x 1) • p1) x :=
    HasDerivAt.comp_hasFDerivAt (f := p1) x
      (show HasDerivAt β (deriv β (x 1)) (p1 x) from (β_diff (x 1)).hasDerivAt) p1.hasFDerivAt
  have h2 : HasFDerivAt (fun y : E2 => a N (y 0) * β (y 1)) _ x := h0.mul h1
  have : φ N = fun y : E2 => a N (y 0) * β (y 1) := rfl
  rw [this, h2.fderiv]
  simp [FF, p0, p1]
  ring

lemma integral_φ (N : ℕ) :
    ∫ x in OMA.S_mo_370532.Ω 2, fderiv ℝ (φ N) x (FF x) =
      (∫ s, f s * deriv (a N) s) * ∫ t, β t := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [fderiv_φ]
    have hA : ∫ x : E2, f (x 0) * deriv (a N) (x 0) * β (x 1) =
        ∫ y : Fin 2 → ℝ, f (y 0) * deriv (a N) (y 0) * β (y 1) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integral_comp'
        (fun y : Fin 2 → ℝ => f (y 0) * deriv (a N) (y 0) * β (y 1))
    have hB : ∫ y : Fin 2 → ℝ, f (y 0) * deriv (a N) (y 0) * β (y 1) =
        ∫ z : ℝ × ℝ, f z.1 * deriv (a N) z.1 * β z.2 :=
      (volume_preserving_finTwoArrow ℝ).integral_comp'
        (fun z : ℝ × ℝ => f z.1 * deriv (a N) z.1 * β z.2)
    rw [hA, hB, Measure.volume_eq_prod]
    exact integral_prod_mul (fun u => f u * deriv (a N) u) β
  · intro x hx
    by_contra hne
    have : fderiv ℝ (φ N) x ≠ 0 := by
      intro h0; rw [h0] at hne; simp at hne
    exact hx ((φ_test N).2.2 (support_fderiv_subset ℝ this))

lemma FF_cont : Continuous FF := by
  unfold FF
  have h0 : Continuous (fun x : E2 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  exact (f_cont.comp h0).smul continuous_const

end OMA.P370532

open MeasureTheory Metric Set Filter OMA.P370532 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370532.main) := by
  intro hmain
  have hball : (volume : Measure E2) (OMA.S_mo_370532.Ω 2) < ⊤ := measure_ball_lt_top
  haveI : IsFiniteMeasure ((volume : Measure E2).restrict (OMA.S_mo_370532.Ω 2)) :=
    isFiniteMeasure_restrict.mpr hball.ne
  obtain ⟨M, hM⟩ : ∃ M, ∀ s, |f s| ≤ M := by
    obtain ⟨M, hM⟩ := b'_bdd
    refine ⟨M, fun s => ?_⟩
    by_cases hex : ∃ n, g n s ≠ 0
    · obtain ⟨n, hn⟩ := hex
      rw [f_eq_single hn, abs_mul]
      have hh : |h n| ≤ 1 := by
        unfold h
        rw [abs_of_pos (by positivity)]
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      calc |h n| * |g n s| ≤ 1 * M := mul_le_mul hh (hM _) (abs_nonneg _) (by norm_num)
        _ = M := one_mul M
    · push Not at hex
      rw [f_eq_zero hex, abs_zero]
      exact le_trans (abs_nonneg _) (hM 0)
  have hLp : MemLp FF 1 ((volume : Measure E2).restrict (OMA.S_mo_370532.Ω 2)) := by
    refine MemLp.of_bound FF_cont.aestronglyMeasurable M (Filter.Eventually.of_forall ?_)
    intro x
    simp only [FF, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    exact hM _
  obtain ⟨_, μ₁, μ₂, hfin, heq⟩ :=
    hmain 2 le_rfl 1 le_rfl FF FF_cont.continuousOn hLp
  set K : Set E2 := closedBall (0 : E2) (3/4) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKs : K ⊆ OMA.S_mo_370532.Ω 2 := closedBall_subset_ball (by norm_num)
  obtain ⟨h1, h2⟩ := hfin K hKc hKs
  have bnd : ∀ (μ : Measure E2), μ K < ⊤ → ∀ N, ‖∫ x, φ N x ∂μ‖ ≤ μ.real K := by
    intro μ hμ N
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
    · calc ‖∫ x in K, φ N x ∂μ‖ ≤ 1 * μ.real K :=
            norm_setIntegral_le_of_norm_le_const hμ (fun x _ => φ_abs N x)
        _ = μ.real K := one_mul _
    · intro x hx
      by_contra hne
      exact hx (φ_supp N hne)
  have key : ∀ N : ℕ, (∑ n ∈ Finset.range N, h n) * cc * (∫ t, β t) ≤
      μ₁.real K + μ₂.real K := by
    intro N
    have e := heq (φ N) (φ_test N)
    rw [integral_φ, integral_f_da] at e
    have b1 := bnd μ₁ h1 N
    have b2 := bnd μ₂ h2 N
    rw [Real.norm_eq_abs] at b1 b2
    rw [e]
    have := abs_le.mp b1
    have := abs_le.mp b2
    linarith
  have hpos : 0 < cc * ∫ t, β t := mul_pos cc_pos β_int_pos
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hev := ht.eventually_gt_atTop ((μ₁.real K + μ₂.real K) / (cc * ∫ t, β t))
  obtain ⟨N, hN⟩ := hev.exists
  have k := key N
  have hhN : (∑ n ∈ Finset.range N, h n) = ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1) := rfl
  rw [hhN] at k
  rw [div_lt_iff₀ hpos] at hN
  nlinarith
