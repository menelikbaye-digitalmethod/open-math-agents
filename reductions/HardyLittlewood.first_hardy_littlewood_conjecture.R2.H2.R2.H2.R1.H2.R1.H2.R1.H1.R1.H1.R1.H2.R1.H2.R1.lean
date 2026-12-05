import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1: Quartic 2-Zero Edge Boundary Reduction to Selberg 2D Sieve

This reduction resolves the 2-zero edge boundary frequencies (`card = 2`) of the 3D quartic
(`|I| = 4`) discrete Fourier expansion in
`R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2` into two unconditional ingredients:
- `H1`: **Zero-frequency vanishing** (PNT in arithmetic progressions): for every `W > 0`,
  `r : ZMod W`, and `c : ℕ` with `IsUnit (r + c)`, the normalized balanced sum
  `(1 / N) * ∑_{1 ≤ n ≤ N, n ≡ r (mod W)} ((W.totient / W) * Λ(n + c) - 1)` tends to `0`.
- `H2`: **Unconditional `O(1)` upper bound on pairwise correlations** (Selberg 2D sieve):
  for every valid `m` and `i₁ ≠ i₂`, eventually in `s`, for every surviving `r : ZMod W`,
  the normalized pairwise correlation `|(W / N) * ∑_{n ≡ r (mod W)} f_{i₁}(n) * f_{i₂}(n)|`
  is eventually bounded by a constant `C > 0`.

On each 2-zero edge, two coordinates of `ξ : (I.erase i₀) → Fin (N + 1)` vanish and one
coordinate `j₀ ∈ I.erase i₀` varies over nonzero frequencies. Decomposing the `card = 2`
frequency set into the 3 disjoint fibers indexed by `j₀` and applying `discrete_parseval`
evaluates each 1D sum in terms of pairwise correlations and zero-frequency sums `E j 0`,
showing `H1 → H2 → parent.H2`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology

/-- Vanishing of the zero-frequency (`ξ = 0`) balanced `W`-tricked exponential sum on every
arithmetic progression `n ≡ r (mod W)` with `r + c` a unit modulo `W`. -/
def H1 : Prop :=
  ∀ (W : ℕ), 0 < W → ∀ (r : ZMod W) (c : ℕ), IsUnit (r + (c : ZMod W)) →
    Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + c) - 1))
      atTop (𝓝 0)

/-- Unconditional `O(1)` upper bound (Selberg 2D sieve) on pairwise balanced `W`-tricked
von Mangoldt correlations on every surviving residue class `r : ZMod W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁) - 1) *
          ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂) - 1)| ≤ C

/- ### Part 1: Combinatorial fiber decomposition and discrete Parseval -/

lemma sum_fin_nonzero_eq_sum_range_sub_zero {α : Type*} [AddCommGroup α] (N : ℕ) (g : ℕ → α) :
    ∑ a ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun a => a.val ≠ 0), g a.val =
      (∑ ξ ∈ Finset.range (N + 1), g ξ) - g 0 := by
  have huniv :
      (Finset.univ : Finset (Fin (N + 1))) =
        insert (0 : Fin (N + 1))
          ((Finset.univ : Finset (Fin (N + 1))).filter (fun a => a.val ≠ 0)) := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases ha : a.val = 0
    · left
      exact Fin.ext ha
    · right
      exact ha
  have hnotmem :
      (0 : Fin (N + 1)) ∉
        (Finset.univ : Finset (Fin (N + 1))).filter (fun a => a.val ≠ 0) := by
    simp
  have hsum :
      ∑ ξ ∈ Finset.range (N + 1), g ξ =
        g 0 + ∑ a ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun a => a.val ≠ 0), g a.val := by
    rw [← Fin.sum_univ_eq_sum_range g (N + 1)]
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert hnotmem, Fin.val_zero]
  rw [hsum]
  abel

lemma parseval_sum_eq (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 N) (f g : ℕ → ℝ) :
    ∑ ξ ∈ Finset.range (N + 1),
      (∑ n ∈ A, (f n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
      starRingEnd ℂ
        (∑ n ∈ A, (g n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
    ((N + 1 : ℕ) : ℂ) * ((∑ n ∈ A, f n * g n : ℝ) : ℂ) := by
  have hM0 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hpars := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.discrete_parseval
    N A hA f g
  rw [hpars, ← mul_assoc, mul_one_div_cancel hM0, one_mul]

lemma filter_two_zeros_eq_biUnion {J : Type*} [Fintype J] [DecidableEq J]
    (hJ3 : (Finset.univ : Finset J).card = 3) (N : ℕ) :
    (Finset.univ : Finset (J → Fin (N + 1))).filter
        (fun ξ => ((Finset.univ : Finset J).filter (fun j => (ξ j).val = 0)).card = 2) =
      (Finset.univ : Finset J).biUnion (fun j₀ =>
        ((Finset.univ : Finset (Fin (N + 1))).filter (fun a => a.val ≠ 0)).image
          (fun a => fun j : J => if j = j₀ then a else 0)) := by
  ext ξ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · intro hcard2
    have hsum :
        ((Finset.univ : Finset J).filter (fun j => (ξ j).val = 0)).card +
        ((Finset.univ : Finset J).filter (fun j => ¬ (ξ j).val = 0)).card =
        (Finset.univ : Finset J).card := by
      simpa using Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset J) (fun j => (ξ j).val = 0) (fun _ => (1 : ℕ))
    have hcard1 : ((Finset.univ : Finset J).filter (fun j => ¬ (ξ j).val = 0)).card = 1 := by
      omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨j₀, ξ j₀, ?_, ?_⟩
    · have hmem : j₀ ∈ (Finset.univ : Finset J).filter (fun j => ¬ (ξ j).val = 0) := by
        rw [hj₀]
        exact Finset.mem_singleton_self j₀
      exact (Finset.mem_filter.mp hmem).2
    · funext j
      by_cases hjj : j = j₀
      · subst hjj
        simp
      · simp only [if_neg hjj]
        by_contra hne
        have hval : ¬ (ξ j).val = 0 := fun hv => hne (Fin.ext hv.symm)
        have hmem : j ∈ (Finset.univ : Finset J).filter (fun j => ¬ (ξ j).val = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hval⟩
        rw [hj₀, Finset.mem_singleton] at hmem
        exact hjj hmem
  · rintro ⟨j₀, a, ha, rfl⟩
    have hfilt :
        (Finset.univ : Finset J).filter
          (fun j => ((if j = j₀ then a else (0 : Fin (N + 1)))).val = 0) =
        (Finset.univ : Finset J).erase j₀ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hjj : j = j₀
      · subst hjj
        simp [ha]
      · simp [hjj]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ j₀), hJ3]

lemma fiber_pairwise_disjoint {J : Type*} [Fintype J] [DecidableEq J] (N : ℕ) :
    Set.PairwiseDisjoint ((Finset.univ : Finset J) : Set J) (fun j₀ =>
      ((Finset.univ : Finset (Fin (N + 1))).filter (fun a => a.val ≠ 0)).image
        (fun a => fun j : J => if j = j₀ then a else 0)) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro ξ h1 h2
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨a₁, ha₁, rfl⟩ := h1
  obtain ⟨a₂, _, heq⟩ := h2
  have hval := congrFun heq j₁
  simp [hne] at hval
  exact ha₁ (by rw [← hval]; rfl)

/- ### Part 2: Main reduction theorem -/

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal I hI4 i₀ hi₀ ε hε
  classical
  have hcard3 : (I.erase i₀).card = 3 := by
    rw [Finset.card_erase_of_mem hi₀, hI4]
  have huniv3 : (Finset.univ : Finset (I.erase i₀)).card = 3 := by
    simp [hcard3]
  have hbd_all : ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
      ∀ j₀ : I.erase i₀,
      let W := 2 * ∏ q ∈ s, (q : ℕ)
      ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
        |(W : ℝ) / (N : ℝ) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j₀.1) - 1) *
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1)| ≤ C := by
    rw [Filter.eventually_all]
    intro j₀
    have hne : j₀.1 ≠ i₀ := (Finset.mem_erase.mp j₀.2).1
    exact hH2 m hzero heven hinj hlocal j₀.1 i₀ hne
  filter_upwards [hbd_all] with s hs
  intro W r hr
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  have ht : ∀ i : Fin (k + 2),
      Tendsto (fun N : ℕ =>
        (1 / (N : ℝ)) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1))
        atTop (𝓝 0) :=
    fun i => hH1 W hWpos r (m i) (hr i)
  have hper_j0 : ∀ j₀ : I.erase i₀, ∀ᶠ N : ℕ in atTop,
      |(∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀,
          ((1 / (N : ℝ)) *
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1))) *
        ((W : ℝ) / (N : ℝ) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j₀.1) - 1) *
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1))| < ε / 6 := by
    intro j₀
    obtain ⟨C, hC, hNC⟩ := hs j₀ r hr
    have hprod_t :
        Tendsto (fun N : ℕ =>
          ∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀,
            ((1 / (N : ℝ)) *
              ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1)))
          atTop (𝓝 0) := by
      have hne_er : ((Finset.univ : Finset (I.erase i₀)).erase j₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j₀), huniv3]
        norm_num
      have hzero_prod : (∏ _j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, (0 : ℝ)) = 0 := by
        rw [Finset.prod_const, zero_pow (Finset.card_pos.mpr hne_er).ne']
      rw [← hzero_prod]
      exact tendsto_finsetProd _ (fun j _ => ht j.1)
    have hsmall : ∀ᶠ N : ℕ in atTop,
        |∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀,
            ((1 / (N : ℝ)) *
              ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1))| <
          ε / (6 * C) := by
      have h := Metric.tendsto_nhds.mp hprod_t (ε / (6 * C)) (by positivity)
      filter_upwards [h] with N hN
      simpa only [Real.dist_eq, sub_zero] using hN
    filter_upwards [hNC, hsmall] with N hCN hSN
    rw [abs_mul]
    calc
      |∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, _| *
          |(W : ℝ) / (N : ℝ) * ∑ n ∈ _, _|
          ≤ |∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, _| * C :=
            mul_le_mul_of_nonneg_left hCN (abs_nonneg _)
      _ < (ε / (6 * C)) * C := mul_lt_mul_of_pos_right hSN hC
      _ = ε / 6 := by field_simp [hC.ne']
  have hall_j0 : ∀ᶠ N : ℕ in atTop, ∀ j₀ : I.erase i₀,
      |(∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀,
          ((1 / (N : ℝ)) *
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1))) *
        ((W : ℝ) / (N : ℝ) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j₀.1) - 1) *
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1))| < ε / 6 :=
    Filter.eventually_all.mpr hper_j0
  have hquartic_t :
      Tendsto (fun N : ℕ =>
        (W : ℝ) *
          (∏ j : I.erase i₀,
            ((1 / (N : ℝ)) *
              ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1))) *
          ((1 / (N : ℝ)) *
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1)))
        atTop (𝓝 0) := by
    have hprod_t :
        Tendsto (fun N : ℕ =>
          ∏ j : I.erase i₀,
            ((1 / (N : ℝ)) *
              ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1)))
          atTop (𝓝 0) := by
      have hzero_prod : (∏ _j : I.erase i₀, (0 : ℝ)) = 0 := by
        rw [Finset.prod_const, huniv3]
        norm_num
      rw [← hzero_prod]
      exact tendsto_finsetProd _ (fun j _ => ht j.1)
    simpa using ((hprod_t.const_mul (W : ℝ)).mul (ht i₀))
  have hquartic_small : ∀ᶠ N : ℕ in atTop,
      |(W : ℝ) *
        (∏ j : I.erase i₀,
          ((1 / (N : ℝ)) *
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1))) *
        ((1 / (N : ℝ)) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1))| < ε / 6 := by
    have h := Metric.tendsto_nhds.mp hquartic_t (ε / 6) (by positivity)
    filter_upwards [h] with N hN
    simpa only [Real.dist_eq, sub_zero] using hN
  filter_upwards [eventually_gt_atTop 0, hall_j0, hquartic_small] with N hN0 hNj0 hNq
  set A : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set f : Fin (k + 2) → ℕ → ℝ := fun i n =>
    (W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1
  set E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
    ∑ n ∈ A, (f i n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  set S : Fin (k + 2) → ℝ := fun i => ∑ n ∈ A, f i n
  set P : I.erase i₀ → ℝ := fun j₀ => ∑ n ∈ A, f j₀.1 n * f i₀ n
  have hE0 : ∀ i : Fin (k + 2), E i 0 = (S i : ℂ) := by
    intro i
    simp [E, S]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hN1c : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  set q : ℝ := (N : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    exact (div_le_one (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))).mpr
      (by exact_mod_cast Nat.le_succ N)
  have hq2_0 : 0 ≤ q ^ 2 := by positivity
  have hq2_1 : q ^ 2 ≤ 1 := by nlinarith
  have hq3_0 : 0 ≤ q ^ 3 := by positivity
  have hq3_1 : q ^ 3 ≤ 1 := by nlinarith
  set T₁ : I.erase i₀ → ℝ := fun j₀ =>
    q ^ 2 * (∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, ((1 / (N : ℝ)) * S j.1)) *
      ((W : ℝ) / (N : ℝ) * P j₀)
  set T₂ : ℝ :=
    q ^ 3 * ((W : ℝ) * (∏ j : I.erase i₀, ((1 / (N : ℝ)) * S j.1)) * ((1 / (N : ℝ)) * S i₀))
  have hfiber_eval : ∀ j₀ : I.erase i₀,
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 3)) *
        (∑ ξ ∈ ((Finset.univ : Finset (Fin (N + 1))).filter (fun a => a.val ≠ 0)).image
            (fun a => fun j : I.erase i₀ => if j = j₀ then a else 0),
          (∏ j : I.erase i₀, E j.1 (ξ j).val) *
          starRingEnd ℂ
            (∑ n ∈ A, (f i₀ n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))) =
      ((T₁ j₀ - T₂ : ℝ) : ℂ) := by
    intro j₀
    have hinj_emb : Set.InjOn (fun a : Fin (N + 1) => fun j : I.erase i₀ => if j = j₀ then a else 0)
        (((Finset.univ : Finset (Fin (N + 1))).filter (fun a => a.val ≠ 0)) : Set (Fin (N + 1))) := by
      intro a₁ _ a₂ _ heq
      have h := congrFun heq j₀
      simpa using h
    rw [Finset.sum_image hinj_emb]
    have hterm : ∀ a ∈ (Finset.univ : Finset (Fin (N + 1))).filter (fun a => a.val ≠ 0),
        (∏ j : I.erase i₀, E j.1 ((if j = j₀ then a else (0 : Fin (N + 1)))).val) *
        starRingEnd ℂ
          (∑ n ∈ A, (f i₀ n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ j : I.erase i₀, (((if j = j₀ then a else (0 : Fin (N + 1)))).val : ℂ)) *
                (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
        (∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, (S j.1 : ℂ)) *
          (E j₀.1 a.val * starRingEnd ℂ (E i₀ a.val)) := by
      intro a _
      have hprod_eq :
          (∏ j : I.erase i₀, E j.1 ((if j = j₀ then a else (0 : Fin (N + 1)))).val) =
          E j₀.1 a.val * ∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, (S j.1 : ℂ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        simp only [ite_true]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [hne, hE0]
      have hsum_eq :
          (∑ j : I.erase i₀, (((if j = j₀ then a else (0 : Fin (N + 1)))).val : ℂ)) = (a.val : ℂ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        simp only [ite_true]
        have hrest :
            ∑ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀,
              (((if j = j₀ then a else (0 : Fin (N + 1)))).val : ℂ) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [hne]
        rw [hrest, add_zero]
      rw [hprod_eq, hsum_eq]
      dsimp only [E]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_fin_nonzero_eq_sum_range_sub_zero N (fun ξ => E j₀.1 ξ * starRingEnd ℂ (E i₀ ξ)),
      parseval_sum_eq N A (Finset.filter_subset _ _) (f j₀.1) (f i₀),
      hE0 j₀.1, hE0 i₀, Complex.conj_ofReal]
    have herase_card : ((Finset.univ : Finset (I.erase i₀)).erase j₀).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), huniv3]
    have hprod_er :
        (∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, ((1 / (N : ℂ)) * (S j.1 : ℂ))) =
          (1 / (N : ℂ)) ^ 2 * ∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, (S j.1 : ℂ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, herase_card]
    have hprod_all :
        (∏ j : I.erase i₀, ((1 / (N : ℂ)) * (S j.1 : ℂ))) =
          (1 / (N : ℂ)) ^ 3 * ((S j₀.1 : ℂ) *
            ∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, (S j.1 : ℂ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, huniv3]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    dsimp only [T₁, T₂, q, P]
    push_cast
    rw [hprod_er, hprod_all]
    field_simp [hNc, hN1c]
  have hmain_eq :
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ ∈ (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
            (fun ξ => ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 2),
          (∏ j : I.erase i₀, E j.1 (ξ j).val) *
          starRingEnd ℂ
            (∑ n ∈ A, (f i₀ n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
      ((∑ j₀ : I.erase i₀, (T₁ j₀ - T₂) : ℝ) : ℂ) := by
    rw [hcard3, filter_two_zeros_eq_biUnion huniv3 N,
      Finset.sum_biUnion (fiber_pairwise_disjoint N), Finset.mul_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j₀ _
    exact hfiber_eval j₀
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
    ∑ ξ ∈ (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
        (fun ξ => ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 2),
      (∏ j : I.erase i₀, E j.1 (ξ j).val) *
      starRingEnd ℂ
        (∑ n ∈ A, (f i₀ n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε
  rw [hmain_eq, Complex.norm_real, Real.norm_eq_abs]
  have hT2_bd : |T₂| < ε / 6 := by
    dsimp only [T₂]
    rw [abs_mul, abs_of_nonneg hq3_0]
    calc
      q ^ 3 * |(W : ℝ) * (∏ j : I.erase i₀, ((1 / (N : ℝ)) * S j.1)) * ((1 / (N : ℝ)) * S i₀)|
          ≤ 1 * |(W : ℝ) * (∏ j : I.erase i₀, ((1 / (N : ℝ)) * S j.1)) * ((1 / (N : ℝ)) * S i₀)| :=
            mul_le_mul_of_nonneg_right hq3_1 (abs_nonneg _)
      _ = |(W : ℝ) * (∏ j : I.erase i₀, ((1 / (N : ℝ)) * S j.1)) * ((1 / (N : ℝ)) * S i₀)| := one_mul _
      _ < ε / 6 := hNq
  have hterm_bd : ∀ j₀ ∈ (Finset.univ : Finset (I.erase i₀)), |T₁ j₀ - T₂| < ε / 3 := by
    intro j₀ _
    have hT1_bd : |T₁ j₀| < ε / 6 := by
      dsimp only [T₁]
      rw [mul_assoc, abs_mul, abs_of_nonneg hq2_0]
      calc
        q ^ 2 * |(∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, ((1 / (N : ℝ)) * S j.1)) *
            ((W : ℝ) / (N : ℝ) * P j₀)|
            ≤ 1 * |(∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, ((1 / (N : ℝ)) * S j.1)) *
                ((W : ℝ) / (N : ℝ) * P j₀)| :=
              mul_le_mul_of_nonneg_right hq2_1 (abs_nonneg _)
        _ = |(∏ j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀, ((1 / (N : ℝ)) * S j.1)) *
              ((W : ℝ) / (N : ℝ) * P j₀)| := one_mul _
        _ < ε / 6 := hNj0 j₀
    have htri : |T₁ j₀ - T₂| ≤ |T₁ j₀| + |T₂| := abs_sub (T₁ j₀) T₂
    linarith
  have hne_univ : (Finset.univ : Finset (I.erase i₀)).Nonempty := by
    rw [← Finset.card_pos, huniv3]
    norm_num
  calc
    |∑ j₀ : I.erase i₀, (T₁ j₀ - T₂)|
        ≤ ∑ j₀ : I.erase i₀, |T₁ j₀ - T₂| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _j₀ : I.erase i₀, (ε / 3) := Finset.sum_lt_sum_of_nonempty hne_univ hterm_bd
    _ = ε := by
      rw [Finset.sum_const, huniv3, nsmul_eq_mul]
      ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
