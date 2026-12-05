import FormalConjectures.ErdosProblems.«448»
import Mathlib

-- Reduction Erdos448.erdos_448.variants.hall_tenenbaum_distribution.R1 of Erdos448.erdos_448.variants.hall_tenenbaum_distribution
-- Credit: @Narden91

/-!
# Moment-method Weierstrass and Portmanteau reduction for the Hall-Tenenbaum distribution

Reduces `Erdos448.erdos_448.variants.hall_tenenbaum_distribution` (existence of a limiting
distribution function `F` for `tauPlus n / n.divisors.card`) to two classical milestones:

1. `H1`: Existence of all integer moments of `tauPlus n / n.divisors.card` along `Finset.range N`
   (Hall-Tenenbaum 1988, Divisors, Ch. 4): for every `k : ℕ`, the empirical `k`-th moment
   `(∑ n ∈ Finset.range N, (tauPlus n / n.divisors.card) ^ k) / N` converges as `N → ∞`.
2. `H2`: Riesz-Markov-Kakutani / Portmanteau CDF representation on `[0, 1]`: every positive
   normalized linear functional `Λ : C([0, 1], ℝ) → ℝ` is represented by a monotone
   distribution function `F : ℝ → ℝ` (`F(-∞) = 0`, `F(+∞) = 1`) admitting continuous
   upper/lower indicator sandwiches `g₁ ≤ 1_{(-∞, z]} ≤ g₂` at every continuity point `z` of `F`.

Inside `section Helpers` and `main`, we prove unconditionally:
- Exact range bound `0 ≤ (tauPlus n : ℝ) / (n.divisors.card : ℝ) ≤ 1` for every `n : ℕ`.
- Convergence of empirical polynomial expectations `(∑ n ∈ range N, P.eval (r n)) / N` for
  every `P : ℝ[X]` from `H1`.
- Via the Weierstrass approximation theorem on `[0, 1]` (`exists_polynomial_near_continuousMap`),
  uniform Cauchy convergence of `(∑ n ∈ range N, g (r n)) / N` for every continuous
  `g : C(Set.Icc (0 : ℝ) 1, ℝ)`.
- Construction of the positive normalized linear limit functional `Λ : C([0, 1], ℝ) → ℝ`
  (proving additivity, scalar homogeneity, positivity, and `Λ 1 = 1`).
- Exact `Set.partialDensity` identification on `Finset.range N` and Portmanteau sandwiching
  yielding `{n | tauPlus n / n.divisors.card ≤ z}.HasDensity (F z)` at every continuity
  point `z` of `F`.
-/

namespace OMA.R_Erdos448_erdos_448_variants_hall_tenenbaum_distribution_R1

open Filter Finset Real Polynomial
open scoped Topology

/-- Existence of all integer moments of `tauPlus n / n.divisors.card` (Hall-Tenenbaum 1988). -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ M : ℝ,
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N,
        ((Erdos448.tauPlus n : ℝ) / (n.divisors.card : ℝ)) ^ k) / (N : ℝ))
      atTop (𝓝 M)

/-- Riesz-Markov-Kakutani / Portmanteau distribution function representation for positive
normalized linear functionals on `C([0, 1], ℝ)`. -/
def H2 : Prop :=
  ∀ Λ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ,
    (∀ g h, Λ (g + h) = Λ g + Λ h) →
    (∀ c g, Λ (c • g) = c * Λ g) →
    (∀ g, (∀ x, 0 ≤ g x) → 0 ≤ Λ g) →
    Λ 1 = 1 →
    ∃ F : ℝ → ℝ, Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      ∀ z : ℝ, ContinuousAt F z → ∀ ε > (0 : ℝ),
        ∃ g₁ g₂ : C(Set.Icc (0 : ℝ) 1, ℝ),
          (∀ x : Set.Icc (0 : ℝ) 1, g₁ x ≤ if (x : ℝ) ≤ z then 1 else 0) ∧
          (∀ x : Set.Icc (0 : ℝ) 1, (if (x : ℝ) ≤ z then 1 else 0) ≤ g₂ x) ∧
          F z - ε ≤ Λ g₁ ∧ Λ g₂ ≤ F z + ε

section Helpers

private lemma ratio_mem_Icc (n : ℕ) :
    (Erdos448.tauPlus n : ℝ) / (n.divisors.card : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  by_cases h0 : n.divisors.card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (n.divisors.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast Erdos448.tauPlus_le_tau n

private lemma partialDensity_eq_range_sum (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    {n : ℕ | P n}.partialDensity Set.univ N =
      (∑ n ∈ Finset.range N, if P n then (1 : ℝ) else 0) / (N : ℝ) := by
  unfold Set.partialDensity
  have hnum : (({n : ℕ | P n} ∩ Set.univ) ∩ Set.Iio N).ncard =
      ((Finset.range N).filter P).card := by
    have heq : ({n : ℕ | P n} ∩ Set.univ) ∩ Set.Iio N =
        (((Finset.range N).filter P : Finset ℕ) : Set ℕ) := by
      ext n; simp [and_comm]
    rw [heq, Set.ncard_coe_finset]
  have hden : (Set.univ ∩ Set.Iio N).ncard = N := by
    have heq : Set.univ ∩ Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
      ext n; simp
    rw [heq, Set.ncard_coe_finset, Finset.card_range]
  rw [hnum, hden, Finset.sum_boole]

private lemma avg_poly_tendsto (hmom : H1) (P : ℝ[X]) :
    ∃ L : ℝ, Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N,
        P.eval ((Erdos448.tauPlus n : ℝ) / (n.divisors.card : ℝ))) / (N : ℝ))
      atTop (𝓝 L) := by
  choose M hM using hmom
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * M k, ?_⟩
  have hsum : Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k *
        ((∑ n ∈ Finset.range N,
          ((Erdos448.tauPlus n : ℝ) / (n.divisors.card : ℝ)) ^ k) / (N : ℝ)))
      atTop (𝓝 (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * M k)) :=
    tendsto_finsetSum _ fun k _ => (hM k).const_mul (P.coeff k)
  refine hsum.congr fun N => ?_
  have heval : ∀ n : ℕ,
      P.eval ((Erdos448.tauPlus n : ℝ) / (n.divisors.card : ℝ)) =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * ((Erdos448.tauPlus n : ℝ) / (n.divisors.card : ℝ)) ^ k := fun n =>
    Polynomial.eval_eq_sum_range _
  simp_rw [heval]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma avg_continuous_tendsto (hmom : H1) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∃ L : ℝ, Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N,
        g ⟨(Erdos448.tauPlus n : ℝ) / (n.divisors.card : ℝ), ratio_mem_Icc n⟩) / (N : ℝ))
      atTop (𝓝 L) := by
  let pt : ℕ → Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨(Erdos448.tauPlus n : ℝ) / (n.divisors.card : ℝ), ratio_mem_Icc n⟩
  let A : ℕ → ℝ := fun N => (∑ n ∈ Finset.range N, g (pt n)) / (N : ℝ)
  suffices hcauchy : CauchySeq A from cauchySeq_tendsto_of_complete hcauchy
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap 0 1 g (ε / 4) (by positivity)
  have hP_pt : ∀ x : Set.Icc (0 : ℝ) 1, |P.eval (x : ℝ) - g x| < ε / 4 := by
    intro x
    have h1 := (ContinuousMap.norm_lt_iff _ (by positivity)).mp hP x
    simpa [Real.norm_eq_abs] using h1
  obtain ⟨L, hL⟩ := avg_poly_tendsto hmom P
  let AP : ℕ → ℝ := fun N => (∑ n ∈ Finset.range N, P.eval ((pt n : ℝ))) / (N : ℝ)
  have hAP_cauchy : CauchySeq AP := hL.cauchySeq
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hAP_cauchy (ε / 4) (by positivity)
  refine ⟨max 1 N₀, fun m hm n hn => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hdiff_le : ∀ k : ℕ, 1 ≤ k → |A k - AP k| ≤ ε / 4 := by
    intro k hk1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hsub : A k - AP k = (∑ i ∈ Finset.range k, (g (pt i) - P.eval ((pt i : ℝ)))) / (k : ℝ) := by
      dsimp [A, AP]
      rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [hsub, abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos]
    calc
      |∑ i ∈ Finset.range k, (g (pt i) - P.eval ((pt i : ℝ)))|
          ≤ ∑ i ∈ Finset.range k, |g (pt i) - P.eval ((pt i : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range k, (ε / 4) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_sub_comm]
            exact (hP_pt (pt i)).le
      _ = (k : ℝ) * (ε / 4) := by simp
      _ = (ε / 4) * (k : ℝ) := mul_comm _ _
  have hdm := hdiff_le m hm1
  have hdn := hdiff_le n hn1
  have hdmn : |AP m - AP n| < ε / 4 := by
    simpa [Real.dist_eq] using hN₀ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq]
  have htri : |A m - A n| ≤ |A m - AP m| + |AP m - AP n| + |AP n - A n| := by
    calc
      |A m - A n| = |(A m - AP m) + ((AP m - AP n) + (AP n - A n))| := by ring_nf
      _ ≤ |A m - AP m| + |(AP m - AP n) + (AP n - A n)| := abs_add_le _ _
      _ ≤ |A m - AP m| + (|AP m - AP n| + |AP n - A n|) := by gcongr; exact abs_add_le _ _
      _ = |A m - AP m| + |AP m - AP n| + |AP n - A n| := by ring
  rw [abs_sub_comm (AP n) (A n)] at htri
  linarith

end Helpers

theorem main : H1 → H2 → type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_distribution := by
  intro hmom hriesz
  let pt : ℕ → Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨(Erdos448.tauPlus n : ℝ) / (n.divisors.card : ℝ), ratio_mem_Icc n⟩
  let emp : C(Set.Icc (0 : ℝ) 1, ℝ) → ℕ → ℝ := fun g N =>
    (∑ n ∈ Finset.range N, g (pt n)) / (N : ℝ)
  have hconv : ∀ g : C(Set.Icc (0 : ℝ) 1, ℝ), ∃ L : ℝ, Tendsto (emp g) atTop (𝓝 L) :=
    fun g => avg_continuous_tendsto hmom g
  let Λ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun g => (hconv g).choose
  have hΛ_lim : ∀ g : C(Set.Icc (0 : ℝ) 1, ℝ), Tendsto (emp g) atTop (𝓝 (Λ g)) :=
    fun g => (hconv g).choose_spec
  have hΛ_add : ∀ g h : C(Set.Icc (0 : ℝ) 1, ℝ), Λ (g + h) = Λ g + Λ h := by
    intro g h
    have heq : emp (g + h) = fun N => emp g N + emp h N := by
      funext N; dsimp [emp]
      simp only [Finset.sum_add_distrib, add_div]
    exact tendsto_nhds_unique (hΛ_lim (g + h)) (heq ▸ (hΛ_lim g).add (hΛ_lim h))
  have hΛ_smul : ∀ (c : ℝ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)), Λ (c • g) = c * Λ g := by
    intro c g
    have heq : emp (c • g) = fun N => c * emp g N := by
      funext N; dsimp [emp]
      simp only [← Finset.mul_sum, mul_div_assoc]
    exact tendsto_nhds_unique (hΛ_lim (c • g)) (heq ▸ (hΛ_lim g).const_mul c)
  have hΛ_nonneg : ∀ g : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ x, 0 ≤ g x) → 0 ≤ Λ g := by
    intro g hg
    refine ge_of_tendsto (hΛ_lim g) (Eventually.of_forall fun N => ?_)
    dsimp [emp]
    exact div_nonneg (Finset.sum_nonneg fun n _ => hg (pt n)) (Nat.cast_nonneg N)
  have hΛ_one : Λ 1 = 1 := by
    have hlim1 : Tendsto (emp 1) atTop (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [emp]
      simp [hNpos]
    exact tendsto_nhds_unique (hΛ_lim 1) hlim1
  obtain ⟨F, hFmono, hFbot, hFtop, hFsand⟩ := hriesz Λ hΛ_add hΛ_smul hΛ_nonneg hΛ_one
  refine ⟨F, hFmono, hFbot, hFtop, fun z hFz => ?_⟩
  let S : Set ℕ := {n : ℕ | (Erdos448.tauPlus n : ℝ) / (n.divisors.card : ℝ) ≤ z}
  change Tendsto (fun N : ℕ => S.partialDensity Set.univ N) atTop (𝓝 (F z))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g₁, g₂, hg₁, hg₂, hF₁, hF₂⟩ := hFsand z hFz (ε / 2) (by positivity)
  have hev1 : ∀ᶠ N : ℕ in atTop, Λ g₁ - ε / 2 < emp g₁ N := by
    have h := Metric.tendsto_atTop.mp (hΛ_lim g₁) (ε / 2) (by positivity)
    obtain ⟨N₁, hN₁⟩ := h
    filter_upwards [eventually_ge_atTop N₁] with N hN
    have hd := hN₁ N hN
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hev2 : ∀ᶠ N : ℕ in atTop, emp g₂ N < Λ g₂ + ε / 2 := by
    have h := Metric.tendsto_atTop.mp (hΛ_lim g₂) (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := h
    filter_upwards [eventually_ge_atTop N₂] with N hN
    have hd := hN₂ N hN
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hev_all : ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ Λ g₁ - ε / 2 < emp g₁ N ∧ emp g₂ N < Λ g₂ + ε / 2 :=
    (eventually_ge_atTop 1).and (hev1.and hev2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN1, h1, h2⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdens : S.partialDensity Set.univ N =
      (∑ n ∈ Finset.range N, if (pt n : ℝ) ≤ z then (1 : ℝ) else 0) / (N : ℝ) :=
    partialDensity_eq_range_sum (fun n => (Erdos448.tauPlus n : ℝ) / (n.divisors.card : ℝ) ≤ z) N
  have hlo : emp g₁ N ≤ S.partialDensity Set.univ N := by
    rw [hdens]
    dsimp [emp]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => hg₁ (pt n)) hNpos.le
  have hhi : S.partialDensity Set.univ N ≤ emp g₂ N := by
    rw [hdens]
    dsimp [emp]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => hg₂ (pt n)) hNpos.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_Erdos448_erdos_448_variants_hall_tenenbaum_distribution_R1
