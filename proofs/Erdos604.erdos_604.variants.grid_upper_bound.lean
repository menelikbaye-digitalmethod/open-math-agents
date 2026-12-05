import FormalConjectures.ErdosProblems.«604»
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs

/-! Factor the indicator of sums of two squares under Dirichlet convolution.
The mod-four character bounds its reciprocal sum, and Chebyshev's estimate
then bounds the logarithmically weighted count. The grid construction follows
the Erdős 604 reduction by @JaviSoto. -/

namespace Erdos604Grid

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction EuclideanGeometry Classical

noncomputable section

/-- A step of 0 forbids a prime, 1 allows every exponent, and 2 allows even exponents. -/
private def Allowed (step : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ p, step p ∣ n.factorization p

private def indicator (step : ℕ → ℕ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if n ≠ 0 ∧ Allowed step n then 1 else 0, by simp⟩

private lemma indicator_nonneg (step : ℕ → ℕ) (n : ℕ) : 0 ≤ indicator step n := by
  classical
  change 0 ≤ if n ≠ 0 ∧ Allowed step n then (1 : ℝ) else 0
  split <;> norm_num

private lemma allowed_mul (step : ℕ → ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m.Coprime n) : Allowed step (m * n) ↔ Allowed step m ∧ Allowed step n := by
  simp only [Allowed, Nat.factorization_mul hm hn, Finsupp.add_apply, ← forall_and]
  apply forall_congr'
  intro p
  have hz : m.factorization p = 0 ∨ n.factorization p = 0 := by
    by_cases hp : p ∈ m.primeFactors
    · exact Or.inr (Finsupp.notMem_support_iff.mp (disjoint_left.mp h.disjoint_primeFactors hp))
    · exact Or.inl (Finsupp.notMem_support_iff.mp hp)
  rcases hz with hz | hz <;> simp [hz]

private lemma indicator_mult (step : ℕ → ℕ) : (indicator step).IsMultiplicative := by
  classical
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [indicator, Allowed], ?_⟩
  intro m n hm hn h
  have ha := allowed_mul step hm hn h
  by_cases h₁ : Allowed step m <;> by_cases h₂ : Allowed step n <;>
    simp [indicator, hm, hn, ha, h₁, h₂]

private lemma indicator_pow (step : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    indicator step (p ^ k) = if step p ∣ k then 1 else 0 := by
  classical
  have h : Allowed step (p ^ k) ↔ step p ∣ k := by
    rw [Allowed, hp.factorization_pow]
    refine ⟨fun h => by simpa using h p, fun h q => ?_⟩
    by_cases hqp : p = q <;> simp_all
  simp [indicator, hp.ne_zero, h]

private def goodStep (p : ℕ) := if p % 4 = 3 then 2 else 1
private def splitStep (p : ℕ) := if p % 4 = 1 then 1 else 0
private def badStep (p : ℕ) := if p % 4 = 1 then 0 else goodStep p

private abbrev good := indicator goodStep
private abbrev splitPart := indicator splitStep
private abbrev bad := indicator badStep

private def chi : ArithmeticFunction ℝ :=
  ⟨fun n => (ZMod.χ₄ n : ℝ), by norm_num [ZMod.χ₄_nat_eq_if_mod_four]⟩

private lemma chi_apply (n : ℕ) : chi n = (ZMod.χ₄ n : ℝ) := rfl

private lemma chi_mult : chi.IsMultiplicative := by
  refine ⟨by norm_num [chi, ZMod.χ₄_nat_eq_if_mod_four], fun {m n} _ => ?_⟩
  simp only [chi_apply, Nat.cast_mul, map_mul, Int.cast_mul]

private lemma chi_pow (p k : ℕ) : chi (p ^ k) = chi p ^ k := by
  simp only [chi_apply, Nat.cast_pow, map_pow, Int.cast_pow]

private lemma convolution_pow (f g : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ j ∈ range (k + 1), f (p ^ j) * g (p ^ (k - j)) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => f a * g b),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun j hj => ?_
  have hjk := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have eq : p ^ k / p ^ j = p ^ (k - j) :=
    Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _) (by rw [← pow_add, Nat.sub_add_cancel hjk])
  rw [eq]

private lemma convolution_zero_step (step : ℕ → ℕ) (g : ArithmeticFunction ℝ)
    {p : ℕ} (hp : p.Prime) (h : step p = 0) (k : ℕ) :
    (indicator step * g) (p ^ k) = g (p ^ k) := by
  rw [convolution_pow _ _ hp]
  simp_rw [indicator_pow step hp, h, zero_dvd_iff]
  rw [sum_eq_single 0] <;> simp +contextual

private lemma good_factor : good = splitPart * bad := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (indicator_mult _) _
    ((indicator_mult _).mul (indicator_mult _))).2
  intro p k hp
  by_cases h : p % 4 = 1
  · rw [mul_comm, convolution_zero_step _ _ hp (by simp [badStep, h])]
    simp [indicator_pow _ hp, goodStep, splitStep, h]
  · rw [convolution_zero_step _ _ hp (by simp [splitStep, h])]
    simp [indicator_pow _ hp, badStep, h]

private abbrev zetaR : ArithmeticFunction ℝ := ↑ArithmeticFunction.zeta

private lemma split_good : splitPart * good = zetaR * chi := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((indicator_mult _).mul (indicator_mult _)) _ (isMultiplicative_zeta.natCast.mul chi_mult)).2
  intro p k hp
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp only [chi_pow]
  rcases hp.eq_two_or_odd with rfl | hpodd
  · have hc : chi 2 = 0 := by norm_num [chi, ZMod.χ₄_nat_eq_if_mod_four]
    rw [hc, convolution_zero_step _ _ Nat.prime_two (by decide)]
    simp [indicator_pow _ Nat.prime_two, goodStep]
  by_cases h : p % 4 = 1
  · have hc : chi p = 1 := by simp only [chi_apply, ZMod.χ₄_nat_one_mod_four h, Int.cast_one]
    rw [convolution_pow _ _ hp, hc]
    simp [indicator_pow _ hp, goodStep, splitStep, h]
  · have h3 : p % 4 = 3 := by omega
    have hc : chi p = -1 := by simp only [chi_apply, ZMod.χ₄_nat_three_mod_four h3, Int.cast_neg, Int.cast_one]
    rw [convolution_zero_step _ _ hp (by simp [splitStep, h]), hc, neg_one_geom_sum]
    have he : Even (k + 1) ↔ ¬ 2 ∣ k := by rw [even_iff_two_dvd]; omega
    by_cases hk : 2 ∣ k <;> simp [indicator_pow _ hp, goodStep, h3, he, hk]

private lemma good_convolution :
    good * good = bad * (zetaR * chi) := by
  rw [← split_good, ← mul_assoc, mul_comm bad splitPart, ← good_factor]


/-- Reindex the divisor sum by the two factors of each integer up to the cutoff. -/
private lemma sum_convolution_cutoff (F : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, F x.1 x.2) =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), F a b := by
  let T := Ioc 0 N ×ˢ Ioc 0 N
  calc
    _ = ∑ x ∈ T with x.1 * x.2 ∈ Ioc 0 N, F x.1 x.2 := by
      rw [← sum_fiberwise_eq_sum_filter T (Ioc 0 N) (fun x => x.1 * x.2)]
      exact sum_congr rfl fun n hn => by
        obtain ⟨hn, hN⟩ := mem_Ioc.mp hn
        rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.ne' hN]
    _ = _ := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter]
      congr 1
      ext b
      have hp := (mem_Ioc.mp ha).1
      simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hp]
      have hn : b * a ≤ N → b ≤ N := fun h =>
        (Nat.le_mul_of_pos_right _ hp).trans h
      grind [Nat.mul_pos, Nat.mul_comm]

private def reciprocal (f : ArithmeticFunction ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, f n / (n : ℝ)

private lemma reciprocal_mul (f g : ArithmeticFunction ℝ) (N : ℕ) :
    reciprocal (f * g) N = ∑ a ∈ Ioc 0 N, f a / (a : ℝ) * reciprocal g (N / a) := by
  unfold reciprocal
  simp only [mul_apply, sum_div, mul_sum]
  rw [← sum_convolution_cutoff (fun a b => f a / (a : ℝ) * (g b / (b : ℝ)))]
  refine sum_congr rfl fun n _ => sum_congr rfl fun x hx => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, Nat.cast_mul, div_mul_div_comm]

private lemma reciprocal_mono {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n)
    {a b : ℕ} (h : a ≤ b) : reciprocal f a ≤ reciprocal f b :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h) fun n _ _ =>
    div_nonneg (hf n) (Nat.cast_nonneg _)

private lemma reciprocal_square_le {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    reciprocal f N ^ 2 ≤ reciprocal (f * f) (N ^ 2) := by
  rw [reciprocal_mul, sq, mul_comm, show reciprocal f N * reciprocal f N =
      ∑ a ∈ Ioc 0 N, f a / (a : ℝ) * reciprocal f N by rw [← sum_mul]; rfl]
  have hN : N ≤ N ^ 2 := by nlinarith
  refine (sum_le_sum fun a ha => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hN) fun a _ _ =>
      mul_nonneg (div_nonneg (hf _) (Nat.cast_nonneg _)) (sum_nonneg fun j _ =>
        div_nonneg (hf _) (Nat.cast_nonneg _)))
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (hf _) (Nat.cast_nonneg _))
  refine reciprocal_mono hf ((Nat.le_div_iff_mul_le (mem_Ioc.mp ha).1).2 ?_)
  simpa [sq] using Nat.mul_le_mul_left N (mem_Ioc.mp ha).2

private lemma chi_period (k r : ℕ) : chi (4 * k + r) = chi r := by
  simp only [chi_apply, ZMod.χ₄_nat_eq_if_mod_four,
    show (4 * k + r) % 2 = r % 2 by omega, show (4 * k + r) % 4 = r % 4 by omega]

private lemma chi_reciprocal_le (N : ℕ) : reciprocal chi N ≤ 1 := by
  have h0 (k : ℕ) : chi (4 * k) = 0 := by
    simpa only [add_zero] using (chi_period k 0).trans (ArithmeticFunction.map_zero (f := chi))
  have h1 : chi 1 = 1 := chi_mult.map_one
  have h2 : chi 2 = 0 := by norm_num [chi, ZMod.χ₄_nat_eq_if_mod_four]
  have h3 : chi 3 = -1 := by norm_num [chi, ZMod.χ₄_nat_eq_if_mod_four]
  have hstep (n : ℕ) : reciprocal chi (n + 1) =
      reciprocal chi n + chi (n + 1) / (n + 1 : ℕ) := by
    simp only [reciprocal, sum_Ioc_succ_top (Nat.zero_le n)]
  have peak (k : ℕ) : reciprocal chi (4 * k + 1) ≤ 1 := by
    induction k with
    | zero => simp [reciprocal, h1]
    | succ k ih =>
      rw [show 4 * (k + 1) + 1 = ((((4 * k + 1) + 1) + 1) + 1) + 1 by omega, hstep, hstep, hstep, hstep]
      simp only [show 4 * k + 1 + 1 = 4 * k + 2 by omega, show 4 * k + 2 + 1 = 4 * k + 3 by omega,
        show 4 * k + 3 + 1 = 4 * (k + 1) by omega,
        chi_period, h0, h1, h2, h3, zero_div, add_zero, neg_div]
      have hb : (1 : ℝ) / (↑(4 * (k + 1) + 1) : ℝ) ≤ 1 / (↑(4 * k + 3) : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show 4 * k + 3 ≤ 4 * (k + 1) + 1 by omega)
      linarith
  have decomp : N = 4 * (N / 4) + N%4 := by omega
  conv_lhs => rw [decomp]
  generalize N / 4 = k
  have hr : N%4 < 4 := Nat.mod_lt _ (by decide)
  generalize N%4 = r at hr ⊢
  have hk := peak k
  interval_cases r
  · rw [add_zero]
    rw [hstep, chi_period, h1] at hk
    linarith [show (0:ℝ) ≤ 1 / (↑(4 * k + 1) : ℝ) by positivity]
  · exact hk
  · rw [show 4 * k + 2 = (4 * k + 1) + 1 by omega, hstep,
      show 4 * k + 1 + 1 = 4 * k + 2 by omega, chi_period, h2, zero_div, add_zero]
    exact hk
  · rw [show 4 * k + 3 = (4 * k + 1) + 1 + 1 by omega, hstep, hstep]
    simp only [show 4 * k + 1 + 1 = 4 * k + 2 by omega, show 4 * k + 2 + 1 = 4 * k + 3 by omega,
      chi_period, h2, h3, zero_div, add_zero, neg_div]
    linarith [show (0:ℝ) ≤ 1 / (↑(4 * k + 3) : ℝ) by positivity]

private lemma zeta_chi_bound (N : ℕ) : reciprocal (zetaR * chi) N ≤ 1 + Real.log N := by
  rw [reciprocal_mul]
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (n : ℝ)⁻¹ := by
      refine sum_le_sum fun n hn => ?_
      have hp := (mem_Ioc.mp hn).1
      simpa [zetaR, hp.ne', one_div] using
        mul_le_mul_of_nonneg_left (chi_reciprocal_le (N / n))
          (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
    _ ≤ _ := by
      simpa [harmonic_eq_sum_Icc, show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc 0 N]
        using harmonic_le_one_add_log N

private lemma sum_indicator (step : ℕ → ℕ) (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 N, indicator step n * f n) =
      ∑ n ∈ (Ioc 0 N).filter (Allowed step), f n := by
  classical
  rw [sum_filter]
  refine sum_congr rfl fun n hn => ?_
  by_cases h : Allowed step n <;> simp [indicator, (mem_Ioc.mp hn).1.ne', h]

/-- The nonsplit part is a square times either 1 or 2. -/
private lemma bad_square {n : ℕ} (hn : 0 < n) (h : Allowed badStep n) :
    ∃ a k : ℕ, 0 < a ∧ k < 2 ∧ n = (k + 1) * a ^ 2 := by
  obtain ⟨c, a, hc, ha, hn', hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hcsub : c.primeFactors ⊆ {2} := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have he := Nat.factorization_eq_one_of_squarefree hs hp' (Nat.dvd_of_mem_primeFactors hp)
    have hd := h p
    rw [← hn', Nat.factorization_mul (pow_ne_zero _ ha.ne') hc.ne', Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.nsmul_apply, smul_eq_mul, he] at hd
    by_contra hne
    simp only [mem_singleton] at hne
    have hodd := hp'.eq_two_or_odd.resolve_left hne
    by_cases h1 : p % 4 = 1
    · simp [badStep, h1] at hd
    · have h3 : p % 4 = 3 := by omega
      rw [show badStep p = 2 by simp [badStep, goodStep, h3]] at hd
      omega
  rw [← Nat.prod_primeFactors_of_squarefree hs] at hn'
  by_cases h2 : 2 ∈ c.primeFactors
  · have he : c.primeFactors = {2} := Subset.antisymm hcsub (singleton_subset_iff.mpr h2)
    refine ⟨a, 1, ha, by decide, ?_⟩
    simpa [he, mul_comm] using hn'.symm
  · have he : c.primeFactors = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      h2 ((mem_singleton.mp (hcsub hp)) ▸ hp)
    exact ⟨a, 0, ha, by decide, by simpa [he] using hn'.symm⟩

private lemma bad_reciprocal_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ N, reciprocal bad N ≤ B := by
  classical
  let u (n : ℕ) := ((n : ℝ) ^ 2)⁻¹
  have hu : Summable u := by
    simp [u, ← one_div, Real.summable_one_div_nat_pow]
  have hu' : 0 ≤ ∑' n, u n := tsum_nonneg fun n => by simp [u]
  refine ⟨2 * (∑' n, u n) + 1, by linarith, ?_⟩
  intro N
  let T := range 2 ×ˢ Ioc 0 N
  let m (x : ℕ × ℕ) := (x.1 + 1) * x.2 ^ 2
  have hsub : (Ioc 0 N).filter (Allowed badStep) ⊆ T.image m := by
    intro n hn
    obtain ⟨⟨hpos, hle⟩, hp⟩ := (mem_filter.mp hn).imp_left mem_Ioc.mp
    obtain ⟨a, k, ha, hk, rfl⟩ := bad_square hpos hp
    refine mem_image.mpr ⟨(k,a), mem_product.mpr ⟨mem_range.mpr hk, mem_Ioc.mpr ⟨ha, ?_⟩⟩, rfl⟩
    exact (show a ≤ (k + 1) * a ^ 2 by nlinarith [Nat.le_mul_of_pos_left (a ^ 2) (Nat.succ_pos k)]).trans hle
  simp only [reciprocal, div_eq_mul_inv, sum_indicator]
  calc
    _ ≤ ∑ n ∈ T.image m, (n:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by positivity
    _ ≤ ∑ x ∈ T, ((m x : ℕ) : ℝ)⁻¹ := sum_image_le_of_nonneg fun n _ => by positivity
    _ ≤ ∑ x ∈ T, u x.2 := by
      refine sum_le_sum fun x _ => ?_
      dsimp [u, m]
      push_cast
      simp only [mul_inv]
      have h1 : ((x.1:ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) x.1])
      simpa using mul_le_mul_of_nonneg_right h1 (show 0 ≤ ((x.2:ℝ) ^ 2)⁻¹ by positivity)
    _ = 2 * ∑ n ∈ Ioc 0 N, u n := by simp [T, sum_product, two_mul]
    _ ≤ 2 * (∑' n, u n) + 1 := by
      linarith [hu.sum_le_tsum (Ioc 0 N) fun n _ => by simp [u]]

private lemma good_reciprocal_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N ≥ 3, reciprocal good N ≤ C * (Real.log N).sqrt := by
  obtain ⟨B, hB, hbad⟩ := bad_reciprocal_bound
  refine ⟨Real.sqrt (4 * B), by positivity, fun N hN => ?_⟩
  have hconv (M : ℕ) : reciprocal (good * good) M ≤ B * (1 + Real.log M) := by
    rw [good_convolution, reciprocal_mul]
    calc
      _ ≤ ∑ n ∈ Ioc 0 M, bad n / (n : ℝ) * (1 + Real.log M) := by
        refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_
          (div_nonneg (indicator_nonneg _ _) (Nat.cast_nonneg _))
        obtain ⟨hn, hnM⟩ := mem_Ioc.mp hn
        have hlog : Real.log (↑(M / n : ℕ)) ≤ Real.log M :=
          Real.log_le_log (by exact_mod_cast Nat.div_pos hnM hn)
            (by exact_mod_cast Nat.div_le_self M n)
        linarith [zeta_chi_bound (M / n)]
      _ = reciprocal bad M * (1 + Real.log M) := by rw [reciprocal, sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbad M) (by positivity)
  have hlog : 1 ≤ Real.log N := by
    apply (show 1 ≤ Real.log 3 by
      have h := Real.exp_one_lt_d9
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith).trans
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hsq := (reciprocal_square_le (indicator_nonneg _) N).trans (hconv (N ^ 2))
  rw [Nat.cast_pow, Real.log_pow] at hsq
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * B), Real.sq_sqrt (by linarith : 0 ≤ Real.log N)]
  norm_num at hsq
  nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hlog)]

private def logCount (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, good (n / d) * Λ d

private lemma logCount_mul {a b : ℕ} (h : a.Coprime b) :
    logCount (a * b) = logCount a * good b + logCount b * good a := by
  simp only [logCount]
  have keep (n : ℕ) :
      (∑ d ∈ n.divisors, good (n / d) * Λ d) =
        ∑ d ∈ n.divisors with IsPrimePow d, good (n / d) * Λ d := by
    rw [sum_filter]
    exact sum_congr rfl fun d _ => by
      by_cases hd : IsPrimePow d
      · simp [hd]
      · simp [hd, vonMangoldt_eq_zero_iff.mpr hd]
  have map_sum {a b : ℕ} (h : a.Coprime b) :
      (∑ d ∈ a.divisors with IsPrimePow d, good (a * b / d) * Λ d) =
        (∑ d ∈ a.divisors with IsPrimePow d, good (a / d) * Λ d) * good b := by
    rw [sum_mul]
    refine sum_congr rfl fun d hd => ?_
    have hdvd := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    rw [mul_comm a b, Nat.mul_div_assoc _ hdvd, (indicator_mult _).map_mul_of_coprime
      (h.symm.coprime_dvd_right (Nat.div_dvd_of_dvd hdvd))]
    ring
  rw [keep, Nat.mul_divisors_filter_prime_pow h, filter_union,
    sum_union (Nat.disjoint_divisors_filter_isPrimePow h), map_sum h,
    mul_comm a b, map_sum h.symm, ← keep, ← keep]

private lemma logCount_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    logCount (p ^ k) = (∑ j ∈ range k, good (p ^ j)) * Real.log p := by
  have he : logCount (p ^ k) = (good * Λ) (p ^ k) := by
    rw [logCount, mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => good a * Λ b)]
  rw [he, convolution_pow _ _ hp, sum_range_succ, Nat.sub_self, pow_zero,
    vonMangoldt_apply_one, mul_zero, add_zero, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [vonMangoldt_apply_pow (by have := mem_range.mp hj; omega), vonMangoldt_apply_prime hp]

/-- For an admissible integer, the convolution retains all prime-power terms at split
and ramified primes and half at inert primes. -/
private lemma log_le_logCount (n : ℕ) : good n * Real.log n ≤ 2 * logCount n := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp [logCount]
  · intro p k hp
    have hlog := Real.log_natCast_nonneg p
    rw [Nat.cast_pow, Real.log_pow, logCount_pow hp]
    simp_rw [indicator_pow goodStep hp]
    by_cases h : p % 4 = 3
    · simp only [goodStep, h, if_true]
      by_cases hk : 2 ∣ k
      · obtain ⟨a, rfl⟩ := hk
        have count (a : ℕ) :
            (∑ j ∈ range (2 * a), if 2 ∣ j then (1 : ℝ) else 0) = a := by
          induction a with
          | zero => simp
          | succ a ih =>
            rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih]
            norm_num [show ¬ 2 ∣ 2 * a + 1 by omega]
        rw [if_pos (dvd_mul_right 2 a), count]
        push_cast
        nlinarith
      · rw [if_neg hk, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (sum_nonneg fun j _ => by split <;> norm_num) hlog)
    · simp [goodStep, h]
      nlinarith [mul_nonneg (Nat.cast_nonneg k) hlog]
  · intro a b ha hb hc ia ib
    rw [(indicator_mult _).map_mul_of_coprime hc, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), logCount_mul hc]
    nlinarith [mul_le_mul_of_nonneg_right ia (indicator_nonneg goodStep b),
      mul_le_mul_of_nonneg_right ib (indicator_nonneg goodStep a)]

private lemma logCount_sum_le (N : ℕ) :
    (∑ n ∈ Ioc 0 N, logCount n) ≤
      (Real.log 4 + 4) * (N : ℝ) * reciprocal good N := by
  simp only [logCount, reciprocal, mul_sum]
  simp_rw [← Nat.sum_divisorsAntidiagonal' (fun a b => good a * Λ b)]
  rw [sum_convolution_cutoff (fun a b => good a * Λ b)]
  refine sum_le_sum fun n _ => ?_
  rw [← mul_sum, show (∑ b ∈ Ioc 0 (N / n), Λ b) = Chebyshev.psi (↑(N / n : ℕ)) by
    simp [Chebyshev.psi]]
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (N / n))
  have hle : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
  have hgood := indicator_nonneg goodStep n
  calc
    _ ≤ good n * ((Real.log 4 + 4) * ↑(N / n : ℕ)) := mul_le_mul_of_nonneg_left h hgood
    _ ≤ good n * ((Real.log 4 + 4) * ((N : ℝ) / n)) := by gcongr
    _ = _ := by ring

private def sums (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter (Allowed goodStep)

private lemma allowed_good {n : ℕ} (hn : ∃ a b : ℕ, n = a ^ 2 + b ^ 2) :
    Allowed goodStep n := by
  intro p
  by_cases h : p % 4 = 3
  · by_cases hp : p ∈ n.primeFactors
    · simpa [goodStep, h, Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp),
        ← even_iff_two_dvd] using Nat.eq_sq_add_sq_iff.mp hn p hp h
    · simp [Finsupp.notMem_support_iff.mp (show p ∉ n.factorization.support from hp)]
  · simp [goodStep, h]

/-- The terms beyond the square-root cutoff each contribute at least half of log N. -/
private lemma count_le (S : Finset ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hS : S ⊆ Ioc 0 N) :
    (S.card : ℝ) * (Real.log N).sqrt ≤ N +
      2 * (∑ m ∈ S, Real.log m) / (Real.log N).sqrt := by
  let A := S.filter fun m => m ≤ N.sqrt
  let B := S.filter fun m => ¬ m ≤ N.sqrt
  have hab : A.card + B.card = S.card := card_filter_add_card_filter_not _
  have ha : A.card ≤ N.sqrt := by
    rw [← Nat.sub_zero N.sqrt, ← Nat.card_Ioc]
    apply card_le_card
    intro a hs
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hS hs1)).1, hs2⟩
  have hlog := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (by omega : 1 < N))
  have hsqrt := Real.sqrt_pos.2 hlog
  have ha' : (A.card : ℝ) * (Real.log N).sqrt ≤ N := calc
    _ ≤ Real.sqrt N * Real.sqrt N := by
      refine mul_le_mul ((show (A.card : ℝ) ≤ N.sqrt by exact_mod_cast ha).trans
        Real.nat_sqrt_le_real_sqrt) (Real.sqrt_le_sqrt (Real.log_le_self (by positivity)))
        (by positivity) (by positivity)
    _ = _ := Real.mul_self_sqrt (by positivity)
  have hb : (B.card : ℝ) * Real.log N ≤ 2 * ∑ m ∈ S, Real.log m := calc
    _ = ∑ m ∈ B, Real.log N := by simp
    _ ≤ ∑ m ∈ B, 2 * Real.log m := by
      refine sum_le_sum fun m hm => ?_
      have hlt := Nat.sqrt_lt.mp (lt_of_not_ge (mem_filter.mp hm).2)
      simpa [Real.log_pow, mul_comm] using
        Real.log_le_log (by positivity : 0 < (N : ℝ))
          (show (N : ℝ) ≤ (m : ℝ) ^ 2 by exact_mod_cast (by simpa [sq] using hlt.le))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) fun m _ _ => Real.log_natCast_nonneg m) (by norm_num)
  rw [← hab, Nat.cast_add, add_mul]
  rw [← Real.sq_sqrt hlog.le, pow_two, ← mul_assoc] at hb
  exact add_le_add ha' ((le_div_iff₀ hsqrt).2 hb)

private lemma sums_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N ≥ 3, ((sums N).card : ℝ) ≤ C * N / (Real.log N).sqrt := by
  obtain ⟨C, hC, hrec⟩ := good_reciprocal_bound
  let D := Real.log 4 + 4
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨1 + 4 * D * C, by positivity, fun N hN => ?_⟩
  have hN' : (0:ℝ) ≤ N := by positivity
  have hsqrt := Real.sqrt_pos.2 (Real.log_pos (show (1:ℝ) < N by exact_mod_cast (by omega : 1 < N)))
  have hW : (∑ m ∈ sums N, Real.log m) ≤ 2 * (D * N * (C * (Real.log N).sqrt)) := calc
    _ = ∑ m ∈ Ioc 0 N, good m * Real.log m := (sum_indicator _ _ _).symm
    _ ≤ 2 * ∑ m ∈ Ioc 0 N, logCount m := by rw [mul_sum]; exact sum_le_sum fun m _ => log_le_logCount m
    _ ≤ 2 * (D * N * reciprocal good N) :=
      mul_le_mul_of_nonneg_left (logCount_sum_le N) (by norm_num)
    _ ≤ 2 * (D * N * (C * (Real.log N).sqrt)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrec N hN) (mul_nonneg hD hN'))
        (by norm_num)
  rw [le_div_iff₀ hsqrt]
  have hcount := count_le (sums N) (by omega : 2 ≤ N) (filter_subset _ _)
  refine hcount.trans ?_
  have hw := (div_le_iff₀ hsqrt).2
    (show 2 * (∑ m ∈ sums N, Real.log m) ≤
       (4 * D * C * (N:ℝ)) * (Real.log N).sqrt by linarith only [hW])
  linarith only [hw]

private lemma nat_dist_cast_abs (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private lemma grid_le (n : ℕ) (hn : 1 ≤ n) :
    Erdos604.pinnedDistinctDistances n ≤ (sums (8 * n)).card := by
  classical
  let m := n.sqrt + 1
  let pt (i : Fin m × Fin m) : ℝ² := !₂[(i.1.val : ℝ), (i.2.val : ℝ)]
  have hinj : Function.Injective pt := by
    intro i j h
    have h0 := congrArg (fun v : ℝ² => v 0) h
    have h1 := congrArg (fun v : ℝ² => v 1) h
    apply Prod.ext <;> apply Fin.ext
    · exact_mod_cast (show (i.1.val : ℝ) = j.1.val by simpa [pt] using h0)
    · exact_mod_cast (show (i.2.val : ℝ) = j.2.val by simpa [pt] using h1)
  let grid := Finset.univ.image pt
  have hcard : grid.card = m * m := by simp [grid, card_image_of_injective _ hinj]
  have hside : n ≤ m * m := (Nat.lt_succ_sqrt n).le
  obtain ⟨A, hA, hAn⟩ := exists_subset_card_eq (hcard ▸ hside)
  have hdist (i j : Fin m × Fin m) :
      dist (pt i) (pt j) = Real.sqrt ((Nat.dist i.1.val j.1.val ^ 2 + Nat.dist i.2.val j.2.val ^ 2 : ℕ) : ℝ) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [pt, Real.dist_eq, nat_dist_cast_abs]
  have hbox : 2 * m ^ 2 ≤ 8 * n := calc
    2 * m ^ 2 ≤ 2 * (2 * n.sqrt) ^ 2 := by
      have hp : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa)
      gcongr
      dsimp [m]
      omega
    _ = 8 * n.sqrt ^ 2 := by ring
    _ ≤ 8 * n := Nat.mul_le_mul_left _ (Nat.sqrt_le' n)
  apply (Nat.sInf_le (s := {v | ∃ A : Finset ℝ², A.card = n ∧ A.sup (distinctDistancesFrom A) = v})
    ⟨A, hAn, rfl⟩).trans
  apply Finset.sup_le
  intro q hq
  obtain ⟨j, _, rfl⟩ := mem_image.mp (hA hq)
  unfold distinctDistancesFrom
  refine (card_le_card (t := (sums (8 * n)).image fun t : ℕ => Real.sqrt (t:ℝ)) ?_).trans card_image_le
  rintro d hd
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
  have hpA : p ∈ A := @mem_of_mem_erase _ (fun _ _ => Classical.propDecidable _) _ _ _ hp
  have hne : p ≠ pt j := @ne_of_mem_erase _ (fun _ _ => Classical.propDecidable _) _ _ _ hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp (hA hpA)
  let u := Nat.dist i.1.val j.1.val
  let v := Nat.dist i.2.val j.2.val
  have hcoord (x y : Fin m) : Nat.dist x.val y.val ≤ m := by
    have := x.isLt
    have := y.isLt
    unfold Nat.dist
    omega
  have hu : u ≤ m := hcoord _ _
  have hv : v ≤ m := hcoord _ _
  refine mem_image.mpr ⟨u ^ 2 + v ^ 2, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩,
    allowed_good ⟨u, v, rfl⟩⟩, (hdist i j).symm⟩
  · by_contra! hz
    have hd0 := hdist i j
    change dist (pt i) (pt j) = Real.sqrt ((u ^ 2 + v ^ 2 : ℕ) : ℝ) at hd0
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, Real.sqrt_zero] at hd0
    exact hne (dist_eq_zero.mp hd0)
  · exact (show u ^ 2 + v ^ 2 ≤ 2 * m ^ 2 by
      nlinarith [Nat.pow_le_pow_left hu 2, Nat.pow_le_pow_left hv 2]).trans hbox

end
end Erdos604Grid

open Erdos604Grid Filter in
theorem OMA.solution : type_of% @Erdos604.erdos_604.variants.grid_upper_bound := by
  obtain ⟨C, hC, hc⟩ := sums_bound
  refine Asymptotics.IsBigO.of_bound (8 * C) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hlog : 0 < (Real.log n).sqrt :=
    Real.sqrt_pos.2 (Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (by omega : 1 < n)))
  calc
    _ ≤ ((sums (8 * n)).card : ℝ) := by exact_mod_cast grid_le n (by omega)
    _ ≤ C * (↑(8 * n : ℕ) : ℝ) / (Real.log (↑(8 * n : ℕ))).sqrt := hc _ (by omega)
    _ ≤ _ := by
      push_cast
      rw [← mul_div_assoc, show C * (8 * (n : ℝ)) = 8 * C * n by ring]
      gcongr
      nlinarith
