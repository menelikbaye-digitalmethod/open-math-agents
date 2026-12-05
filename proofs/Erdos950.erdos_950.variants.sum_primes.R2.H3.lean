import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded third absolute moment for reciprocal prime gaps. -/

/- SieveWeights -/

section S585Part_SieveWeights

noncomputable section S585_SieveWeights

open Finset Nat ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

namespace S585

def sieveG (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0

lemma sieveG_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) : 0 < sieveG s z := by
  classical
  unfold sieveG
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · rfl
  · refine ⟨1, Nat.one_mem_divisors.mpr s.prodPrimes_ne_zero, ?_⟩
    rw [if_pos hz]
    exact s.selbergTerms_pos (one_dvd _)

def sieveTail (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ e ∈ s.prodPrimes.divisors, if d ∣ e ∧ e ≤ z then s.selbergTerms e else 0

def sieveLambda (s : BoundingSieve) (z d : ℕ) : ℝ :=
  (s.nu d)⁻¹ * (μ d : ℝ) * (sieveG s z)⁻¹ * sieveTail s z d

lemma sieveTail_nonneg (s : BoundingSieve) (z d : ℕ) : 0 ≤ sieveTail s z d := by
  classical
  apply Finset.sum_nonneg
  intro e he
  split_ifs
  · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors he)).le
  · rfl

lemma sieveTail_le (s : BoundingSieve) (z d : ℕ) : sieveTail s z d ≤ sieveG s z := by
  classical
  apply Finset.sum_le_sum
  intro e he
  split_ifs with h h'
  · rfl
  · exact False.elim (h' h.2)
  · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors he)).le
  · rfl

lemma sieveLambda_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    sieveLambda s z 1 = 1 := by
  classical
  have he : sieveTail s z 1 = sieveG s z := by simp [sieveTail, sieveG]
  simp [sieveLambda, s.nu_mult.1, he,
    (sieveG_pos s hz).ne']

lemma sieveLambda_eq_zero_of_not_dvd (s : BoundingSieve) (z d : ℕ)
    (hd : ¬ d ∣ s.prodPrimes) : sieveLambda s z d = 0 := by
  classical
  have he : sieveTail s z d = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    exact if_neg (fun h => hd (h.1.trans (Nat.dvd_of_mem_divisors he)))
  simp [sieveLambda, he]

lemma sieveLambda_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ}
    (hd : z < d) : sieveLambda s z d = 0 := by
  classical
  have he : sieveTail s z d = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    apply if_neg
    intro h
    have := Nat.le_of_dvd (Nat.pos_of_mem_divisors he) h.1
    omega
  simp [sieveLambda, he]

lemma nu_mul_sieveLambda (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    s.nu d * sieveLambda s z d = (μ d : ℝ) * (sieveG s z)⁻¹ * sieveTail s z d := by
  unfold sieveLambda
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (s.nu_ne_zero hd), one_mul]

lemma moebius_upper_divisor_sum (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) =
      if l = m then (μ l : ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f := fun x y => μ x • if l = y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul,
        ← isMultiplicative_moebius.map_mul_of_coprime, hmul]
      apply coprime_of_squarefree_mul
      rw [hmul]
      exact hm
    · intro d _ hdl
      rw [if_neg hdl.symm, smul_zero]
    · intro h
      exact False.elim (h (Nat.mem_divisors.mpr ⟨hl, hm_pos.ne'⟩))
  · rw [if_neg hl, sum_eq_zero]
    intro d hd
    rw [if_neg, smul_zero]
    intro h
    subst d
    exact hl (Nat.dvd_of_mem_divisors hd)

lemma moebius_interval_sum {P : ℕ} (hP : Squarefree P) (l m : ℕ)
    (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  have h : (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0) =
      if l = m then (μ l : ℤ) else 0 := by
    rw [← moebius_upper_divisor_sum l m (Squarefree.squarefree_of_dvd hm hP)]
    rw [← Nat.divisors_filter_dvd_of_dvd hP.ne_zero hm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    split_ifs <;> aesop
  exact_mod_cast h

lemma sieveLambda_diagonal (s : BoundingSieve) (z : ℕ) {l : ℕ}
    (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * sieveLambda s z d else 0) =
      if l ≤ z then s.selbergTerms l * (μ l : ℝ) * (sieveG s z)⁻¹ else 0 := by
  classical
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ k ∈ s.prodPrimes.divisors,
        if l ∣ d ∧ d ∣ k ∧ k ≤ z then
          s.selbergTerms k * (sieveG s z)⁻¹ * (μ d : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [nu_mul_sieveLambda s z (Nat.dvd_of_mem_divisors hd)]
      unfold sieveTail
      rw [Finset.mul_sum, Finset.ite_sum_zero]
      apply Finset.sum_congr rfl
      intro k hk
      split_ifs <;> ring_nf <;> aesop
    _ = ∑ k ∈ s.prodPrimes.divisors, if k ≤ z then
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) *
          s.selbergTerms k * (sieveG s z)⁻¹ else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul, Finset.sum_mul, Finset.ite_sum_zero]
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs <;> ring_nf <;> aesop
    _ = _ := by
      rw [Finset.sum_eq_single l]
      · rw [moebius_interval_sum s.prodPrimes_squarefree l l
          (Nat.dvd_of_mem_divisors hl)]
        simp [mul_comm]
      · intro k hk hkl
        rw [moebius_interval_sum s.prodPrimes_squarefree l k
          (Nat.dvd_of_mem_divisors hk)]
        simp [Ne.symm hkl]
      · exact fun h => False.elim (h hl)

lemma sieveLambda_main (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (sieveLambda s z)) = (sieveG s z)⁻¹ := by
  classical
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc
    _ = ∑ l ∈ s.prodPrimes.divisors,
        (if l ≤ z then s.selbergTerms l else 0) * (sieveG s z)⁻¹ ^ 2 := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [sieveLambda_diagonal s z hl]
      have hg := (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).ne'
      have hm : (μ l : ℝ) ^ 2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hl)
      split_ifs
      · rw [mul_pow, mul_pow, hm, mul_one]
        field_simp
      · simp
    _ = sieveG s z * (sieveG s z)⁻¹ ^ 2 := by rw [← Finset.sum_mul]; rfl
    _ = _ := by field_simp [(sieveG_pos s hz).ne']

lemma abs_sieveLambda_le_nu_inv (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z)
    (hd : d ∣ s.prodPrimes) : |sieveLambda s z d| ≤ (s.nu d)⁻¹ := by
  have hnu := s.nu_pos_of_dvd_prodPrimes hd
  have hg := sieveG_pos s hz
  have hm : |(μ d : ℝ)| = 1 := by
    exact_mod_cast abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hd)
  unfold sieveLambda
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnu), hm, mul_one,
    abs_of_pos (inv_pos.mpr hg), abs_of_nonneg (sieveTail_nonneg s z d)]
  calc
    _ ≤ (s.nu d)⁻¹ * (sieveG s z)⁻¹ * sieveG s z :=
      mul_le_mul_of_nonneg_left (sieveTail_le s z d)
        (mul_nonneg (inv_nonneg.mpr hnu.le) (inv_nonneg.mpr hg.le))
    _ = _ := by rw [mul_assoc, inv_mul_cancel₀ hg.ne', mul_one]

lemma abs_sieveLambda_le_self (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z)
    (hnu : ∀ d, d ∣ s.prodPrimes → (1 : ℝ) / (d : ℝ) ≤ s.nu d)
    (hd : d ∣ s.prodPrimes) : |sieveLambda s z d| ≤ (d : ℝ) := by
  have hdpos : 0 < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero)
  refine (abs_sieveLambda_le_nu_inv s hz hd).trans ?_
  rw [inv_le_iff_one_le_mul₀ (s.nu_pos_of_dvd_prodPrimes hd)]
  have h := (div_le_iff₀ hdpos).mp (hnu d hd)
  nlinarith

lemma divisor_triple_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
    (∑ d ∈ n.divisors, ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors,
      if d = Nat.lcm d1 d2 then f d1 d2 d else 0) := by
  congr! 1 with d hd
  rw [mem_divisors] at hd
  suffices ∀ d1 d2, (d1 ∣ d ∧ d2 ∣ d ∧ d = d1.lcm d2) = (d = d1.lcm d2) by
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, this]
  simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]

lemma errSum_lambdaSquared_le (s : BoundingSieve) (w : ℕ → ℝ) :
    s.errSum (BoundingSieve.lambdaSquared w) ≤
      ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
        |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)| := by
  classical
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
        if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 := by
      unfold BoundingSieve.errSum BoundingSieve.lambdaSquared
      apply Finset.sum_le_sum
      intro d hd
      have habs :
          |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
              if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| ≤
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
              |if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro d1 hd1
        exact Finset.abs_sum_le_sum_abs _ _
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right habs (abs_nonneg (s.rem d))
        _ = _ := by
          simp_rw [Finset.sum_mul, abs_ite, abs_mul, abs_zero, ite_mul, zero_mul]
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ s.prodPrimes.divisors,
        ∑ d2 ∈ s.prodPrimes.divisors,
          if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 :=
      divisor_triple_sum _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d1 hd1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d2 hd2
      have h : Nat.lcm d1 d2 ∣ s.prodPrimes :=
        Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_of_mem_divisors hd1, Nat.dvd_of_mem_divisors hd2⟩
      rw [Finset.sum_ite_eq_of_mem' _ _ _ (Nat.mem_divisors.mpr ⟨h, s.prodPrimes_ne_zero⟩)]

lemma sieveLambda_error (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hnu : ∀ d, d ∣ s.prodPrimes → (1 : ℝ) / (d : ℝ) ≤ s.nu d)
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d : ℝ)) :
    s.errSum (BoundingSieve.lambdaSquared (sieveLambda s z)) ≤ (z : ℝ) ^ 6 := by
  classical
  let D := s.prodPrimes.divisors.filter (fun d => d ≤ z)
  have hD : D.card ≤ z := by
    calc
      D.card ≤ (Finset.Icc 1 z).card := by
        apply Finset.card_le_card
        intro d hd
        obtain ⟨hd, hdz⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hdz⟩
      _ = z := by simp
  have hDc : (D.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hD
  calc
    _ ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
        |sieveLambda s z d1| * |sieveLambda s z d2| * |s.rem (Nat.lcm d1 d2)| :=
      errSum_lambdaSquared_le s _
    _ ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
        if d1 ≤ z ∧ d2 ≤ z then (z : ℝ) ^ 4 else 0 := by
      apply Finset.sum_le_sum
      intro d1 hd1
      apply Finset.sum_le_sum
      intro d2 hd2
      by_cases h1 : d1 ≤ z
      · by_cases h2 : d2 ≤ z
        · rw [if_pos ⟨h1, h2⟩]
          have hc1 : (d1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
          have hc2 : (d2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h2
          have hl1 := (abs_sieveLambda_le_self s hz hnu
            (Nat.dvd_of_mem_divisors hd1)).trans hc1
          have hl2 := (abs_sieveLambda_le_self s hz hnu
            (Nat.dvd_of_mem_divisors hd2)).trans hc2
          have hprod : |sieveLambda s z d1| * |sieveLambda s z d2| ≤ (z : ℝ) ^ 2 := by
            simpa only [pow_two] using mul_le_mul hl1 hl2
              (abs_nonneg (sieveLambda s z d2)) (Nat.cast_nonneg z)
          have hlcm : Nat.lcm d1 d2 ≤ d1 * d2 := by
            apply Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors hd1)
              (Nat.pos_of_mem_divisors hd2))
            exact Nat.lcm_dvd_iff.mpr ⟨⟨d2, rfl⟩, ⟨d1, Nat.mul_comm _ _⟩⟩
          have hlcmc : (Nat.lcm d1 d2 : ℝ) ≤ (d1 : ℝ) * (d2 : ℝ) := by
            exact_mod_cast hlcm
          have hr : |s.rem (Nat.lcm d1 d2)| ≤ (z : ℝ) ^ 2 := by
            calc
              _ ≤ (Nat.lcm d1 d2 : ℝ) := hrem _
                (Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_of_mem_divisors hd1,
                  Nat.dvd_of_mem_divisors hd2⟩)
              _ ≤ (d1 : ℝ) * (d2 : ℝ) := hlcmc
              _ ≤ (z : ℝ) ^ 2 := by
                simpa only [pow_two] using mul_le_mul hc1 hc2
                  (Nat.cast_nonneg d2) (Nat.cast_nonneg z)
          calc
            _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := mul_le_mul hprod hr
              (abs_nonneg _) (sq_nonneg _)
            _ = _ := by ring
        · rw [sieveLambda_eq_zero_of_lt s (Nat.lt_of_not_ge h2)]
          simp [h2]
      · rw [sieveLambda_eq_zero_of_lt s (Nat.lt_of_not_ge h1)]
        simp [h1]
    _ = (D.card : ℝ) ^ 2 * (z : ℝ) ^ 4 := by
      simp only [ite_and, ← Finset.ite_sum_zero, ← Finset.sum_filter]
      simp [D, pow_two, mul_assoc]
    _ ≤ (z : ℝ) ^ 6 := by
      have hsq : (D.card : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hDc 2
      calc
        _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg (Nat.cast_nonneg z) _)
        _ = _ := by ring

theorem weak_selberg_bound (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z)
    (hnu : ∀ d, d ∣ s.prodPrimes → (1 : ℝ) / (d : ℝ) ≤ s.nu d)
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d : ℝ)) :
    s.siftedSum ≤ s.totalMass / sieveG s z + (z : ℝ) ^ 6 := by
  have hs := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (sieveLambda s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (sieveLambda_one s hz))
  rw [sieveLambda_main s hz] at hs
  exact hs.trans (by
    simpa only [div_eq_mul_inv] using
      add_le_add (le_refl (s.totalMass * (sieveG s z)⁻¹)) (sieveLambda_error s hz hnu hrem))

end S585

end S585_SieveWeights

end S585Part_SieveWeights

/- PrimeLog -/

section S585Part_PrimeLog

noncomputable section
open Finset
open scoped BigOperators
namespace S585

lemma div_le_factorization_factorial {N p : ℕ} (hp : p.Prime) :
    N / p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
  simpa using Finset.single_le_sum (fun i (_ : i ∈ Finset.Ico 1 (Nat.log p N + 2)) =>
    Nat.zero_le (N / p ^ i)) (show 1 ∈ Finset.Ico 1 (Nat.log p N + 2) by simp)

lemma nat_le_twice_mul_div {N p : ℕ} (hp : 0 < p) (hpN : p ≤ N) :
    N ≤ 2 * p * (N / p) := by
  have hdiv : 1 ≤ N / p := Nat.one_le_div_iff hp |>.mpr hpN
  have hmod := Nat.mod_lt N hp
  have heq := Nat.mod_add_div N p
  nlinarith

lemma prime_log_sum_factorial_le (N : ℕ) :
    (∑ p ∈ Nat.primesLE N,
      (N.factorial.factorization p : ℝ) * Real.log p) ≤ Real.log N.factorial := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpN, hp⟩ := Nat.mem_primesLE.mp hp
    exact Finsupp.mem_support_iff.mpr
      (hp.factorization_pos_of_dvd (Nat.factorial_ne_zero N)
        (Nat.dvd_factorial hp.pos hpN)).ne'
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

lemma log_factorial_le (N : ℕ) (hN : 1 ≤ N) :
    Real.log N.factorial ≤ (N : ℝ) * Real.log N := by
  have h := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
    (show (N.factorial : ℝ) ≤ (N : ℝ)^N by exact_mod_cast Nat.factorial_le_pow N)
  simpa only [Real.log_pow] using h

lemma prime_log_reciprocal_sum_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ)) ≤ 2 * Real.log N := by
  have hNp : (0 : ℝ) < N := by positivity
  have hterm : ∀ p ∈ Nat.primesLE N,
      (N : ℝ) * (Real.log p / (p : ℝ)) ≤
        2 * (N.factorial.factorization p : ℝ) * Real.log p := by
    intro p hp
    obtain ⟨hpN, hp⟩ := Nat.mem_primesLE.mp hp
    have hpc : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hn : (N : ℝ) ≤ 2 * (p : ℝ) * (N / p : ℕ) := by
      exact_mod_cast nat_le_twice_mul_div hp.pos hpN
    have hf : ((N / p : ℕ) : ℝ) ≤ (N.factorial.factorization p : ℝ) := by
      exact_mod_cast div_le_factorization_factorial hp
    have hl : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hnf : (N : ℝ) ≤ 2 * (p : ℝ) * (N.factorial.factorization p : ℝ) :=
      hn.trans (mul_le_mul_of_nonneg_left hf (by positivity))
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hpc).mpr
    nlinarith [mul_le_mul_of_nonneg_right hnf hl]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hfactor : (∑ p ∈ Nat.primesLE N,
      2 * (N.factorial.factorization p : ℝ) * Real.log p) =
      2 * ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log p := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hfactor] at hsum
  have hlog := (prime_log_sum_factorial_le N).trans (log_factorial_le N hN)
  nlinarith

end S585
end

end S585Part_PrimeLog

/- EulerHarmonic -/

section S585Part_EulerHarmonic

noncomputable section
open Finset
open scoped BigOperators

namespace S585

def reciprocalNatHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [Nat.cast_mul, mul_comm]

lemma harmonic_le_reciprocal_euler (N : ℕ) :
    (harmonic N : ℝ) ≤ ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  have hs := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := reciprocalNatHom) (fun {p} hp => by
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (inv_lt_one₀ (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt))
    (N + 1)
  let f : {n // n ∈ Icc 1 N} → (N + 1).smoothNumbers := fun n =>
    ⟨n.1, Nat.mem_smoothNumbers_of_lt (by have := (mem_Icc.mp n.2).1; omega)
      (by have := (mem_Icc.mp n.2).2; omega)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun x : (N + 1).smoothNumbers => x.val) hab
  have hsum := sum_le_hasSum ((Icc 1 N).attach.image f)
    (fun i _ => show 0 ≤ reciprocalNatHom i.1 by dsimp [reciprocalNatHom]; positivity) hs.2
  have heq : (∑ i ∈ (Icc 1 N).attach.image f, reciprocalNatHom i.1) =
      ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ := by
    rw [sum_image (fun a _ b _ h => hf h)]
    change (∑ n ∈ (Icc 1 N).attach, (n.val : ℝ)⁻¹) = _
    exact Finset.sum_attach (Icc 1 N) (fun n : ℕ => (n : ℝ)⁻¹)
  rw [heq] at hsum
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.primesLE, reciprocalNatHom, MonoidHom.coe_mk, OneHom.coe_mk] using hsum

end S585
end

end S585Part_EulerHarmonic

/- TupleDefs -/

section S585Part_TupleDefs

noncomputable section

open Finset
open scoped BigOperators

namespace S585

/-- The product of the positive differences between distinct offsets. -/
def tupleDiscriminant (H : Finset ℕ) : ℕ :=
  ∏ t ∈ (H ×ˢ H).filter (fun t => t.1 < t.2), (t.2 - t.1)

lemma tupleDiscriminant_pos (H : Finset ℕ) : 0 < tupleDiscriminant H := by
  apply Finset.prod_pos
  intro t ht
  exact Nat.sub_pos_of_lt (mem_filter.mp ht).2

lemma tupleDiscriminant_ne_zero (H : Finset ℕ) : tupleDiscriminant H ≠ 0 :=
  (tupleDiscriminant_pos H).ne'

lemma difference_dvd_tupleDiscriminant {H : Finset ℕ} {a b : ℕ}
    (ha : a ∈ H) (hb : b ∈ H) (hab : a < b) : b - a ∣ tupleDiscriminant H := by
  apply Finset.dvd_prod_of_mem (fun t : ℕ × ℕ => t.2 - t.1) (a := (a, b))
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩

def tupleBadMod (H : Finset ℕ) : ℕ := H.card.factorial * tupleDiscriminant H

lemma tupleBadMod_pos (H : Finset ℕ) : 0 < tupleBadMod H :=
  Nat.mul_pos H.card.factorial_pos (tupleDiscriminant_pos H)

def tuplePrimeSet (H : Finset ℕ) (R : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun p => p.Prime ∧ H.card < p ∧ ¬ p ∣ tupleDiscriminant H)

def tuplePrimes (H : Finset ℕ) (R : ℕ) : ℕ := ∏ p ∈ tuplePrimeSet H R, p

lemma mem_tuplePrimeSet {H : Finset ℕ} {R p : ℕ} :
    p ∈ tuplePrimeSet H R ↔
      p.Prime ∧ p ≤ R ∧ H.card < p ∧ ¬ p ∣ tupleDiscriminant H := by
  simp only [tuplePrimeSet, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, hpR⟩, hp, hpr, hpD⟩
    exact ⟨hp, hpR, hpr, hpD⟩
  · rintro ⟨hp, hpR, hpr, hpD⟩
    exact ⟨⟨hp.one_le, hpR⟩, hp, hpr, hpD⟩

lemma tuplePrimes_squarefree (H : Finset ℕ) (R : ℕ) : Squarefree (tuplePrimes H R) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_tuplePrimeSet.mp hp).1
        (mem_tuplePrimeSet.mp hq).1).mpr hpq)
  · intro p hp
    exact (mem_tuplePrimeSet.mp hp).1.squarefree

lemma tuplePrimes_ne_zero (H : Finset ℕ) (R : ℕ) : tuplePrimes H R ≠ 0 :=
  (tuplePrimes_squarefree H R).ne_zero

lemma tuplePrimes_primeFactors (H : Finset ℕ) (R : ℕ) :
    (tuplePrimes H R).primeFactors = tuplePrimeSet H R := by
  exact Nat.primeFactors_prod (fun _ hp => (mem_tuplePrimeSet.mp hp).1)

lemma prime_dvd_tuplePrimes {H : Finset ℕ} {R p : ℕ} (hp : p.Prime) :
    p ∣ tuplePrimes H R ↔ p ∈ tuplePrimeSet H R := by
  rw [← tuplePrimes_primeFactors]
  simp only [Nat.mem_primeFactors_of_ne_zero (tuplePrimes_ne_zero H R), hp, true_and]

lemma squarefree_dvd_tuplePrimes {H : Finset ℕ} {R d : ℕ} (hd : Squarefree d)
    (hdR : d ≤ R) (hdB : Nat.Coprime d (tupleBadMod H)) : d ∣ tuplePrimes H R := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hpB : ¬ p ∣ tupleBadMod H :=
    hpp.coprime_iff_not_dvd.mp (hdB.of_dvd_left hpd)
  apply mem_tuplePrimeSet.mpr
  refine ⟨hpp, (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hpd).trans hdR, ?_, ?_⟩
  · by_contra h
    have hpf : p ∣ H.card.factorial := Nat.dvd_factorial hpp.pos (by omega)
    exact hpB (dvd_mul_of_dvd_left hpf (tupleDiscriminant H))
  · intro hpD
    exact hpB (dvd_mul_of_dvd_right hpD H.card.factorial)

def tupleNu (r : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => (r : ℝ) / (p : ℝ))

lemma tupleNu_multiplicative (r : ℕ) : (tupleNu r).IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

lemma tupleNu_prime (r : ℕ) {p : ℕ} (hp : p.Prime) :
    tupleNu r p = (r : ℝ) / (p : ℝ) := by
  simp [tupleNu, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]

lemma tupleNu_squarefree (r : ℕ) {d : ℕ} (hd : Squarefree d) :
    tupleNu r d = (r : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
  rw [tupleNu, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero,
    Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hd]

lemma tupleNu_lower {H : Finset ℕ} (hH : H.Nonempty) {R d : ℕ}
    (hd : d ∣ tuplePrimes H R) : (1 : ℝ) / (d : ℝ) ≤ tupleNu H.card d := by
  have hsf := (tuplePrimes_squarefree H R).squarefree_of_dvd hd
  rw [tupleNu_squarefree H.card hsf]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  apply one_le_pow₀
  exact_mod_cast hH.card_pos

def tupleValue (H : Finset ℕ) (n : ℕ) : ℕ := ∏ h ∈ H, (n + 1 + h)

lemma tupleValue_pos (H : Finset ℕ) (n : ℕ) : 0 < tupleValue H n := by
  exact Finset.prod_pos fun h _ => by omega

lemma tupleValue_strictMono {H : Finset ℕ} (hH : H.Nonempty) :
    StrictMono (tupleValue H) := by
  intro m n hmn
  apply Finset.prod_lt_prod_of_nonempty
  · intro h _
    omega
  · intro h _
    omega
  · exact hH

def tupleSieve (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ) : BoundingSieve where
  support := (range (X + 1)).image (tupleValue H)
  prodPrimes := tuplePrimes H R
  prodPrimes_squarefree := tuplePrimes_squarefree H R
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := X + 1
  nu := tupleNu H.card
  nu_mult := tupleNu_multiplicative H.card
  nu_pos_of_prime := by
    intro p hp _
    rw [tupleNu_prime H.card hp]
    exact div_pos (by exact_mod_cast hH.card_pos) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hpd
    rw [tupleNu_prime H.card hp]
    apply (div_lt_one (by exact_mod_cast hp.pos)).mpr
    exact_mod_cast (mem_tuplePrimeSet.mp ((prime_dvd_tuplePrimes hp).mp hpd)).2.2.1

lemma tupleSieve_nu_lower (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ) {d : ℕ}
    (hd : d ∣ (tupleSieve H hH X R).prodPrimes) :
    (1 : ℝ) / (d : ℝ) ≤ (tupleSieve H hH X R).nu d :=
  tupleNu_lower hH hd

lemma tupleSieve_multSum (H : Finset ℕ) (hH : H.Nonempty) (X R d : ℕ) :
    (tupleSieve H hH X R).multSum d =
      (((range (X + 1)).filter (fun n => d ∣ tupleValue H n)).card : ℝ) := by
  simp only [BoundingSieve.multSum, tupleSieve]
  rw [sum_image]
  · simp
  · intro m _ n _ h
    exact (tupleValue_strictMono hH).injective h

def tupleCount (H : Finset ℕ) (X : ℕ) : ℕ :=
  ((range (X + 1)).filter (fun n => ∀ h ∈ H, (n + 1 + h).Prime)).card

end S585
end

end S585Part_TupleDefs

/- TupleSieve -/

section S585Part_TupleSieve

noncomputable section

open Finset
open scoped BigOperators

namespace S585

def tupleRoots (H : Finset ℕ) (d : ℕ) :=
  {x : ZMod d // (∏ h ∈ H, (x + 1 + (h : ZMod d))) = 0}

def tupleRootCount (H : Finset ℕ) (d : ℕ) : ℕ := Nat.card (tupleRoots H d)

def tupleRootsCRT (H : Finset ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    tupleRoots H (m * n) ≃ tupleRoots H m × tupleRoots H n where
  toFun x :=
    (⟨(ZMod.chineseRemainder hmn x.val).1, by
      have h := congrArg (fun t => (ZMod.chineseRemainder hmn t).1) x.property
      simpa only [map_prod, map_add, map_natCast, map_one, map_zero,
        Prod.fst_prod, Prod.fst_add, Prod.fst_natCast, Prod.fst_one, Prod.fst_zero] using h⟩,
     ⟨(ZMod.chineseRemainder hmn x.val).2, by
      have h := congrArg (fun t => (ZMod.chineseRemainder hmn t).2) x.property
      simpa only [map_prod, map_add, map_natCast, map_one, map_zero,
        Prod.snd_prod, Prod.snd_add, Prod.snd_natCast, Prod.snd_one, Prod.snd_zero] using h⟩)
  invFun x := ⟨(ZMod.chineseRemainder hmn).symm (x.1.val, x.2.val), by
    apply (ZMod.chineseRemainder hmn).injective
    simp only [map_prod, map_add, map_natCast, map_one, map_zero,
      RingEquiv.apply_symm_apply]
    apply Prod.ext
    · simpa only [Prod.fst_prod, Prod.fst_add, Prod.fst_natCast, Prod.fst_one,
        Prod.fst_zero] using x.1.property
    · simpa only [Prod.snd_prod, Prod.snd_add, Prod.snd_natCast, Prod.snd_one,
        Prod.snd_zero] using x.2.property⟩
  left_inv x := by
    apply Subtype.ext
    exact (ZMod.chineseRemainder hmn).symm_apply_apply x.val
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((ZMod.chineseRemainder hmn).apply_symm_apply
        (x.1.val, x.2.val))
    · apply Subtype.ext
      exact congrArg Prod.snd ((ZMod.chineseRemainder hmn).apply_symm_apply
        (x.1.val, x.2.val))

lemma tupleRootCount_mul (H : Finset ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    tupleRootCount H (m * n) = tupleRootCount H m * tupleRootCount H n := by
  exact (Nat.card_congr (tupleRootsCRT H hmn)).trans (Nat.card_prod _ _)

lemma tupleRootCount_one (H : Finset ℕ) : tupleRootCount H 1 = 1 := by
  have h : ∀ x : ZMod 1, (∏ h ∈ H, (x + 1 + (h : ZMod 1))) = 0 :=
    fun _ => Subsingleton.elim _ _
  unfold tupleRootCount tupleRoots
  simp only [h, Nat.card_eq_fintype_card, Fintype.card_subtype_true, ZMod.card]

lemma tupleCast_inj {H : Finset ℕ} {p a b : ℕ}
    (hpD : ¬ p ∣ tupleDiscriminant H) (ha : a ∈ H) (hb : b ∈ H)
    (he : (a : ZMod p) = (b : ZMod p)) : a = b := by
  by_contra hab
  rcases lt_or_gt_of_ne hab with hab | hba
  · have hz : ((b - a : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hab.le, he, sub_self]
    exact hpD (((ZMod.natCast_eq_zero_iff (b - a) p).mp hz).trans
      (difference_dvd_tupleDiscriminant ha hb hab))
  · have hz : ((a - b : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hba.le, he, sub_self]
    exact hpD (((ZMod.natCast_eq_zero_iff (a - b) p).mp hz).trans
      (difference_dvd_tupleDiscriminant hb ha hba))

lemma tupleRootCount_prime (H : Finset ℕ) {p : ℕ}
    (hp : p.Prime) (hpD : ¬ p ∣ tupleDiscriminant H) :
    tupleRootCount H p = H.card := by
  let : Fact p.Prime := ⟨hp⟩
  have hlinear (x : ZMod p) (h : ℕ) :
      x + 1 + (h : ZMod p) = 0 ↔ x = -(1 + (h : ZMod p)) := by
    rw [add_assoc, add_eq_zero_iff_eq_neg]
  have hfilter : (univ.filter (fun x : ZMod p =>
      (∏ h ∈ H, (x + 1 + (h : ZMod p))) = 0)) =
      H.image (fun h : ℕ => -(1 + (h : ZMod p))) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Finset.prod_eq_zero_iff,
      hlinear, mem_image]
    constructor
    · rintro ⟨h, hh, hx⟩
      exact ⟨h, hh, hx.symm⟩
    · rintro ⟨h, hh, hx⟩
      exact ⟨h, hh, hx.symm⟩
  unfold tupleRootCount tupleRoots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilter]
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  apply tupleCast_inj hpD ha hb
  exact add_left_cancel (neg_injective he)

lemma tupleRootCount_prod (H : Finset ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ p ∣ tupleDiscriminant H) :
    tupleRootCount H (∏ p ∈ s, p) = H.card ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [tupleRootCount_one]
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hss : ∀ q ∈ s, q.Prime ∧ ¬ q ∣ tupleDiscriminant H :=
      fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      apply (Nat.coprime_primes hp.1 (hss q hq).1).mpr
      intro heq
      exact hps (heq ▸ hq)
    rw [prod_insert hps, tupleRootCount_mul H hcop, tupleRootCount_prime H hp.1 hp.2,
      ih hss, card_insert_of_notMem hps, pow_succ]
    ring

lemma tupleRootCount_of_dvd {H : Finset ℕ} {R d : ℕ}
    (hd : d ∣ tuplePrimes H R) : tupleRootCount H d = H.card ^ d.primeFactors.card := by
  have hsf := (tuplePrimes_squarefree H R).squarefree_of_dvd hd
  calc
    tupleRootCount H d = tupleRootCount H (∏ p ∈ d.primeFactors, p) := by
      rw [Nat.prod_primeFactors_of_squarefree hsf]
    _ = H.card ^ d.primeFactors.card := by
      apply tupleRootCount_prod
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hd
      exact ⟨hpp, (mem_tuplePrimeSet.mp ((prime_dvd_tuplePrimes hpp).mp hpP)).2.2.2⟩

lemma tupleRootCount_eq_count (H : Finset ℕ) (d : ℕ) (hd : d ≠ 0) :
    tupleRootCount H d = Nat.count (fun n => d ∣ tupleValue H n) d := by
  classical
  let : NeZero d := ⟨hd⟩
  unfold tupleRootCount tupleRoots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.count_eq_card_filter_range]
  symm
  apply Finset.card_bij (fun (n : ℕ) _ => (n : ZMod d))
  · intro n hn
    simp only [mem_filter, mem_univ, true_and]
    have h := (ZMod.natCast_eq_zero_iff (tupleValue H n) d).mpr (mem_filter.mp hn).2
    simpa only [tupleValue, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using h
  · intro m hm n hn heq
    have h := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hm).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hn).1)] using h
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr x.val_lt, ?_⟩
    apply (ZMod.natCast_eq_zero_iff (tupleValue H x.val) d).mp
    simpa only [tupleValue, Nat.cast_prod, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_zmod_val] using (mem_filter.mp hx).2

lemma tupleValue_periodic (H : Finset ℕ) (d q n : ℕ) :
    d ∣ tupleValue H (q * d + n) ↔ d ∣ tupleValue H n := by
  have h : q * d + n ≡ n [MOD d] := by simp [Nat.ModEq]
  have hval : tupleValue H (q * d + n) ≡ tupleValue H n [MOD d] :=
    Nat.ModEq.prod fun a _ => (h.add (Nat.ModEq.refl 1)).add (Nat.ModEq.refl a)
  exact hval.dvd_iff dvd_rfl

lemma tuple_count_blocks (H : Finset ℕ) (d q : ℕ) :
    Nat.count (fun n => d ∣ tupleValue H n) (q * d) =
      q * Nat.count (fun n => d ∣ tupleValue H n) d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.count_add]
    simp_rw [tupleValue_periodic]
    rw [ih]
    ring

lemma tuple_count_div_mod (H : Finset ℕ) (d N : ℕ) :
    Nat.count (fun n => d ∣ tupleValue H n) N =
      (N / d) * Nat.count (fun n => d ∣ tupleValue H n) d +
        Nat.count (fun n => d ∣ tupleValue H n) (N % d) := by
  conv_lhs => rw [← Nat.div_add_mod N d]
  rw [Nat.mul_comm d (N / d)]
  rw [Nat.count_add, tuple_count_blocks]
  simp_rw [tupleValue_periodic]

lemma tuple_count_remainder (H : Finset ℕ) (d N : ℕ) (hd : d ≠ 0) :
    |(Nat.count (fun n => d ∣ tupleValue H n) N : ℝ) -
      (tupleRootCount H d : ℝ) / (d : ℝ) * (N : ℝ)| ≤ (d : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hcount : (tupleRootCount H d : ℝ) ≤ d := by
    rw [tupleRootCount_eq_count H d hd]
    exact_mod_cast (Nat.count_le (p := fun n => d ∣ tupleValue H n) (n := d))
  have htail :
      (Nat.count (fun n => d ∣ tupleValue H n) (N % d) : ℝ) ≤ d := by
    exact_mod_cast (Nat.count_le (p := fun n => d ∣ tupleValue H n) (n := N % d)).trans
      (Nat.mod_lt N (Nat.pos_of_ne_zero hd)).le
  have hprod : (tupleRootCount H d : ℝ) / (d : ℝ) * (N % d : ℕ) ≤ d := by
    calc
      (tupleRootCount H d : ℝ) / (d : ℝ) * (N % d : ℕ) ≤ 1 * (N % d : ℕ) :=
        mul_le_mul_of_nonneg_right ((div_le_one hdpos).mpr hcount) (by positivity)
      _ ≤ d := by
        rw [one_mul]
        exact_mod_cast (Nat.mod_lt N (Nat.pos_of_ne_zero hd)).le
  have heq : (Nat.count (fun n => d ∣ tupleValue H n) N : ℝ) -
      (tupleRootCount H d : ℝ) / (d : ℝ) * (N : ℝ) =
      (Nat.count (fun n => d ∣ tupleValue H n) (N % d) : ℝ) -
        (tupleRootCount H d : ℝ) / (d : ℝ) * (N % d : ℕ) := by
    rw [tuple_count_div_mod, ← tupleRootCount_eq_count H d hd]
    push_cast
    have hN : (N : ℝ) = (N / d : ℕ) * (d : ℝ) + (N % d : ℕ) := by
      exact_mod_cast (by simpa only [Nat.mul_comm d] using (Nat.div_add_mod N d).symm :
        N = N / d * d + N % d)
    rw [hN]
    field_simp
    ring
  rw [heq]
  apply abs_le.mpr
  have hnonneg : (0 : ℝ) ≤ (tupleRootCount H d : ℝ) / (d : ℝ) * (N % d : ℕ) := by
    positivity
  have htailnonneg : (0 : ℝ) ≤
      (Nat.count (fun n => d ∣ tupleValue H n) (N % d) : ℝ) := by positivity
  constructor <;> linarith

lemma tupleSieve_rem_bound (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ) {d : ℕ}
    (hd : d ∣ (tupleSieve H hH X R).prodPrimes) :
    |(tupleSieve H hH X R).rem d| ≤ (d : ℝ) := by
  have hsf := (tuplePrimes_squarefree H R).squarefree_of_dvd hd
  rw [BoundingSieve.rem, tupleSieve_multSum, ← Nat.count_eq_card_filter_range]
  change |(Nat.count (fun n => d ∣ tupleValue H n) (X + 1) : ℝ) -
    tupleNu H.card d * ((X : ℝ) + 1)| ≤ d
  rw [tupleNu_squarefree H.card hsf, ← Nat.cast_pow, ← tupleRootCount_of_dvd hd]
  simpa only [Nat.cast_add, Nat.cast_one] using tuple_count_remainder H d (X + 1) hsf.ne_zero

lemma tupleSieve_siftedSum (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ) :
    (tupleSieve H hH X R).siftedSum =
      (((range (X + 1)).filter
        (fun n => Nat.Coprime (tuplePrimes H R) (tupleValue H n))).card : ℝ) := by
  change (∑ n ∈ (range (X + 1)).image (tupleValue H),
    if Nat.Coprime (tuplePrimes H R) n then (1 : ℝ) else 0) = _
  rw [sum_image]
  · simp
  · intro m _ n _ h
    exact (tupleValue_strictMono hH).injective h

lemma prime_tuple_coprime {H : Finset ℕ} {R n : ℕ}
    (hprime : ∀ h ∈ H, (n + 1 + h).Prime) (hRn : R ≤ n) :
    Nat.Coprime (tuplePrimes H R) (tupleValue H n) := by
  unfold tupleValue
  rw [Nat.coprime_prod_right_iff]
  intro h hh
  apply Nat.Coprime.symm
  apply (hprime h hh).coprime_iff_not_dvd.mpr
  intro hd
  have hm := (prime_dvd_tuplePrimes (hprime h hh)).mp hd
  have hle := (mem_tuplePrimeSet.mp hm).2.1
  omega

lemma tupleCount_le_sifted (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ) :
    (tupleCount H X : ℝ) ≤ (R : ℝ) + (tupleSieve H hH X R).siftedSum := by
  have hsub :
      (range (X + 1)).filter (fun n => ∀ h ∈ H, (n + 1 + h).Prime) ⊆
        (range R) ∪ ((range (X + 1)).filter
          (fun n => Nat.Coprime (tuplePrimes H R) (tupleValue H n))) := by
    intro n hn
    obtain ⟨hnX, hprime⟩ := mem_filter.mp hn
    by_cases hnR : n < R
    · exact mem_union_left _ (mem_range.mpr hnR)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨hnX, prime_tuple_coprime hprime (by omega)⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hbound : tupleCount H X ≤ R +
      (((range (X + 1)).filter
        (fun n => Nat.Coprime (tuplePrimes H R) (tupleValue H n))).card) := by
    simpa only [tupleCount, card_range] using hc
  rw [tupleSieve_siftedSum]
  exact_mod_cast hbound

lemma tupleSieve_selbergTerms_ge_nu (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ)
    {d : ℕ} (hd : d ∣ (tupleSieve H hH X R).prodPrimes) :
    (tupleSieve H hH X R).nu d ≤ (tupleSieve H hH X R).selbergTerms d := by
  let s := tupleSieve H hH X R
  change s.nu d ≤ s.selbergTerms d
  rw [s.selbergTerms_apply]
  apply le_mul_of_one_le_right (s.nu_pos_of_dvd_prodPrimes hd).le
  apply Finset.one_le_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  apply (one_le_inv₀ (sub_pos.mpr (s.nu_lt_one_of_prime p hpp hpd))).mpr
  linarith [s.nu_pos_of_prime p hpp hpd]

lemma tupleSieve_selbergTerms_formula (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ)
    {d : ℕ} (hd : d ∣ (tupleSieve H hH X R).prodPrimes) :
    (tupleSieve H hH X R).selbergTerms d =
      ∏ p ∈ d.primeFactors, (H.card : ℝ) / ((p : ℝ) - H.card) := by
  have hsf := (tuplePrimes_squarefree H R).squarefree_of_dvd hd
  rw [BoundingSieve.selbergTerms_apply]
  change tupleNu H.card d * (∏ p ∈ d.primeFactors, (1 - tupleNu H.card p)⁻¹) = _
  rw [tupleNu, ArithmeticFunction.prodPrimeFactors_apply hsf.ne_zero,
    ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hpr : (H.card : ℝ) < p := by
    exact_mod_cast (mem_tuplePrimeSet.mp ((prime_dvd_tuplePrimes hpp).mp hpd)).2.2.1
  change (H.card : ℝ) / p * (1 - tupleNu H.card p)⁻¹ = _
  rw [tupleNu_prime H.card hpp]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hpr0 : (p : ℝ) - H.card ≠ 0 := by linarith
  field_simp

/-- An upper bound for any nonempty finite family of positive prime shifts.
The only nonsifted prime configurations occur for the at most `R` values `n < R`. -/
theorem tupleCount_raw_bound (H : Finset ℕ) (hH : H.Nonempty)
    (X R : ℕ) (hR : 1 ≤ R) :
    (tupleCount H X : ℝ) ≤
      ((X : ℝ) + 1) / sieveG (tupleSieve H hH X R) R + (R : ℝ) ^ 6 + R := by
  have hs := weak_selberg_bound (tupleSieve H hH X R) R hR
    (fun _ hd => tupleSieve_nu_lower H hH X R hd)
    (fun _ hd => tupleSieve_rem_bound H hH X R hd)
  have hc := tupleCount_le_sifted H hH X R
  change (tupleSieve H hH X R).siftedSum ≤
    ((X : ℝ) + 1) / sieveG (tupleSieve H hH X R) R + (R : ℝ) ^ 6 at hs
  linarith

end S585
end

end S585Part_TupleSieve

/- WeightedGaps -/

section S585Part_WeightedGaps

open scoped BigOperators
open Finset

namespace S585

noncomputable def primePenalty (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 + 4 / (p : ℝ))

lemma one_le_primePenalty (n : ℕ) : 1 ≤ primePenalty n := by
  apply Finset.one_le_prod
  intro p hp
  have : 0 ≤ (4 : ℝ) / (p : ℝ) := by positivity
  linarith

lemma primePenalty_nonneg (n : ℕ) : 0 ≤ primePenalty n :=
  le_trans zero_le_one (one_le_primePenalty n)

lemma primePenalty_mul_le (a b : ℕ) :
    primePenalty (a * b) ≤ primePenalty a * primePenalty b := by
  by_cases ha : a = 0
  · simp [ha, primePenalty]
    exact one_le_primePenalty b
  by_cases hb : b = 0
  · simp [hb, primePenalty]
    exact one_le_primePenalty a
  rw [primePenalty, Nat.primeFactors_mul ha hb]
  have hI : (1 : ℝ) ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors,
      (1 + 4 / (p : ℝ)) := by
    apply Finset.one_le_prod
    intro p hp
    have : 0 ≤ (4 : ℝ) / (p : ℝ) := by positivity
    linarith
  have hU : (0 : ℝ) ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors,
      (1 + 4 / (p : ℝ)) := by positivity
  calc
    _ ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 + 4 / (p : ℝ))) *
        ∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 + 4 / (p : ℝ)) :=
      le_mul_of_one_le_right hU hI
    _ = _ := Finset.prod_union_inter

private noncomputable def penaltyOn (P : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ P, if p ∣ n then 1 + w p else 1

private lemma penaltyOn_nonneg (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (n : ℕ) : 0 ≤ penaltyOn P w n := by
  apply Finset.prod_nonneg
  intro p hp
  split_ifs
  · linarith [hw p hp]
  · positivity

private lemma penaltyOn_mul_prime (P : Finset ℕ) (w : ℕ → ℝ)
    (hP : ∀ q ∈ P, q.Prime) (p : ℕ) (hp : p.Prime) (hpP : p ∉ P)
    (n : ℕ) : penaltyOn P w (p * n) = penaltyOn P w n := by
  unfold penaltyOn
  apply Finset.prod_congr rfl
  intro q hq
  have hqp : ¬ q ∣ p := by
    intro h
    have hqeq : q = p := (Nat.dvd_prime hp).mp h |>.resolve_left (hP q hq).ne_one
    exact hpP (hqeq ▸ hq)
  simp [(hP q hq).dvd_mul, hqp]

private lemma sum_multiples_le (p X : ℕ) (hp : 0 < p) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (hgm : ∀ n, g (p * n) = g n) :
    (∑ n ∈ (Icc 1 X).filter (p ∣ ·), g n / (n : ℝ)) ≤
      (1 / (p : ℝ)) * ∑ n ∈ Icc 1 X, g n / (n : ℝ) := by
  let s := (Icc 1 X).filter (p ∣ ·)
  have hmem (n : ℕ) (hn : n ∈ s) :
      1 ≤ n ∧ n ≤ X ∧ p ∣ n := by
    simpa [s, and_assoc] using hn
  have hinj : Set.InjOn (fun n : ℕ => n / p) (s : Set ℕ) := by
    intro n hn m hm heq
    have hn' := Nat.mul_div_cancel' (hmem n hn).2.2
    have hm' := Nat.mul_div_cancel' (hmem m hm).2.2
    change n / p = m / p at heq
    rw [← hn', ← hm', heq]
  have hsub : s.image (fun n => n / p) ⊆ Icc 1 X := by
    intro m hm
    rcases mem_image.mp hm with ⟨n, hn, rfl⟩
    obtain ⟨hn1, hnX, hpn⟩ := hmem n hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp,
      (Nat.div_le_self n p).trans hnX⟩
  calc
    _ = ∑ n ∈ s, (1 / (p : ℝ)) * (g (n / p) / ((n / p : ℕ) : ℝ)) := by
      apply sum_congr rfl
      intro n hn
      have hpn := (hmem n hn).2.2
      have heq := Nat.mul_div_cancel' hpn
      rw [← heq, hgm]
      simp only [Nat.mul_div_cancel_left _ hp, Nat.cast_mul, div_eq_mul_inv,
        mul_inv_rev, one_mul]
      ring
    _ = ∑ n ∈ s.image (fun n => n / p),
        (1 / (p : ℝ)) * (g n / (n : ℝ)) := by
      rw [sum_image]
      exact hinj
    _ ≤ ∑ n ∈ Icc 1 X, (1 / (p : ℝ)) * (g n / (n : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro n hn hns
      exact mul_nonneg (by positivity) (div_nonneg (hg n) (by positivity))
    _ = _ := (mul_sum ..).symm

private lemma finite_penalty_harmonic_bound (P : Finset ℕ) (w : ℕ → ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hw : ∀ p ∈ P, 0 ≤ w p) (X : ℕ) :
    (∑ n ∈ Icc 1 X, penaltyOn P w n / (n : ℝ)) ≤
      (∑ n ∈ Icc 1 X, 1 / (n : ℝ)) * ∏ p ∈ P, (1 + w p / (p : ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp [penaltyOn]
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hw' : ∀ q ∈ P, 0 ≤ w q := fun q hq => hw q (mem_insert_of_mem hq)
    have hwp : 0 ≤ w p := hw p (mem_insert_self p P)
    have hg := penaltyOn_nonneg P w hw'
    have hgm := penaltyOn_mul_prime P w hP' p hp hpP
    have hm := sum_multiples_le p X hp.pos (penaltyOn P w) hg hgm
    have hfactor : 0 ≤ 1 + w p / (p : ℝ) := by positivity
    calc
      _ = (∑ n ∈ Icc 1 X, penaltyOn P w n / (n : ℝ)) +
          w p * ∑ n ∈ (Icc 1 X).filter (p ∣ ·), penaltyOn P w n / (n : ℝ) := by
        rw [mul_sum, sum_filter, ← sum_add_distrib]
        apply sum_congr rfl
        intro n hn
        by_cases hpn : p ∣ n
        · simp only [penaltyOn, prod_insert hpP, if_pos hpn]
          ring
        · simp only [penaltyOn, prod_insert hpP, if_neg hpn, one_mul, add_zero]
      _ ≤ (1 + w p / (p : ℝ)) *
          (∑ n ∈ Icc 1 X, penaltyOn P w n / (n : ℝ)) := by
        calc
          _ ≤ (∑ n ∈ Icc 1 X, penaltyOn P w n / (n : ℝ)) +
              w p * ((1 / (p : ℝ)) *
                ∑ n ∈ Icc 1 X, penaltyOn P w n / (n : ℝ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hwp)
          _ = _ := by ring
      _ ≤ (1 + w p / (p : ℝ)) *
          ((∑ n ∈ Icc 1 X, 1 / (n : ℝ)) *
            ∏ q ∈ P, (1 + w q / (q : ℝ))) :=
        mul_le_mul_of_nonneg_left (ih hP' hw') hfactor
      _ = _ := by rw [prod_insert hpP]; ring

lemma primePenalty_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    primePenalty (∏ i ∈ s, f i) ≤ ∏ i ∈ s, primePenalty (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [primePenalty]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (primePenalty_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (primePenalty_nonneg _))

private noncomputable def primeExcess (p : ℕ) : ℝ :=
  (1 + 4 / (p : ℝ)) ^ 6 - 1

private lemma primeExcess_nonneg (p : ℕ) : 0 ≤ primeExcess p := by
  have h : (1 : ℝ) ≤ 1 + 4 / (p : ℝ) := by
    have : (0 : ℝ) ≤ 4 / (p : ℝ) := by positivity
    linarith
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h 6
  norm_num at hpow
  exact sub_nonneg.mpr hpow

private lemma primeExcess_le (p : ℕ) (hp : p.Prime) :
    primeExcess p ≤ 6000 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht0 : (0 : ℝ) ≤ 4 / (p : ℝ) := by positivity
  have ht2 : (4 : ℝ) / (p : ℝ) ≤ 2 := (div_le_iff₀ hp0).mpr (by linarith)
  have ha0 : (0 : ℝ) ≤ 1 + 4 / (p : ℝ) := by positivity
  have ha3 : (1 : ℝ) + 4 / (p : ℝ) ≤ 3 := by linarith
  have hsum : (∑ k ∈ range 6, (1 + 4 / (p : ℝ)) ^ k) ≤ 6 * 243 := by
    calc
      _ ≤ ∑ k ∈ range 6, (243 : ℝ) := by
        apply sum_le_sum
        intro k hk
        calc
          _ ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ ha0 ha3 k
          _ ≤ (3 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) (by have := mem_range.mp hk; omega)
          _ = 243 := by norm_num
      _ = _ := by norm_num
  calc
    primeExcess p = (4 / (p : ℝ)) * ∑ k ∈ range 6, (1 + 4 / (p : ℝ)) ^ k := by
      rw [primeExcess, ← mul_geom_sum (1 + 4 / (p : ℝ)) 6]
      ring
    _ ≤ (4 / (p : ℝ)) * (6 * 243) := mul_le_mul_of_nonneg_left hsum ht0
    _ = 5832 / (p : ℝ) := by ring
    _ ≤ 6000 / (p : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)

private noncomputable def penaltyConstant : ℝ :=
  Real.exp (6000 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2)

private lemma penaltyConstant_pos : 0 < penaltyConstant := Real.exp_pos _

private lemma finite_euler_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 + primeExcess p / (p : ℝ))) ≤ penaltyConstant := by
  calc
    _ ≤ ∏ p ∈ P, Real.exp (6000 * (1 / (p : ℝ) ^ 2)) := by
      apply prod_le_prod
      · intro p hp
        have := primeExcess_nonneg p
        positivity
      · intro p hp
        have hβ := div_le_div_of_nonneg_right (primeExcess_le p (hP p hp))
          (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
        have hβ' : primeExcess p / (p : ℝ) ≤ 6000 * (1 / (p : ℝ) ^ 2) := by
          simpa only [div_div, pow_two, mul_one_div] using hβ
        exact (add_le_add (le_refl 1) hβ').trans (by
          simpa only [add_comm] using Real.add_one_le_exp (6000 * (1 / (p : ℝ) ^ 2)))
    _ = Real.exp (6000 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2) := by
      rw [mul_sum, Real.exp_sum]
    _ ≤ penaltyConstant := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Summable.sum_le_tsum P (fun n hn => by positivity)
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))

private lemma penaltyOn_primesLE (n X : ℕ) (hn : 1 ≤ n) (hnX : n ≤ X) :
    penaltyOn X.primesLE primeExcess n = primePenalty n ^ 6 := by
  have hset : X.primesLE.filter (· ∣ n) = n.primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hpX, hp⟩, hpn⟩
      exact ⟨hp, hpn, by omega⟩
    · rintro ⟨hp, hpn, hn0⟩
      exact ⟨⟨(Nat.le_of_dvd (by omega) hpn).trans hnX, hp⟩, hpn⟩
  have hβ (p : ℕ) : 1 + primeExcess p = (1 + 4 / (p : ℝ)) ^ 6 := by
    unfold primeExcess
    ring
  calc
    _ = ∏ p ∈ X.primesLE.filter (· ∣ n), (1 + primeExcess p) :=
      (Finset.prod_filter (fun p => p ∣ n) (fun p => 1 + primeExcess p)).symm
    _ = ∏ p ∈ n.primeFactors, (1 + primeExcess p) := by rw [hset]
    _ = ∏ p ∈ n.primeFactors, (1 + 4 / (p : ℝ)) ^ 6 := by simp_rw [hβ]
    _ = _ := Finset.prod_pow _ _ _

lemma sum_reciprocal_le_log (X : ℕ) :
    (∑ n ∈ Icc 1 X, 1 / (n : ℝ)) ≤ 1 + Real.log X := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    one_div] using harmonic_le_one_add_log X

theorem exists_primePenalty_weighted_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Icc 1 X, primePenalty n ^ 6 / (n : ℝ)) ≤
        K * (1 + Real.log X) := by
  refine ⟨penaltyConstant, penaltyConstant_pos, ?_⟩
  intro X hX
  have hP : ∀ p ∈ X.primesLE, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  calc
    _ = ∑ n ∈ Icc 1 X, penaltyOn X.primesLE primeExcess n / (n : ℝ) := by
      apply sum_congr rfl
      intro n hn
      rw [penaltyOn_primesLE n X (mem_Icc.mp hn).1 (mem_Icc.mp hn).2]
    _ ≤ (∑ n ∈ Icc 1 X, 1 / (n : ℝ)) *
        ∏ p ∈ X.primesLE, (1 + primeExcess p / (p : ℝ)) :=
      finite_penalty_harmonic_bound _ _ hP (fun p hp => primeExcess_nonneg p) X
    _ ≤ (∑ n ∈ Icc 1 X, 1 / (n : ℝ)) * penaltyConstant :=
      mul_le_mul_of_nonneg_left (finite_euler_bound _ hP) (by positivity)
    _ ≤ (1 + Real.log X) * penaltyConstant :=
      mul_le_mul_of_nonneg_right (sum_reciprocal_le_log X) penaltyConstant_pos.le
    _ = _ := by ring

private lemma sum_le_sum_of_injective {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → ℝ) (g : β → ℝ) (i : α → β)
    (hi : Set.InjOn i (s : Set α)) (hit : ∀ a ∈ s, i a ∈ t)
    (hfg : ∀ a ∈ s, f a ≤ g (i a)) (hg : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc
    _ ≤ ∑ a ∈ s, g (i a) := sum_le_sum hfg
    _ = ∑ b ∈ s.image i, g b := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (by intro b hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; exact hit a ha)
      (fun b hb _ => hg b hb)

private lemma upper_pair_weighted_bound (X : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    (∑ a ∈ Icc 1 X, ∑ b ∈ (Icc 1 X).filter (a < ·),
      g (b - a) / ((a : ℝ) * (b : ℝ))) ≤
      (∑ a ∈ Icc 1 X, 1 / (a : ℝ)) *
        ∑ d ∈ Icc 1 X, g d / (d : ℝ) := by
  rw [sum_mul]
  apply sum_le_sum
  intro a ha
  rw [mul_sum]
  have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  apply sum_le_sum_of_injective _ _ _ _ (fun b : ℕ => b - a)
  · intro b hb c hc heq
    have hab := (mem_filter.mp hb).2
    have hac := (mem_filter.mp hc).2
    change b - a = c - a at heq
    omega
  · intro b hb
    obtain ⟨hb, hab⟩ := mem_filter.mp hb
    exact mem_Icc.mpr ⟨by omega, (Nat.sub_le b a).trans (mem_Icc.mp hb).2⟩
  · intro b hb
    have hab := (mem_filter.mp hb).2
    have hd0 : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (show 0 < b-a by omega)
    have hdb : ((b - a : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b a
    calc
      _ ≤ g (b-a) / ((a : ℝ) * ((b-a : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (hg _) (mul_pos ha0 hd0)
          (mul_le_mul_of_nonneg_left hdb ha0.le)
      _ = (1 / (a : ℝ)) * (g (b-a) / ((b-a : ℕ) : ℝ)) := by ring
  · intro d hd
    exact mul_nonneg (by positivity) (div_nonneg (hg d) (by positivity))

theorem pair_weighted_bound (X : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
      if a = b then 0 else g (Nat.dist a b) / ((a : ℝ) * (b : ℝ))) ≤
      2 * (∑ a ∈ Icc 1 X, 1 / (a : ℝ)) *
        ∑ d ∈ Icc 1 X, g d / (d : ℝ) := by
  let U (a b : ℕ) : ℝ := if a < b then g (b-a) / ((a : ℝ)*(b : ℝ)) else 0
  have hsplit (a b : ℕ) :
      (if a = b then 0 else g (Nat.dist a b) / ((a : ℝ) * (b : ℝ))) =
        U a b + U b a := by
    rcases lt_trichotomy a b with hab | hab | hab
    · simp [U, hab, ne_of_lt hab, not_lt.mpr hab.le, Nat.dist_eq_sub_of_le hab.le]
    · subst b
      simp [U]
    · simp [U, hab, ne_of_gt hab, not_lt.mpr hab.le,
        Nat.dist_eq_sub_of_le_right hab.le, mul_comm]
  have hswap : (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, U b a) =
      ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, U a b := sum_comm
  have hupper : (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, U a b) ≤
      (∑ a ∈ Icc 1 X, 1 / (a : ℝ)) * ∑ d ∈ Icc 1 X, g d / (d : ℝ) := by
    simpa only [U, sum_filter] using upper_pair_weighted_bound X g hg
  calc
    _ = (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, U a b) +
        ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, U b a := by
      simp_rw [hsplit, sum_add_distrib]
    _ = 2 * (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, U a b) := by rw [hswap]; ring
    _ ≤ 2 * ((∑ a ∈ Icc 1 X, 1 / (a : ℝ)) * ∑ d ∈ Icc 1 X, g d / (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hupper (by norm_num)
    _ = _ := by ring

theorem exists_primePenalty_pair_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
      (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
        if a = b then 0 else primePenalty (Nat.dist a b) ^ 6 /
          ((a : ℝ) * (b : ℝ))) ≤ K * (1 + Real.log X) ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := exists_primePenalty_weighted_bound
  refine ⟨2 * K, by positivity, ?_⟩
  intro X hX
  have hlog : 0 ≤ 1 + Real.log X := by
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    linarith
  calc
    _ ≤ 2 * (∑ a ∈ Icc 1 X, 1 / (a : ℝ)) *
        ∑ d ∈ Icc 1 X, primePenalty d ^ 6 / (d : ℝ) :=
      pair_weighted_bound X (fun n => primePenalty n ^ 6) (fun n => by positivity)
    _ ≤ 2 * (1 + Real.log X) * (K * (1 + Real.log X)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (sum_reciprocal_le_log X) (by norm_num)
      · exact hbound X hX
      · positivity
      · positivity
    _ = _ := by ring

theorem exists_primePenalty_full_pair_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
      (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
        primePenalty (Nat.dist a b) ^ 6 / ((a : ℝ) * (b : ℝ))) ≤
          K * (1 + Real.log X) ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := exists_primePenalty_pair_bound
  refine ⟨K + 1, by positivity, ?_⟩
  intro X hX
  have hpoint (a b : ℕ) :
      primePenalty (Nat.dist a b) ^ 6 / ((a : ℝ) * (b : ℝ)) ≤
        (if a = b then 0 else primePenalty (Nat.dist a b) ^ 6 /
          ((a : ℝ) * (b : ℝ))) + 1 / ((a : ℝ) * (b : ℝ)) := by
    by_cases hab : a = b
    · subst b
      simp [primePenalty]
    · simp only [if_neg hab]
      exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
          if a = b then 0 else primePenalty (Nat.dist a b) ^ 6 /
            ((a : ℝ) * (b : ℝ))) +
        ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, 1 / ((a : ℝ) * (b : ℝ)) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro a ha
      rw [← sum_add_distrib]
      exact sum_le_sum (fun b hb => hpoint a b)
    _ = (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
          if a = b then 0 else primePenalty (Nat.dist a b) ^ 6 /
            ((a : ℝ) * (b : ℝ))) + (∑ a ∈ Icc 1 X, 1 / (a : ℝ)) ^ 2 := by
      congr 1
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro a ha
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      ring
    _ ≤ K * (1 + Real.log X) ^ 2 + (1 + Real.log X) ^ 2 :=
      add_le_add (hbound X hX)
        (pow_le_pow_left₀ (by positivity) (sum_reciprocal_le_log X) 2)
    _ = _ := by ring

end S585

end S585Part_WeightedGaps

/- SieveDenominator -/

section S585Part_SieveDenominator

noncomputable section
open Finset Nat ArithmeticFunction
open scoped BigOperators
namespace S585

lemma euler_local_correction (r : ℕ) (hr : r ≤ 4) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    1 ≤ (1 - t) ^ r * (1 + (r : ℝ) * t) * (1 + 256 * t ^ 2) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr4 : (r : ℝ) ≤ 4 := by exact_mod_cast hr
  have hb : 1 - (r : ℝ) * t ≤ (1 - t) ^ r := by
    simpa only [mul_neg, ← sub_eq_add_neg] using
      (one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith) r)
  have hpow : (1 / 16 : ℝ) ≤ (1 - t) ^ r := by
    calc
      (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (1 - t) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      _ ≤ (1 - t) ^ r := pow_le_pow_of_le_one (by linarith) (by linarith) hr
  have hrt : 0 ≤ (r : ℝ) * t := mul_nonneg hr0 ht
  have hq : (1 / 16 : ℝ) ≤ (1 - t) ^ r * (1 + (r : ℝ) * t) := by
    have := mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - t) r) hrt
    nlinarith
  have hb' := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1 + (r : ℝ) * t by positivity)
  have hr2 : (r : ℝ) ^ 2 ≤ 16 := by nlinarith
  have hs := mul_le_mul_of_nonneg_right hr2 (sq_nonneg t)
  have hq' : 1 - 16 * t ^ 2 ≤ (1 - t) ^ r * (1 + (r : ℝ) * t) := by
    nlinarith
  have hq'' := mul_le_mul_of_nonneg_right hq (show 0 ≤ 256 * t ^ 2 by positivity)
  nlinarith

lemma powerset_weighted_sum_le {α : Type*} [DecidableEq α]
    (s : Finset α) (w l : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hl : ∀ a ∈ s, 0 ≤ l a) :
    (∑ t ∈ s.powerset, (∏ a ∈ t, w a) * ∑ a ∈ t, l a) ≤
      (∏ a ∈ s, (1 + w a)) * ∑ a ∈ s, w a * l a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hwa := hw a (mem_insert_self a s)
    have hla := hl a (mem_insert_self a s)
    have hws : ∀ b ∈ s, 0 ≤ w b := fun b hb => hw b (mem_insert_of_mem hb)
    have hls : ∀ b ∈ s, 0 ≤ l b := fun b hb => hl b (mem_insert_of_mem hb)
    have ih' := ih hws hls
    let E := ∏ b ∈ s, (1 + w b)
    let T := ∑ t ∈ s.powerset, (∏ b ∈ t, w b) * ∑ b ∈ t, l b
    let A := ∑ b ∈ s, w b * l b
    have hE : 0 ≤ E := prod_nonneg fun b hb => by linarith [hws b hb]
    have hA : 0 ≤ A := sum_nonneg fun b hb => mul_nonneg (hws b hb) (hls b hb)
    have hT : T ≤ E * A := ih'
    have heq :
        (∑ t ∈ s.powerset, (∏ b ∈ insert a t, w b) * ∑ b ∈ insert a t, l b) =
          w a * l a * E + w a * T := by
      calc
        _ = ∑ t ∈ s.powerset,
            ((w a * l a) * (∏ b ∈ t, w b) +
              w a * ((∏ b ∈ t, w b) * ∑ b ∈ t, l b)) := by
          apply sum_congr rfl
          intro t ht
          have hat : a ∉ t := fun hat => ha ((mem_powerset.mp ht) hat)
          rw [prod_insert hat, sum_insert hat]
          ring
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← prod_one_add]
    rw [sum_powerset_insert ha, heq, prod_insert ha, sum_insert ha]
    change T + (w a * l a * E + w a * T) ≤ (1 + w a) * E * (w a * l a + A)
    have hmul := mul_le_mul_of_nonneg_left hT (show 0 ≤ 1 + w a by linarith)
    have hextra : 0 ≤ w a ^ 2 * l a * E := by positivity
    nlinarith

lemma powerset_log_weight_bound (s : Finset ℕ) (r Y : ℕ)
    (hs : s ⊆ Nat.primesLE Y) (hY : 1 ≤ Y) :
    (∑ t ∈ s.powerset, (∏ p ∈ t, (r : ℝ) / p) * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) ≤
      (∏ p ∈ s, (1 + (r : ℝ) / p)) * (2 * r * Real.log Y) := by
  have hw (p : ℕ) (hp : p ∈ s) : 0 ≤ (r : ℝ) / p := by positivity
  have hl (p : ℕ) (hp : p ∈ s) : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have ht := powerset_weighted_sum_le s (fun p => (r : ℝ) / p)
    (fun p => Real.log p) hw hl
  have heq : (∑ t ∈ s.powerset, (∏ p ∈ t, (r : ℝ) / p) * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) =
      ∑ t ∈ s.powerset, (∏ p ∈ t, (r : ℝ) / p) * ∑ p ∈ t, Real.log p := by
    apply sum_congr rfl
    intro t ht
    congr 1
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primesLE (hs (mem_powerset.mp ht hp))).ne_zero
  rw [heq]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p hp => by positivity)
  have hsum : (∑ p ∈ s, Real.log p / (p : ℝ)) ≤
      ∑ p ∈ Nat.primesLE Y, Real.log p / (p : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro p hp _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hmain := mul_le_mul_of_nonneg_left
    (hsum.trans (prime_log_reciprocal_sum_le Y hY)) (Nat.cast_nonneg (α := ℝ) r)
  calc
    (∑ p ∈ s, (r : ℝ) / p * Real.log p) =
        (r : ℝ) * ∑ p ∈ s, Real.log p / (p : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ (r : ℝ) * (2 * Real.log Y) := hmain
    _ = _ := by ring

lemma euler_mass_le_twice_small_subsets (s : Finset ℕ) (r Y R : ℕ)
    (hs : s ⊆ Nat.primesLE Y) (hr : r ≤ 4) (hY : 2 ≤ Y) (hR : Y ^ 16 ≤ R) :
    (∏ p ∈ s, (1 + (r : ℝ) / p)) ≤
      2 * ∑ t ∈ s.powerset, if (∏ p ∈ t, p) ≤ R then ∏ p ∈ t, (r : ℝ) / p else 0 := by
  classical
  let W : Finset ℕ → ℝ := fun t => ∏ p ∈ t, (r : ℝ) / p
  let E := ∏ p ∈ s, (1 + (r : ℝ) / p)
  let C := ∑ t ∈ s.powerset, if (∏ p ∈ t, p) ≤ R then W t else 0
  let B := ∑ t ∈ s.powerset, if (∏ p ∈ t, p) ≤ R then 0 else W t
  have hW (t : Finset ℕ) : 0 ≤ W t := prod_nonneg fun p hp => by positivity
  have hE : 0 ≤ E := prod_nonneg fun p hp => by positivity
  have hL : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hpartition : C + B = E := by
    dsimp [C, B, E]
    rw [← sum_add_distrib, prod_one_add]
    apply sum_congr rfl
    intro t ht
    dsimp [W]
    split_ifs <;> simp
  have htail : 16 * Real.log Y * B ≤
      ∑ t ∈ s.powerset, W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ) := by
    dsimp [B]
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    by_cases hsmall : (∏ p ∈ t, p) ≤ R
    · rw [if_pos hsmall, mul_zero]
      exact mul_nonneg (hW t) (Real.log_natCast_nonneg _)
    · rw [if_neg hsmall]
      have hprod : Y ^ 16 ≤ ∏ p ∈ t, p := hR.trans (le_of_lt (lt_of_not_ge hsmall))
      have hlog : 16 * Real.log Y ≤ Real.log ((∏ p ∈ t, p : ℕ) : ℝ) := by
        have hy0 : (0 : ℝ) < Y := by positivity
        have h := Real.log_le_log (pow_pos hy0 16)
          (show (Y : ℝ) ^ 16 ≤ (∏ p ∈ t, p : ℕ) by exact_mod_cast hprod)
        simpa only [Real.log_pow, Nat.cast_ofNat] using h
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlog (hW t)
  have hbound := powerset_log_weight_bound s r Y hs (by omega)
  change (∑ t ∈ s.powerset, W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) ≤ E * (2 * r * Real.log Y) at hbound
  have hr' : (r : ℝ) ≤ 4 := by exact_mod_cast hr
  have hh := mul_le_mul_of_nonneg_left hr' (show 0 ≤ 2 * E * Real.log Y by positivity)
  have hB : 2 * B ≤ E := by nlinarith [htail.trans hbound]
  change E ≤ 2 * C
  linarith

lemma nu_le_selbergTerms (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    s.nu d ≤ s.selbergTerms d := by
  rw [s.selbergTerms_apply]
  have hp : 1 ≤ ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ := by
    apply one_le_prod
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
    have hν0 := s.nu_pos_of_prime p hpp hpd
    have hν1 := s.nu_lt_one_of_prime p hpp hpd
    exact (one_le_inv₀ (by linarith : 0 < 1 - s.nu p)).mpr (by linarith)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (s.nu_pos_of_dvd_prodPrimes hd).le

lemma small_subsets_le_sieveG (s : BoundingSieve) (q : Finset ℕ) (r R : ℕ)
    (hq : ∀ p ∈ q, p.Prime) (hqd : ∀ p ∈ q, p ∣ s.prodPrimes)
    (hν : ∀ p ∈ q, s.nu p = (r : ℝ) / p) :
    (∑ t ∈ q.powerset, if (∏ p ∈ t, p) ≤ R then ∏ p ∈ t, (r : ℝ) / p else 0) ≤
      sieveG s R := by
  classical
  let T := q.powerset.filter (fun t => (∏ p ∈ t, p) ≤ R)
  let D : Finset ℕ := T.image (fun t => ∏ p ∈ t, p)
  have hsub (t : Finset ℕ) (ht : t ∈ T) : t ⊆ q :=
    mem_powerset.mp (mem_filter.mp ht).1
  have htp (t : Finset ℕ) (ht : t ∈ T) : ∀ p ∈ t, p.Prime :=
    fun p hp => hq p (hsub t ht hp)
  have htd (t : Finset ℕ) (ht : t ∈ T) : (∏ p ∈ t, p) ∣ s.prodPrimes := by
    have hsubset : t ⊆ s.prodPrimes.primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨htp t ht p hp, hqd p (hsub t ht hp), s.prodPrimes_ne_zero⟩
    have h := Finset.prod_dvd_prod_of_subset t s.prodPrimes.primeFactors id hsubset
    simpa only [id_eq, Nat.prod_primeFactors_of_squarefree s.prodPrimes_squarefree] using h
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (T : Set (Finset ℕ)) := by
    intro t ht u hu h
    have hh := congrArg Nat.primeFactors h
    simpa only [Nat.primeFactors_prod (htp t ht), Nat.primeFactors_prod (htp u hu)] using hh
  have hDsub : D ⊆ s.prodPrimes.divisors.filter (fun d => d ≤ R) := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨htd t ht, s.prodPrimes_ne_zero⟩,
      (mem_filter.mp ht).2⟩
  have hterm (t : Finset ℕ) (ht : t ∈ T) :
      (∏ p ∈ t, (r : ℝ) / p) ≤ s.selbergTerms (∏ p ∈ t, p) := by
    calc
      _ = s.nu (∏ p ∈ t, p) := by
        rw [← s.prod_primeFactors_nu (htd t ht), Nat.primeFactors_prod (htp t ht)]
        exact prod_congr rfl (fun p hp => (hν p (hsub t ht hp)).symm)
      _ ≤ _ := nu_le_selbergTerms s (htd t ht)
  calc
    _ = ∑ t ∈ T, ∏ p ∈ t, (r : ℝ) / p := by rw [sum_filter]
    _ ≤ ∑ t ∈ T, s.selbergTerms (∏ p ∈ t, p) := sum_le_sum hterm
    _ = ∑ d ∈ D, s.selbergTerms d := (sum_image hinj).symm
    _ ≤ ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ R), s.selbergTerms d := by
      apply sum_le_sum_of_subset_of_nonneg hDsub
      intro d hd _
      exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le
    _ = sieveG s R := by rw [sum_filter]; rfl

lemma good_euler_le_twice_sieveG (s : BoundingSieve) (q : Finset ℕ) (r Y R : ℕ)
    (hq : q ⊆ Nat.primesLE Y) (hr : r ≤ 4) (hY : 2 ≤ Y) (hR : Y ^ 16 ≤ R)
    (hqd : ∀ p ∈ q, p ∣ s.prodPrimes)
    (hν : ∀ p ∈ q, s.nu p = (r : ℝ) / p) :
    (∏ p ∈ q, (1 + (r : ℝ) / p)) ≤ 2 * sieveG s R := by
  exact (euler_mass_le_twice_small_subsets q r Y R hq hr hY hR).trans
    (mul_le_mul_of_nonneg_left
      (small_subsets_le_sieveG s q r R (fun p hp => Nat.prime_of_mem_primesLE (hq hp)) hqd hν)
      (by norm_num))

def denominatorPrimeSet (r Δ Y : ℕ) : Finset ℕ :=
  (Nat.primesLE Y).filter (fun p => r < p ∧ ¬ p ∣ Δ)

lemma prod_union_le_prod_mul {α : Type*} [DecidableEq α] (a b : Finset α) (f : α → ℝ)
    (hf : ∀ x, 1 ≤ f x) :
    (∏ x ∈ a ∪ b, f x) ≤ (∏ x ∈ a, f x) * ∏ x ∈ b, f x := by
  have hi : 1 ≤ ∏ x ∈ a ∩ b, f x := one_le_prod (fun x _ => hf x)
  have hu : 0 ≤ ∏ x ∈ a ∪ b, f x := prod_nonneg (fun x _ => (hf x).trans' zero_le_one)
  have h := mul_le_mul_of_nonneg_left hi hu
  simpa only [mul_one, prod_union_inter] using h

lemma remove_bad_primes_bound (r Δ Y : ℕ) (hr : r ≤ 4) (hΔ : Δ ≠ 0) :
    (∏ p ∈ Nat.primesLE Y, (1 + (r : ℝ) / p)) ≤
      7 * (∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ))) *
        ∏ p ∈ denominatorPrimeSet r Δ Y, (1 + (r : ℝ) / p) := by
  classical
  let f : ℕ → ℝ := fun p => 1 + (r : ℝ) / p
  have hf (p : ℕ) : 1 ≤ f p := by
    dsimp [f]
    have := div_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) p)
    linarith
  have hcover : Nat.primesLE Y ⊆ denominatorPrimeSet r Δ Y ∪ (Nat.primesLE 4 ∪ Δ.primeFactors) := by
    intro p hp
    by_cases hpr : p ≤ r
    · exact mem_union_right _ (mem_union_left _ (Nat.mem_primesLE.mpr
        ⟨hpr.trans hr, Nat.prime_of_mem_primesLE hp⟩))
    · by_cases hpΔ : p ∣ Δ
      · exact mem_union_right _ (mem_union_right _
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp, hpΔ, hΔ⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, by omega, hpΔ⟩)
  have hsmall : (∏ p ∈ Nat.primesLE 4, f p) ≤ 7 := by
    calc
      _ ≤ ∏ p ∈ Nat.primesLE 4, (1 + 4 / (p : ℝ)) := by
        apply prod_le_prod (fun p _ => (hf p).trans' zero_le_one)
        intro p hp
        dsimp [f]
        gcongr
        exact_mod_cast hr
      _ = 7 := by
        have he : Nat.primesLE 4 = {2, 3} := by decide
        rw [he]
        norm_num
  have hbad : (∏ p ∈ Δ.primeFactors, f p) ≤
      ∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ)) := by
    apply prod_le_prod (fun p _ => (hf p).trans' zero_le_one)
    intro p hp
    dsimp [f]
    gcongr
    exact_mod_cast hr
  have hgood0 : 0 ≤ ∏ p ∈ denominatorPrimeSet r Δ Y, f p :=
    prod_nonneg (fun p _ => (hf p).trans' zero_le_one)
  have hbad0 : 0 ≤ ∏ p ∈ Δ.primeFactors, f p := prod_nonneg (fun p _ => (hf p).trans' zero_le_one)
  calc
    _ ≤ ∏ p ∈ denominatorPrimeSet r Δ Y ∪ (Nat.primesLE 4 ∪ Δ.primeFactors), f p :=
      prod_le_prod_of_subset_of_one_le hcover (fun p _ => (hf p).trans' zero_le_one) (fun p _ _ => hf p)
    _ ≤ (∏ p ∈ denominatorPrimeSet r Δ Y, f p) *
        ∏ p ∈ Nat.primesLE 4 ∪ Δ.primeFactors, f p := prod_union_le_prod_mul _ _ f hf
    _ ≤ (∏ p ∈ denominatorPrimeSet r Δ Y, f p) *
        ((∏ p ∈ Nat.primesLE 4, f p) * ∏ p ∈ Δ.primeFactors, f p) :=
      mul_le_mul_of_nonneg_left (prod_union_le_prod_mul _ _ f hf) hgood0
    _ ≤ (∏ p ∈ denominatorPrimeSet r Δ Y, f p) *
        (7 * ∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hgood0
      exact mul_le_mul hsmall hbad hbad0 (by norm_num)
    _ = _ := by dsimp [f]; ring

def eulerCorrectionConstant : ℝ :=
  Real.exp (256 * ∑' n : ℕ, ((n : ℝ)⁻¹) ^ 2)

lemma eulerCorrectionConstant_pos : 0 < eulerCorrectionConstant := Real.exp_pos _

lemma correction_product_le (s : Finset ℕ) :
    (∏ p ∈ s, (1 + 256 * ((p : ℝ)⁻¹) ^ 2)) ≤ eulerCorrectionConstant := by
  have hs : Summable (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) := by
    simpa only [inv_pow] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))
  have hsum := hs.sum_le_tsum s (fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∏ p ∈ s, Real.exp (256 * ((p : ℝ)⁻¹) ^ 2) := by
      apply prod_le_prod
      · intro p hp; positivity
      · intro p hp; simpa only [add_comm] using Real.add_one_le_exp (256 * ((p : ℝ)⁻¹) ^ 2)
    _ = Real.exp (256 * ∑ p ∈ s, ((p : ℝ)⁻¹) ^ 2) := by rw [mul_sum, Real.exp_sum]
    _ ≤ eulerCorrectionConstant := by
      unfold eulerCorrectionConstant
      exact Real.exp_le_exp.mpr (by linarith)

lemma full_euler_product_lower (r N : ℕ) (hr : r ≤ 4) :
    (harmonic N : ℝ) ^ r ≤
      eulerCorrectionConstant * ∏ p ∈ Nat.primesLE N, (1 + (r : ℝ) / p) := by
  have h0 : ∀ p ∈ Nat.primesLE N, 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact (inv_le_inv₀ (show (0 : ℝ) < p by linarith) (by norm_num : (0 : ℝ) < 2)).mpr hp2
    exact inv_nonneg.mpr (by linarith)
  have hlocal (p : ℕ) (hp : p ∈ Nat.primesLE N) :
      ((1 - (p : ℝ)⁻¹)⁻¹) ^ r ≤
        (1 + (r : ℝ) / p) * (1 + 256 * ((p : ℝ)⁻¹) ^ 2) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact (inv_le_inv₀ (show (0 : ℝ) < p by linarith) (by norm_num : (0 : ℝ) < 2)).mpr hp2
    have hc := euler_local_correction r hr (inv_nonneg.mpr (Nat.cast_nonneg p)) hinv
    rw [div_eq_mul_inv, inv_pow]
    apply (inv_le_iff_one_le_mul₀ (pow_pos (by linarith : 0 < 1 - (p : ℝ)⁻¹) r)).mpr
    nlinarith only [hc]
  have hh0 : (0 : ℝ) ≤ harmonic N := by
    exact_mod_cast (show (0 : ℚ) ≤ harmonic N by unfold harmonic; positivity)
  calc
    (harmonic N : ℝ) ^ r ≤ (∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)⁻¹) ^ r :=
      pow_le_pow_left₀ hh0 (harmonic_le_reciprocal_euler N) r
    _ = ∏ p ∈ Nat.primesLE N, ((1 - (p : ℝ)⁻¹)⁻¹) ^ r := by rw [prod_pow]
    _ ≤ ∏ p ∈ Nat.primesLE N,
          ((1 + (r : ℝ) / p) * (1 + 256 * ((p : ℝ)⁻¹) ^ 2)) :=
      prod_le_prod (fun p hp => pow_nonneg (h0 p hp) r) hlocal
    _ = (∏ p ∈ Nat.primesLE N, (1 + (r : ℝ) / p)) *
          ∏ p ∈ Nat.primesLE N, (1 + 256 * ((p : ℝ)⁻¹) ^ 2) := prod_mul_distrib
    _ ≤ eulerCorrectionConstant * ∏ p ∈ Nat.primesLE N, (1 + (r : ℝ) / p) := by
      have h := mul_le_mul_of_nonneg_left (correction_product_le (Nat.primesLE N))
        (show 0 ≤ ∏ p ∈ Nat.primesLE N, (1 + (r : ℝ) / p) from
          prod_nonneg fun _ _ => by positivity)
      simpa only [mul_comm] using h

theorem sieveG_log_lower (s : BoundingSieve) (r Δ Y R : ℕ)
    (hr : r ≤ 4) (hΔ : Δ ≠ 0) (hY : 2 ≤ Y) (hR : Y ^ 16 ≤ R)
    (hprimes : ∀ p, p.Prime → p ≤ Y → r < p → ¬ p ∣ Δ → p ∣ s.prodPrimes)
    (hν : ∀ p, p.Prime → p ≤ Y → r < p → ¬ p ∣ Δ → s.nu p = (r : ℝ) / p) :
    (Real.log (Y : ℝ)) ^ r ≤
      (14 * eulerCorrectionConstant) *
        (∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ))) * sieveG s R := by
  have hq : denominatorPrimeSet r Δ Y ⊆ Nat.primesLE Y := filter_subset _ _
  have hqd (p : ℕ) (hp : p ∈ denominatorPrimeSet r Δ Y) : p ∣ s.prodPrimes := by
    obtain ⟨hpY, hpr, hpΔ⟩ := mem_filter.mp hp
    obtain ⟨hpY, hpp⟩ := Nat.mem_primesLE.mp hpY
    exact hprimes p hpp hpY hpr hpΔ
  have hqν (p : ℕ) (hp : p ∈ denominatorPrimeSet r Δ Y) : s.nu p = (r : ℝ) / p := by
    obtain ⟨hpY, hpr, hpΔ⟩ := mem_filter.mp hp
    obtain ⟨hpY, hpp⟩ := Nat.mem_primesLE.mp hpY
    exact hν p hpp hpY hpr hpΔ
  have hgood := good_euler_le_twice_sieveG s (denominatorPrimeSet r Δ Y) r Y R
    hq hr hY hR hqd hqν
  have hlog : Real.log (Y : ℝ) ≤ (harmonic Y : ℝ) := by
    calc
      Real.log (Y : ℝ) ≤ Real.log ((Y + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ Y)
      _ ≤ _ := log_add_one_le_harmonic Y
  have hp0 : 0 ≤ ∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ)) := prod_nonneg fun _ _ => by positivity
  calc
    (Real.log (Y : ℝ)) ^ r ≤ (harmonic Y : ℝ) ^ r :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg Y) hlog r
    _ ≤ eulerCorrectionConstant * ∏ p ∈ Nat.primesLE Y, (1 + (r : ℝ) / p) :=
      full_euler_product_lower r Y hr
    _ ≤ eulerCorrectionConstant *
        (7 * (∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ))) *
          ∏ p ∈ denominatorPrimeSet r Δ Y, (1 + (r : ℝ) / p)) :=
      mul_le_mul_of_nonneg_left (remove_bad_primes_bound r Δ Y hr hΔ) eulerCorrectionConstant_pos.le
    _ ≤ eulerCorrectionConstant *
        (7 * (∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ))) * (2 * sieveG s R)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgood (by positivity)) eulerCorrectionConstant_pos.le
    _ = _ := by ring

end S585
end

end S585Part_SieveDenominator

/- TupleBound -/

section S585Part_TupleBound

noncomputable section
open Finset Nat
open scoped BigOperators
namespace S585

def tupleCutoffY (X : ℕ) : ℕ := ⌈(X : ℝ) ^ (1 / 192 : ℝ)⌉₊
def tupleCutoffR (X : ℕ) : ℕ := tupleCutoffY X ^ 16

lemma tupleCutoffY_two_le (X : ℕ) (hX : 2 ≤ X) : 2 ≤ tupleCutoffY X := by
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have h : (1 : ℝ) < (X : ℝ) ^ (1 / 192 : ℝ) := Real.one_lt_rpow hx (by norm_num)
  have hc : 1 < tupleCutoffY X := Nat.lt_ceil.mpr (by simpa using h)
  omega

lemma tupleCutoffY_le (X : ℕ) (hX : 1 ≤ X) :
    (tupleCutoffY X : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 192 : ℝ) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hy := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 192)
  exact Nat.ceil_le_two_mul (by linarith)

lemma tupleCutoffY_log (X : ℕ) (hX : 1 ≤ X) :
    Real.log X ≤ 192 * Real.log (tupleCutoffY X : ℝ) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hh := Real.log_le_log (Real.rpow_pos_of_pos hx (1 / 192 : ℝ))
    (Nat.le_ceil ((X : ℝ) ^ (1 / 192 : ℝ)))
  rw [Real.log_rpow hx] at hh
  change (1 / 192 : ℝ) * Real.log X ≤ Real.log (tupleCutoffY X : ℝ) at hh
  linarith

lemma tupleCutoffR_one_le (X : ℕ) (hX : 2 ≤ X) : 1 ≤ tupleCutoffR X :=
  one_le_pow₀ (by have := tupleCutoffY_two_le X hX; omega)

lemma tupleCutoff_error (X : ℕ) (hX : 2 ≤ X) :
    (tupleCutoffR X : ℝ) ^ 6 + tupleCutoffR X ≤ (2 : ℝ) ^ 97 * (X : ℝ) ^ (1 / 2 : ℝ) := by
  have hx : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hR : (1 : ℝ) ≤ tupleCutoffR X := by exact_mod_cast tupleCutoffR_one_le X hX
  have hRle : (tupleCutoffR X : ℝ) ≤ (tupleCutoffR X : ℝ) ^ 6 := le_self_pow₀ hR (by norm_num)
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (tupleCutoffY X))
    (tupleCutoffY_le X (by omega)) 96
  have hpow' : ((X : ℝ) ^ (1 / 192 : ℝ)) ^ 96 = (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hRpow : (tupleCutoffR X : ℝ) ^ 6 = (tupleCutoffY X : ℝ) ^ 96 := by
    simp only [tupleCutoffR, Nat.cast_pow, ← pow_mul]
  calc
    _ ≤ 2 * (tupleCutoffR X : ℝ) ^ 6 := by linarith
    _ = 2 * (tupleCutoffY X : ℝ) ^ 96 := by rw [hRpow]
    _ ≤ 2 * (2 * (X : ℝ) ^ (1 / 192 : ℝ)) ^ 96 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by rw [mul_pow, hpow']; ring

lemma tuple_denominator_lower (H : Finset ℕ) (hH : H.Nonempty) (X Y R : ℕ)
    (hr : H.card ≤ 4) (hY : 2 ≤ Y) (hR : Y ^ 16 ≤ R) :
    (Real.log (Y : ℝ)) ^ H.card ≤
      (14 * eulerCorrectionConstant) * primePenalty (tupleDiscriminant H) *
        sieveG (tupleSieve H hH X R) R := by
  have hYR : Y ≤ R := (le_self_pow₀ (show 1 ≤ Y by omega) (by norm_num : (16 : ℕ) ≠ 0)).trans hR
  have h := sieveG_log_lower (tupleSieve H hH X R) H.card (tupleDiscriminant H) Y R
    hr (tupleDiscriminant_ne_zero H) hY hR
    (fun p hp hpY hpr hpD => by
      change p ∣ tuplePrimes H R
      exact (prime_dvd_tuplePrimes hp).mpr (mem_tuplePrimeSet.mpr ⟨hp, hpY.trans hYR, hpr, hpD⟩))
    (fun p hp _ _ _ => by
      change tupleNu H.card p = _
      exact tupleNu_prime H.card hp)
  simpa only [primePenalty] using h

def tupleBoundMainConstant : ℝ := 28 * eulerCorrectionConstant * (192 : ℝ) ^ 4

def tupleBoundConstant : ℝ := tupleBoundMainConstant + (2 : ℝ) ^ 97

lemma tupleBoundMainConstant_pos : 0 < tupleBoundMainConstant := by
  have := eulerCorrectionConstant_pos
  unfold tupleBoundMainConstant
  positivity

lemma tupleBoundConstant_pos : 0 < tupleBoundConstant := by
  have := tupleBoundMainConstant_pos
  unfold tupleBoundConstant
  positivity

lemma tuple_sieve_main_bound (H : Finset ℕ) (hH : H.Nonempty) (X : ℕ)
    (hX : 2 ≤ X) (hr : H.card ≤ 4) :
    ((X : ℝ) + 1) / sieveG (tupleSieve H hH X (tupleCutoffR X)) (tupleCutoffR X) ≤
      tupleBoundMainConstant * primePenalty (tupleDiscriminant H) * X /
        (Real.log X) ^ H.card := by
  let Y := tupleCutoffY X
  let R := tupleCutoffR X
  let G := sieveG (tupleSieve H hH X R) R
  let P := primePenalty (tupleDiscriminant H)
  have hY := tupleCutoffY_two_le X hX
  have hR := tupleCutoffR_one_le X hX
  have hG : 0 < G := sieveG_pos _ hR
  have hP : 0 ≤ P := primePenalty_nonneg _
  have he := eulerCorrectionConstant_pos
  have hLX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hLY : 0 ≤ Real.log (Y : ℝ) := Real.log_natCast_nonneg Y
  have hden := tuple_denominator_lower H hH X Y R hr hY (le_refl _)
  change (Real.log (Y : ℝ)) ^ H.card ≤ (14 * eulerCorrectionConstant) * P * G at hden
  have hlogpow : (Real.log (X : ℝ)) ^ H.card ≤ (192 : ℝ) ^ 4 * (Real.log (Y : ℝ)) ^ H.card := by
    calc
      _ ≤ (192 * Real.log (Y : ℝ)) ^ H.card :=
        pow_le_pow_left₀ hLX.le (tupleCutoffY_log X (by omega)) H.card
      _ = (192 : ℝ) ^ H.card * (Real.log (Y : ℝ)) ^ H.card := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 192) hr)
        (pow_nonneg hLY _)
  have hLG : (Real.log (X : ℝ)) ^ H.card ≤
      (14 * eulerCorrectionConstant * (192 : ℝ) ^ 4) * P * G := by
    have h := mul_le_mul_of_nonneg_left hden (show 0 ≤ (192 : ℝ) ^ 4 by positivity)
    calc
      _ ≤ (192 : ℝ) ^ 4 * (Real.log (Y : ℝ)) ^ H.card := hlogpow
      _ ≤ (192 : ℝ) ^ 4 * ((14 * eulerCorrectionConstant) * P * G) := h
      _ = _ := by ring
  have hxplus : (X : ℝ) + 1 ≤ 2 * X := by
    have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    linarith
  change ((X : ℝ) + 1) / G ≤ tupleBoundMainConstant * P * X / (Real.log X) ^ H.card
  apply (div_le_div_iff₀ hG (pow_pos hLX _)).mpr
  calc
    ((X : ℝ) + 1) * (Real.log (X : ℝ)) ^ H.card ≤
        ((X : ℝ) + 1) * ((14 * eulerCorrectionConstant * (192 : ℝ) ^ 4) * P * G) :=
      mul_le_mul_of_nonneg_left hLG (by positivity)
    _ ≤ (2 * X) * ((14 * eulerCorrectionConstant * (192 : ℝ) ^ 4) * P * G) :=
      mul_le_mul_of_nonneg_right hxplus (by positivity)
    _ = (tupleBoundMainConstant * P * X) * G := by unfold tupleBoundMainConstant; ring

/-- A uniform upper bound for prime configurations of two, three, or four shifts. -/
theorem tupleCount_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ H : Finset ℕ,
      2 ≤ H.card → H.card ≤ 4 →
      (tupleCount H X : ℝ) ≤
        C * primePenalty (tupleDiscriminant H) * (X : ℝ) / (Real.log X) ^ H.card +
          C * (X : ℝ) ^ (1 / 2 : ℝ) := by
  refine ⟨tupleBoundConstant, tupleBoundConstant_pos, ?_⟩
  intro X hX H hH2 hH4
  have hH : H.Nonempty := card_pos.mp (by omega)
  have hraw := tupleCount_raw_bound H hH X (tupleCutoffR X) (tupleCutoffR_one_le X hX)
  have hmain := tuple_sieve_main_bound H hH X hX hH4
  have herr := tupleCutoff_error X hX
  have hCmain : tupleBoundMainConstant ≤ tupleBoundConstant := by
    unfold tupleBoundConstant
    exact le_add_of_nonneg_right (by positivity)
  have hCerr : (2 : ℝ) ^ 97 ≤ tupleBoundConstant := by
    unfold tupleBoundConstant
    have := tupleBoundMainConstant_pos
    linarith
  have hP := primePenalty_nonneg (tupleDiscriminant H)
  have hmc : tupleBoundMainConstant * primePenalty (tupleDiscriminant H) * (X : ℝ) /
        (Real.log X) ^ H.card ≤
      tupleBoundConstant * primePenalty (tupleDiscriminant H) * (X : ℝ) / (Real.log X) ^ H.card := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg (Real.log_natCast_nonneg X) _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmain hP) (Nat.cast_nonneg X)
  have hec := mul_le_mul_of_nonneg_right hCerr (Real.rpow_nonneg (Nat.cast_nonneg X) (1 / 2 : ℝ))
  linarith

theorem eventually_tupleCount_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ H : Finset ℕ,
      2 ≤ H.card → H.card ≤ 4 →
      (tupleCount H X : ℝ) ≤
        C * primePenalty (tupleDiscriminant H) * (X : ℝ) / (Real.log X) ^ H.card +
          C * (X : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := tupleCount_uniform_bound
  exact ⟨C, hC, (Filter.eventually_ge_atTop 2).mono (fun X hX => hbound X hX)⟩

end S585
end

end S585Part_TupleBound

/- MomentAlgebra -/

section S585Part_MomentAlgebra

noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace S585

def gapFunction (n : ℕ) : ℝ :=
  ∑ q ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / ((n : ℝ) - q)

def gapTerm (p h : ℕ) : ℝ := if (p - h).Prime then (h : ℝ)⁻¹ else 0

lemma gapTerm_nonneg (p h : ℕ) : 0 ≤ gapTerm p h := by
  unfold gapTerm
  split_ifs <;> positivity

lemma gapTerm_le_one (p h : ℕ) (hh : 1 ≤ h) : gapTerm p h ≤ 1 := by
  unfold gapTerm
  split_ifs
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast hh)
  · norm_num

lemma f_eq_gap_sum (X p : ℕ) (hpX : p ≤ X) :
    gapFunction p = ∑ h ∈ Icc 1 X, gapTerm p h := by
  classical
  unfold gapFunction gapTerm
  rw [← sum_filter]
  refine Finset.sum_bij (fun q _ => p - q) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq, hqp⟩ := mem_filter.mp hq
    have hqp' := mem_range.mp hq
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa only [show p - (p - q) = q by omega] using hqp
  · intro a ha b hb hab
    have ha' := mem_range.mp (mem_filter.mp ha).1
    have hb' := mem_range.mp (mem_filter.mp hb).1
    omega
  · intro h hh
    obtain ⟨hh, hhp⟩ := mem_filter.mp hh
    obtain ⟨hh1, hhX⟩ := mem_Icc.mp hh
    have hhlt : h < p := by have := hhp.two_le; omega
    refine ⟨p - h, mem_filter.mpr ⟨mem_range.mpr (by omega), hhp⟩, ?_⟩
    omega
  · intro q hq
    have hqp := (mem_range.mp (mem_filter.mp hq).1).le
    rw [Nat.cast_sub hqp, one_div]

lemma f_nonneg (p : ℕ) : 0 ≤ gapFunction p := by
  rw [f_eq_gap_sum p p le_rfl]
  exact sum_nonneg (fun h _ => gapTerm_nonneg p h)

lemma abs_sub_one_cube_le {t : ℝ} (ht : 0 ≤ t) : |t - 1|^3 ≤ t^3 + 1 := by
  by_cases h : t ≤ 1
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hp : (-(t - 1)) ^ 3 ≤ (1 : ℝ)^3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith [pow_nonneg ht 3]
  · rw [abs_of_nonneg (by linarith)]
    have hp : (t - 1)^3 ≤ t^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith

lemma mul_self_mul_le {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) :
    a * a * b ≤ a * b := by
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha ha1) hb

lemma cube_sum_bound {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ s, f a ≤ 1) :
    (∑ a ∈ s, f a)^3 ≤
      (∑ a ∈ s, f a) +
      3 * (∑ a ∈ s, ∑ b ∈ s, if a ≠ b then f a * f b else 0) +
      (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s,
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then f a * f b * f c else 0) := by
  classical
  have hp : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      f a * f b * f c ≤
      (if a = b ∧ a = c then f a else 0) +
      (if a = b ∧ a ≠ c then f a * f c else 0) +
      (if a = c ∧ a ≠ b then f a * f b else 0) +
      (if b = c ∧ a ≠ b then f a * f b else 0) +
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then f a * f b * f c else 0) := by
    intro a ha b hb c hc
    by_cases hab : a = b
    · subst b
      by_cases hac : a = c
      · subst c
        simpa using (mul_self_mul_le (hf0 a ha) (hf1 a ha) (hf0 a ha)).trans
          (mul_le_of_le_one_right (hf0 a ha) (hf1 a ha))
      · simpa [hac] using mul_self_mul_le (hf0 a ha) (hf1 a ha) (hf0 c hc)
    · by_cases hac : a = c
      · subst c
        simpa [hab, Ne.symm hab, mul_comm, mul_left_comm, mul_assoc] using
          mul_self_mul_le (hf0 a ha) (hf1 a ha) (hf0 b hb)
      · by_cases hbc : b = c
        · subst c
          simpa [hab, mul_comm, mul_left_comm, mul_assoc] using
            mul_self_mul_le (hf0 b hb) (hf1 b hb) (hf0 a ha)
        · simp [hab, hac, hbc]
  have hsum := sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc =>
    hp a ha b hb c hc
  have hdiag : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s,
      if a = b ∧ a = c then f a else 0) = ∑ a ∈ s, f a := by
    apply sum_congr rfl
    intro a ha
    simp [ite_and, ha]
  have h12 : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s,
      if a = b ∧ a ≠ c then f a * f c else 0) =
      ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then f a * f b else 0 := by
    apply sum_congr rfl
    intro a ha
    simp [ite_and, ha]
  have h13 : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s,
      if a = c ∧ a ≠ b then f a * f b else 0) =
      ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then f a * f b else 0 := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    simp [ite_and, ha]
  have h23 : (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s,
      if b = c ∧ a ≠ b then f a * f b else 0) =
      ∑ a ∈ s, ∑ b ∈ s, if a ≠ b then f a * f b else 0 := by
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    simp [ite_and, hb]
  simp only [sum_add_distrib] at hsum
  rw [hdiag, h12, h13, h23] at hsum
  have hexp : (∑ a ∈ s, f a)^3 =
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a * f b * f c := by
    simp only [pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro c hc
    ring
  rw [hexp]
  linarith

end S585
end

end S585Part_MomentAlgebra

/- GapCounts -/

section S585Part_GapCounts

noncomputable section
open Finset
open scoped BigOperators
namespace S585

def gapCount (X : ℕ) (s : Finset ℕ) : ℕ :=
  (X.primesBelow.filter (fun p => ∀ h ∈ s, (p - h).Prime)).card

def reflectedOffsets (s : Finset ℕ) : Finset ℕ :=
  (insert 0 s).image (fun a => s.sup id - a)

lemma le_gap_sup {s : Finset ℕ} {a : ℕ} (ha : a ∈ insert 0 s) : a ≤ s.sup id := by
  obtain rfl | ha := mem_insert.mp ha
  · exact Nat.zero_le _
  · exact Finset.le_sup (f := id) ha

lemma reflectedOffsets_nonempty (s : Finset ℕ) : (reflectedOffsets s).Nonempty := by
  exact (Finset.insert_nonempty 0 s).image _

lemma reflectedOffsets_card (s : Finset ℕ) (hs : 0 ∉ s) :
    (reflectedOffsets s).card = s.card + 1 := by
  rw [reflectedOffsets, Finset.card_image_of_injOn, Finset.card_insert_of_notMem hs]
  intro a ha b hb hab
  change s.sup id - a = s.sup id - b at hab
  have ha' := le_gap_sup ha
  have hb' := le_gap_sup hb
  omega

lemma tupleDiscriminant_reflect (H : Finset ℕ) (M : ℕ)
    (hM : ∀ a ∈ H, a ≤ M) :
    tupleDiscriminant (H.image (fun a => M - a)) = tupleDiscriminant H := by
  classical
  unfold tupleDiscriminant
  symm
  refine Finset.prod_bij (fun t _ => (M - t.2, M - t.1)) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, hlt⟩ := mem_filter.mp ht
    obtain ⟨ha, hb⟩ := mem_product.mp ht
    have haM := hM _ ha
    have hbM := hM _ hb
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_image.mpr ⟨t.2, hb, rfl⟩,
      mem_image.mpr ⟨t.1, ha, rfl⟩⟩, ?_⟩
    dsimp
    omega
  · intro a ha b hb hab
    obtain ⟨ha, hal⟩ := mem_filter.mp ha
    obtain ⟨hb, hbl⟩ := mem_filter.mp hb
    obtain ⟨ha1, ha2⟩ := mem_product.mp ha
    obtain ⟨hb1, hb2⟩ := mem_product.mp hb
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    have ha1M := hM _ ha1
    have ha2M := hM _ ha2
    have hb1M := hM _ hb1
    have hb2M := hM _ hb2
    apply Prod.ext <;> dsimp at * <;> omega
  · intro t ht
    obtain ⟨ht, hlt⟩ := mem_filter.mp ht
    obtain ⟨ha, hb⟩ := mem_product.mp ht
    obtain ⟨a, ha, hea⟩ := mem_image.mp ha
    obtain ⟨b, hb, heb⟩ := mem_image.mp hb
    have haM := hM _ ha
    have hbM := hM _ hb
    refine ⟨(b,a), mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩, ?_⟩, ?_⟩
    · dsimp
      omega
    · apply Prod.ext <;> dsimp <;> assumption
  · intro t ht
    obtain ⟨ht, hlt⟩ := mem_filter.mp ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have haM := hM _ ha
    have hbM := hM _ hb
    dsimp
    omega

lemma reflectedOffsets_discriminant (s : Finset ℕ) :
    tupleDiscriminant (reflectedOffsets s) = tupleDiscriminant (insert 0 s) := by
  exact tupleDiscriminant_reflect _ _ (fun _ ha => le_gap_sup ha)

lemma gapCount_le_tupleCount (X : ℕ) (s : Finset ℕ) (hs : s.Nonempty) :
    gapCount X s ≤ tupleCount (reflectedOffsets s) X := by
  classical
  unfold gapCount tupleCount
  let M := s.sup id
  have hMm : M ∈ s := by
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup s hs id
    simpa only [M, he, id_eq] using ha
  apply Finset.card_le_card_of_injOn (fun p => p - M - 1)
  · intro p hp
    obtain ⟨hp, hpg⟩ := mem_filter.mp hp
    obtain ⟨hpX, hpp⟩ := Nat.mem_primesBelow.mp hp
    have hpM := (hpg M hMm).two_le
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by dsimp; omega), ?_⟩
    intro h hh
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hh
    have haM : a ≤ M := le_gap_sup ha
    have he : p - M - 1 + 1 + (s.sup id - a) = p - a := by
      change p - M - 1 + 1 + (M - a) = p - a
      omega
    rw [he]
    obtain rfl | ha := mem_insert.mp ha
    · simpa using hpp
    · exact hpg a ha
  · intro p hp q hq he
    change p - M - 1 = q - M - 1 at he
    have hpM := ((mem_filter.mp hp).2 M hMm).two_le
    have hqM := ((mem_filter.mp hq).2 M hMm).two_le
    omega

end S585
end

end S585Part_GapCounts

/- MomentSums -/

section S585Part_MomentSums

noncomputable section
open Finset
open scoped BigOperators
namespace S585

lemma gapTerm_prod (p : ℕ) (s : Finset ℕ) :
    (∏ h ∈ s, gapTerm p h) =
      if ∀ h ∈ s, (p-h).Prime then ∏ h ∈ s, (h : ℝ)⁻¹ else 0 := by
  classical
  by_cases hp : ∀ h ∈ s, (p-h).Prime
  · rw [if_pos hp]
    exact prod_congr rfl (fun h hh => by simp [gapTerm, hp h hh])
  · rw [if_neg hp]
    push_neg at hp
    obtain ⟨h, hh, hnp⟩ := hp
    exact prod_eq_zero hh (by simp [gapTerm, hnp])

lemma sum_gapTerm_prod (X : ℕ) (s : Finset ℕ) :
    (∑ p ∈ X.primesBelow, ∏ h ∈ s, gapTerm p h) =
      (∏ h ∈ s, (h : ℝ)⁻¹) * (gapCount X s : ℝ) := by
  classical
  simp_rw [gapTerm_prod]
  rw [← sum_filter]
  simp [gapCount, mul_comm]

lemma sum_gapTerm_single (X a : ℕ) :
    (∑ p ∈ X.primesBelow, gapTerm p a) = (gapCount X {a} : ℝ) / (a : ℝ) := by
  simpa [div_eq_mul_inv, mul_comm] using sum_gapTerm_prod X {a}

lemma sum_gapTerm_pair (X a b : ℕ) (hab : a ≠ b) :
    (∑ p ∈ X.primesBelow, gapTerm p a * gapTerm p b) =
      (gapCount X {a,b} : ℝ) / ((a : ℝ) * b) := by
  simpa [hab, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
    sum_gapTerm_prod X {a,b}

lemma sum_gapTerm_triple (X a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ p ∈ X.primesBelow, gapTerm p a * gapTerm p b * gapTerm p c) =
      (gapCount X {a,b,c} : ℝ) / ((a : ℝ) * b * c) := by
  simpa [hab, hac, hbc, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using
    sum_gapTerm_prod X {a,b,c}

def gapSum1 (X : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 X, (gapCount X {a} : ℝ) / (a : ℝ)

def gapSum2 (X : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
    if a ≠ b then (gapCount X {a,b} : ℝ) / ((a : ℝ) * b) else 0

def gapSum3 (X : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, ∑ c ∈ Icc 1 X,
    if a ≠ b ∧ a ≠ c ∧ b ≠ c then
      (gapCount X {a,b,c} : ℝ) / ((a : ℝ) * b * c) else 0

lemma prime_cube_sum_le_gapSums (X : ℕ) :
    (∑ p ∈ X.primesBelow, gapFunction p ^ 3) ≤ gapSum1 X + 3 * gapSum2 X + gapSum3 X := by
  classical
  have hpoint : ∀ p ∈ X.primesBelow, gapFunction p ^ 3 ≤
      (∑ a ∈ Icc 1 X, gapTerm p a) +
      3 * (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
        if a ≠ b then gapTerm p a * gapTerm p b else 0) +
      (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, ∑ c ∈ Icc 1 X,
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then
          gapTerm p a * gapTerm p b * gapTerm p c else 0) := by
    intro p hp
    rw [f_eq_gap_sum X p (Nat.mem_primesBelow.mp hp).1.le]
    exact cube_sum_bound _ _ (fun a _ => gapTerm_nonneg p a)
      (fun a ha => gapTerm_le_one p a (mem_Icc.mp ha).1)
  have h1 : (∑ p ∈ X.primesBelow, ∑ a ∈ Icc 1 X, gapTerm p a) = gapSum1 X := by
    rw [sum_comm]
    exact sum_congr rfl (fun a _ => sum_gapTerm_single X a)
  have h2 : (∑ p ∈ X.primesBelow, ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
      if a ≠ b then gapTerm p a * gapTerm p b else 0) = gapSum2 X := by
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    apply sum_congr rfl
    intro b hb
    by_cases hab : a ≠ b
    · simp only [if_pos hab]
      exact sum_gapTerm_pair X a b hab
    · simp [hab]
  have h3 : (∑ p ∈ X.primesBelow, ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
      ∑ c ∈ Icc 1 X, if a ≠ b ∧ a ≠ c ∧ b ≠ c then
        gapTerm p a * gapTerm p b * gapTerm p c else 0) = gapSum3 X := by
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    apply sum_congr rfl
    intro b hb
    rw [sum_comm]
    apply sum_congr rfl
    intro c hc
    by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · simp only [if_pos h]
      exact sum_gapTerm_triple X a b c h.1 h.2.1 h.2.2
    · simp [h]
  have h := sum_le_sum hpoint
  simp only [sum_add_distrib, ← Finset.mul_sum] at h
  rwa [h1, h2, h3] at h

end S585
end

end S585Part_MomentSums

/- GapPenalty -/

section S585Part_GapPenalty

noncomputable section

open Finset
open scoped BigOperators

namespace S585

private lemma primePenalty_zero : primePenalty 0 = 1 := by simp [primePenalty]

private lemma primePenalty_one : primePenalty 1 = 1 := by simp [primePenalty]

lemma primePenalty_le_of_primeFactors_subset {m n : ℕ}
    (h : m.primeFactors ⊆ n.primeFactors) : primePenalty m ≤ primePenalty n := by
  unfold primePenalty
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro p _
    positivity
  · intro p _ _
    have : (0 : ℝ) ≤ 4 / p := by positivity
    linarith

private def penaltyPad (n : ℕ) : ℕ := if n = 0 then 1 else n

private lemma penaltyPad_pos (n : ℕ) : 0 < penaltyPad n := by
  unfold penaltyPad
  split_ifs with h
  · exact zero_lt_one
  · omega

private lemma primePenalty_pad (n : ℕ) : primePenalty (penaltyPad n) = primePenalty n := by
  unfold penaltyPad
  split_ifs with h
  · subst n
    rw [primePenalty_one, primePenalty_zero]
  · rfl

/-- It suffices to include every positive pair difference in a finite list of factors.
Zero entries in the list are harmless because their penalty is one. -/
lemma primePenalty_discriminant_le (H S : Finset ℕ)
    (hS : ∀ a ∈ H, ∀ b ∈ H, a < b → b - a ∈ S) :
    primePenalty (tupleDiscriminant H) ≤ ∏ n ∈ S, primePenalty n := by
  let Q := ∏ n ∈ S, penaltyPad n
  have hQ : Q ≠ 0 := (Finset.prod_pos (fun n _ => penaltyPad_pos n)).ne'
  have hsub : (tupleDiscriminant H).primeFactors ⊆ Q.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpD := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨t, ht, hpt⟩ := (hpp.prime.dvd_finsetProd_iff
      (fun t : ℕ × ℕ => t.2 - t.1)).mp hpD
    obtain ⟨htH, hlt⟩ := mem_filter.mp ht
    obtain ⟨ha, hb⟩ := mem_product.mp htH
    have hnS := hS t.1 ha t.2 hb hlt
    have hn0 : t.2 - t.1 ≠ 0 := (Nat.sub_pos_of_lt hlt).ne'
    have hpd : p ∣ penaltyPad (t.2 - t.1) := by
      simpa [penaltyPad, hn0] using hpt
    exact Nat.mem_primeFactors.mpr ⟨hpp,
      hpd.trans (Finset.dvd_prod_of_mem penaltyPad hnS), hQ⟩
  calc
    primePenalty (tupleDiscriminant H) ≤ primePenalty Q :=
      primePenalty_le_of_primeFactors_subset hsub
    _ ≤ ∏ n ∈ S, primePenalty (penaltyPad n) := primePenalty_prod_le S penaltyPad
    _ = ∏ n ∈ S, primePenalty n := by simp only [primePenalty_pad]

private def gapFactors (a b c : ℕ) : Finset ℕ :=
  [a, b, c, Nat.dist a b, Nat.dist a c, Nat.dist b c].toFinset

private lemma difference_mem_gapFactors (a b c u v : ℕ)
    (hu : u ∈ ({0, a, b, c} : Finset ℕ))
    (hv : v ∈ ({0, a, b, c} : Finset ℕ)) (huv : u < v) :
    v - u ∈ gapFactors a b c := by
  have huv' := huv.le
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;>
    simp_all [gapFactors, Nat.dist_eq_sub_of_le, Nat.dist_eq_sub_of_le_right]

private lemma gapFactors_nonempty (a b c : ℕ) : (gapFactors a b c).Nonempty := by
  exact ⟨a, by simp [gapFactors]⟩

private lemma gapFactors_card (a b c : ℕ) : (gapFactors a b c).card ≤ 6 := by
  simpa [gapFactors] using
    (List.toFinset_card_le (l := [a, b, c, Nat.dist a b, Nat.dist a c, Nat.dist b c]))

lemma prod_le_sum_sixth {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (hcard : s.card ≤ 6)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 1 ≤ w i) :
    (∏ i ∈ s, w i) ≤ ∑ i ∈ s, (w i) ^ 6 := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s w hs
  calc
    (∏ i ∈ s, w i) ≤ ∏ _i ∈ s, w a :=
      Finset.prod_le_prod (fun i hi => zero_le_one.trans (hw i hi)) hmax
    _ = (w a) ^ s.card := by simp
    _ ≤ (w a) ^ 6 := pow_le_pow_right₀ (hw a ha) hcard
    _ ≤ ∑ i ∈ s, (w i) ^ 6 :=
      Finset.single_le_sum (fun i hi => pow_nonneg (zero_le_one.trans (hw i hi)) 6) ha

private lemma sum_list_toFinset_le (l : List ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ l.toFinset, f n) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      exact ih.trans (by linarith [hf a])
    · rw [Finset.sum_insert ha]
      linarith

lemma gapPenalty_three_pointwise (a b c : ℕ) :
    primePenalty (tupleDiscriminant ({0, a, b, c} : Finset ℕ)) ≤
      primePenalty a ^ 6 + primePenalty b ^ 6 + primePenalty c ^ 6 +
      primePenalty (Nat.dist a b) ^ 6 + primePenalty (Nat.dist a c) ^ 6 +
      primePenalty (Nat.dist b c) ^ 6 := by
  have h1 := primePenalty_discriminant_le ({0, a, b, c} : Finset ℕ) (gapFactors a b c)
    (fun u hu v hv huv => difference_mem_gapFactors a b c u v hu hv huv)
  have h2 := prod_le_sum_sixth (gapFactors a b c) (gapFactors_nonempty a b c)
    (gapFactors_card a b c) primePenalty (fun n _ => one_le_primePenalty n)
  have h3 := sum_list_toFinset_le
    [a, b, c, Nat.dist a b, Nat.dist a c, Nat.dist b c]
    (fun n => primePenalty n ^ 6) (fun n => pow_nonneg (primePenalty_nonneg n) 6)
  exact (h1.trans h2).trans (by simpa [gapFactors, add_assoc] using h3)

lemma gapPenalty_one_pointwise (a : ℕ) :
    primePenalty (tupleDiscriminant ({0, a} : Finset ℕ)) ≤ 3 * primePenalty a ^ 6 + 3 := by
  have h := gapPenalty_three_pointwise a a a
  simp only [Finset.pair_eq_singleton, Nat.dist_self,
    primePenalty_zero, one_pow] at h
  linarith

lemma gapPenalty_two_pointwise (a b : ℕ) :
    primePenalty (tupleDiscriminant ({0, a, b} : Finset ℕ)) ≤
      primePenalty a ^ 6 + 2 * primePenalty b ^ 6 +
      2 * primePenalty (Nat.dist a b) ^ 6 + 1 := by
  have h := gapPenalty_three_pointwise a b b
  simp only [Finset.pair_eq_singleton, Nat.dist_self, primePenalty_zero, one_pow] at h
  linarith

private lemma sum_tensor_two (I : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ a ∈ I, ∑ b ∈ I, f a * g b) = (∑ a ∈ I, f a) * (∑ b ∈ I, g b) := by
  rw [Finset.sum_mul_sum]

private lemma sum_tensor_three (I : Finset ℕ) (f g h : ℕ → ℝ) :
    (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, f a * g b * h c) =
      (∑ a ∈ I, f a) * (∑ b ∈ I, g b) * (∑ c ∈ I, h c) := by
  symm
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma sum_pair_extend (I : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, f a b * g c) =
      (∑ a ∈ I, ∑ b ∈ I, f a b) * (∑ c ∈ I, g c) := by
  symm
  simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma weighted_one_identity (I : Finset ℕ) (w u : ℕ → ℝ) :
    (∑ a ∈ I, (3 * u a + 3) * w a) =
      3 * (∑ a ∈ I, u a * w a) + 3 * ∑ a ∈ I, w a := by
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma weighted_two_identity (I : Finset ℕ) (w u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) :
    (∑ a ∈ I, ∑ b ∈ I, (u a + 2 * u b + 2 * v a b + 1) * w a * w b) =
      3 * (∑ a ∈ I, u a * w a) * (∑ a ∈ I, w a) +
      2 * (∑ a ∈ I, ∑ b ∈ I, v a b * w a * w b) + (∑ a ∈ I, w a) ^ 2 := by
  have h1 : (∑ a ∈ I, ∑ b ∈ I, u a * w a * w b) =
      (∑ a ∈ I, u a * w a) * (∑ a ∈ I, w a) :=
    sum_tensor_two I (fun a => u a * w a) w
  have h2 : (∑ a ∈ I, ∑ b ∈ I, u b * w a * w b) =
      (∑ a ∈ I, u a * w a) * (∑ a ∈ I, w a) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      sum_tensor_two I w (fun a => u a * w a)
  have h0 : (∑ a ∈ I, ∑ b ∈ I, w a * w b) = (∑ a ∈ I, w a) ^ 2 := by
    simpa only [pow_two] using sum_tensor_two I w w
  have hpoint (a b : ℕ) : (u a + 2 * u b + 2 * v a b + 1) * w a * w b =
      u a * w a * w b + u b * w a * w b + u b * w a * w b +
      v a b * w a * w b + v a b * w a * w b + w a * w b := by ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [h1, h2, h0]
  ring

private lemma weighted_three_identity (I : Finset ℕ) (w u : ℕ → ℝ)
    (v : ℕ → ℕ → ℝ) :
    (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I,
      (u a + u b + u c + v a b + v a c + v b c) * w a * w b * w c) =
      3 * (∑ a ∈ I, u a * w a) * (∑ a ∈ I, w a) ^ 2 +
      3 * (∑ a ∈ I, ∑ b ∈ I, v a b * w a * w b) * (∑ a ∈ I, w a) := by
  have h1 : (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, u a * w a * w b * w c) =
      (∑ a ∈ I, u a * w a) * (∑ a ∈ I, w a) ^ 2 := by
    simpa only [pow_two, mul_assoc] using sum_tensor_three I (fun a => u a * w a) w w
  have h2 : (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, u b * w a * w b * w c) =
      (∑ a ∈ I, u a * w a) * (∑ a ∈ I, w a) ^ 2 := by
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using
      sum_tensor_three I w (fun a => u a * w a) w
  have h3 : (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, u c * w a * w b * w c) =
      (∑ a ∈ I, u a * w a) * (∑ a ∈ I, w a) ^ 2 := by
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using
      sum_tensor_three I w w (fun a => u a * w a)
  have h12 : (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, v a b * w a * w b * w c) =
      (∑ a ∈ I, ∑ b ∈ I, v a b * w a * w b) * (∑ a ∈ I, w a) :=
    sum_pair_extend I (fun a b => v a b * w a * w b) w
  have h13 : (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, v a c * w a * w b * w c) =
      (∑ a ∈ I, ∑ b ∈ I, v a b * w a * w b) * (∑ a ∈ I, w a) := by
    calc
      _ = ∑ a ∈ I, ∑ c ∈ I, ∑ b ∈ I, v a c * w a * w b * w c := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          sum_pair_extend I (fun a b => v a b * w a * w b) w
  have h23 : (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, v b c * w a * w b * w c) =
      (∑ a ∈ I, ∑ b ∈ I, v a b * w a * w b) * (∑ a ∈ I, w a) := by
    calc
      _ = ∑ b ∈ I, ∑ a ∈ I, ∑ c ∈ I, v b c * w a * w b * w c :=
        Finset.sum_comm
      _ = ∑ b ∈ I, ∑ c ∈ I, ∑ a ∈ I, v b c * w a * w b * w c := by
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_comm
      _ = _ := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          sum_pair_extend I (fun a b => v a b * w a * w b) w
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [h1, h2, h3, h12, h13, h23]
  ring

/-- Harmonic-weighted discriminant penalties for one, two and three gaps.
The summation variables need not be distinct. -/
theorem exists_gapPenalty_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
      (∑ a ∈ Icc 1 X,
        primePenalty (tupleDiscriminant ({0, a} : Finset ℕ)) / (a : ℝ)) ≤
          K * (1 + Real.log X) ∧
      (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
        primePenalty (tupleDiscriminant ({0, a, b} : Finset ℕ)) /
          ((a : ℝ) * (b : ℝ))) ≤ K * (1 + Real.log X) ^ 2 ∧
      (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, ∑ c ∈ Icc 1 X,
        primePenalty (tupleDiscriminant ({0, a, b, c} : Finset ℕ)) /
          ((a : ℝ) * (b : ℝ) * (c : ℝ))) ≤ K * (1 + Real.log X) ^ 3 := by
  obtain ⟨Ks, hKs, hsingle⟩ := exists_primePenalty_weighted_bound
  obtain ⟨Kp, hKp, hpair⟩ := exists_primePenalty_full_pair_bound
  let K : ℝ := 6 * (Ks + Kp + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro X hX
  let I := Icc 1 X
  let L : ℝ := 1 + Real.log X
  let H : ℝ := ∑ a ∈ I, 1 / (a : ℝ)
  let A : ℝ := ∑ a ∈ I, primePenalty a ^ 6 / (a : ℝ)
  let B : ℝ := ∑ a ∈ I, ∑ b ∈ I,
    primePenalty (Nat.dist a b) ^ 6 / ((a : ℝ) * (b : ℝ))
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hH : 0 ≤ H := Finset.sum_nonneg (fun a _ => by positivity)
  have hHL : H ≤ L := sum_reciprocal_le_log X
  have hAL : A ≤ Ks * L := hsingle X hX
  have hBL : B ≤ Kp * L ^ 2 := hpair X hX
  have hHsq : H ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hH hHL 2
  have hAH : A * H ≤ Ks * L ^ 2 := by
    calc
      A * H ≤ (Ks * L) * L :=
        mul_le_mul hAL hHL hH (mul_nonneg hKs.le hL)
      _ = Ks * L ^ 2 := by ring
  have hAHsq : A * H ^ 2 ≤ Ks * L ^ 3 := by
    calc
      A * H ^ 2 ≤ (Ks * L) * L ^ 2 :=
        mul_le_mul hAL hHsq (sq_nonneg H) (mul_nonneg hKs.le hL)
      _ = Ks * L ^ 3 := by ring
  have hBH : B * H ≤ Kp * L ^ 3 := by
    calc
      B * H ≤ (Kp * L ^ 2) * L :=
        mul_le_mul hBL hHL hH (mul_nonneg hKp.le (sq_nonneg L))
      _ = Kp * L ^ 3 := by ring
  have hone :
      (∑ a ∈ I, primePenalty (tupleDiscriminant ({0, a} : Finset ℕ)) / (a : ℝ)) ≤
        3 * A + 3 * H := by
    calc
      _ ≤ ∑ a ∈ I, (3 * primePenalty a ^ 6 + 3) * (a : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro a _
        simpa only [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_right (gapPenalty_one_pointwise a)
            (by positivity : 0 ≤ (a : ℝ)⁻¹)
      _ = 3 * A + 3 * H := by
        simpa [A, H, div_eq_mul_inv] using
          weighted_one_identity I (fun a => (a : ℝ)⁻¹) (fun a => primePenalty a ^ 6)
  have htwo :
      (∑ a ∈ I, ∑ b ∈ I,
        primePenalty (tupleDiscriminant ({0, a, b} : Finset ℕ)) /
          ((a : ℝ) * (b : ℝ))) ≤ 3 * A * H + 2 * B + H ^ 2 := by
    calc
      _ ≤ ∑ a ∈ I, ∑ b ∈ I,
          (primePenalty a ^ 6 + 2 * primePenalty b ^ 6 +
            2 * primePenalty (Nat.dist a b) ^ 6 + 1) * (a : ℝ)⁻¹ * (b : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        have h := div_le_div_of_nonneg_right (gapPenalty_two_pointwise a b)
          (by positivity : 0 ≤ (a : ℝ) * (b : ℝ))
        simpa [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using h
      _ = 3 * A * H + 2 * B + H ^ 2 := by
        simpa [A, B, H, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
          weighted_two_identity I (fun a => (a : ℝ)⁻¹) (fun a => primePenalty a ^ 6)
            (fun a b => primePenalty (Nat.dist a b) ^ 6)
  have hthree :
      (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I,
        primePenalty (tupleDiscriminant ({0, a, b, c} : Finset ℕ)) /
          ((a : ℝ) * (b : ℝ) * (c : ℝ))) ≤ 3 * A * H ^ 2 + 3 * B * H := by
    calc
      _ ≤ ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I,
          (primePenalty a ^ 6 + primePenalty b ^ 6 + primePenalty c ^ 6 +
            primePenalty (Nat.dist a b) ^ 6 + primePenalty (Nat.dist a c) ^ 6 +
            primePenalty (Nat.dist b c) ^ 6) * (a : ℝ)⁻¹ * (b : ℝ)⁻¹ * (c : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        apply Finset.sum_le_sum
        intro c _
        have h := div_le_div_of_nonneg_right (gapPenalty_three_pointwise a b c)
          (by positivity : 0 ≤ (a : ℝ) * (b : ℝ) * (c : ℝ))
        simpa [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using h
      _ = 3 * A * H ^ 2 + 3 * B * H := by
        simpa [A, B, H, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
          weighted_three_identity I (fun a => (a : ℝ)⁻¹) (fun a => primePenalty a ^ 6)
            (fun a b => primePenalty (Nat.dist a b) ^ 6)
  refine ⟨hone.trans ?_, htwo.trans ?_, hthree.trans ?_⟩
  · change 3 * A + 3 * H ≤ K * L
    calc
      3 * A + 3 * H ≤ (3 * Ks + 3) * L := by nlinarith only [hAL, hHL]
      _ ≤ K * L := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hL
  · change 3 * A * H + 2 * B + H ^ 2 ≤ K * L ^ 2
    calc
      3 * A * H + 2 * B + H ^ 2 ≤ (3 * Ks + 2 * Kp + 1) * L ^ 2 := by
        nlinarith only [hAH, hBL, hHsq]
      _ ≤ K * L ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (sq_nonneg L)
  · change 3 * A * H ^ 2 + 3 * B * H ≤ K * L ^ 3
    calc
      3 * A * H ^ 2 + 3 * B * H ≤ (3 * Ks + 3 * Kp) * L ^ 3 := by
        nlinarith only [hAHsq, hBH]
      _ ≤ K * L ^ 3 := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (pow_nonneg hL 3)

end S585
end

end S585Part_GapPenalty

/- MomentBounds -/

section S585Part_MomentBounds

noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace S585

def HasGapCountBound (C : ℝ) (X : ℕ) : Prop :=
  ∀ s : Finset ℕ, s.Nonempty → 0 ∉ s → s.card ≤ 3 →
    (gapCount X s : ℝ) ≤
      C * primePenalty (tupleDiscriminant (insert 0 s)) * X / (Real.log X) ^ (s.card + 1) +
        C * (X : ℝ) ^ (1 / 2 : ℝ)

lemma gapCount_bound_of_tuple_bound (C : ℝ) (X : ℕ)
    (h : ∀ H : Finset ℕ, 2 ≤ H.card → H.card ≤ 4 →
      (tupleCount H X : ℝ) ≤
        C * primePenalty (tupleDiscriminant H) * X / (Real.log X) ^ H.card +
          C * (X : ℝ) ^ (1 / 2 : ℝ)) : HasGapCountBound C X := by
  intro s hs hs0 hs3
  have hc := reflectedOffsets_card s hs0
  have hs1 : 1 ≤ s.card := card_pos.mpr hs
  have hb := h (reflectedOffsets s) (by omega) (by omega)
  have hcount : (gapCount X s : ℝ) ≤ (tupleCount (reflectedOffsets s) X : ℝ) := by
    exact_mod_cast gapCount_le_tupleCount X s hs
  exact hcount.trans (by simpa only [hc, reflectedOffsets_discriminant] using hb)

lemma reciprocal_pair_sum (X : ℕ) :
    (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, 1 / ((a : ℝ) * b)) =
      (∑ a ∈ Icc 1 X, 1 / (a : ℝ)) ^ 2 := by
  rw [pow_two, sum_mul_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

lemma reciprocal_triple_sum (X : ℕ) :
    (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, ∑ c ∈ Icc 1 X, 1 / ((a : ℝ) * b * c)) =
      (∑ a ∈ Icc 1 X, 1 / (a : ℝ)) ^ 3 := by
  rw [pow_succ, reciprocal_pair_sum X |>.symm, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [sum_mul]
  apply sum_congr rfl
  intro b hb
  rw [mul_sum]
  apply sum_congr rfl
  intro c hc
  simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_assoc]

lemma gapSum1_raw (C : ℝ) (X : ℕ) (_hC : 0 ≤ C) (hgap : HasGapCountBound C X) :
    gapSum1 X ≤
      (C * X / (Real.log X) ^ 2) *
        (∑ a ∈ Icc 1 X, primePenalty (tupleDiscriminant ({0,a} : Finset ℕ)) / (a : ℝ)) +
      C * (X : ℝ) ^ (1 / 2 : ℝ) * (∑ a ∈ Icc 1 X, 1 / (a : ℝ)) := by
  have hpoint (a : ℕ) (ha : a ∈ Icc 1 X) :
      (gapCount X {a} : ℝ) / (a : ℝ) ≤
        (C * X / (Real.log X) ^ 2) * (primePenalty (tupleDiscriminant ({0,a} : Finset ℕ)) / (a : ℝ)) +
          C * (X : ℝ) ^ (1 / 2 : ℝ) * (1 / (a : ℝ)) := by
    have ha1 := (mem_Icc.mp ha).1
    have hb := hgap {a} (singleton_nonempty _) (by simp; omega) (by simp)
    simp only [card_singleton, Nat.reduceAdd] at hb
    calc
      _ ≤ (C * primePenalty (tupleDiscriminant ({0,a} : Finset ℕ)) * X / (Real.log X) ^ 2 +
          C * (X : ℝ) ^ (1 / 2 : ℝ)) / (a : ℝ) :=
        div_le_div_of_nonneg_right hb (Nat.cast_nonneg a)
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have h := sum_le_sum hpoint
  simpa only [gapSum1, sum_add_distrib, ← mul_sum] using h

lemma gapSum2_raw (C : ℝ) (X : ℕ) (hC : 0 ≤ C) (hgap : HasGapCountBound C X) :
    gapSum2 X ≤
      (C * X / (Real.log X) ^ 3) *
        (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X,
          primePenalty (tupleDiscriminant ({0,a,b} : Finset ℕ)) / ((a : ℝ) * b)) +
      C * (X : ℝ) ^ (1 / 2 : ℝ) * (∑ a ∈ Icc 1 X, 1 / (a : ℝ)) ^ 2 := by
  classical
  have hpoint (a : ℕ) (ha : a ∈ Icc 1 X) (b : ℕ) (hb : b ∈ Icc 1 X) :
      (if a ≠ b then (gapCount X {a,b} : ℝ) / ((a : ℝ) * b) else 0) ≤
        (C * X / (Real.log X) ^ 3) *
          (primePenalty (tupleDiscriminant ({0,a,b} : Finset ℕ)) / ((a : ℝ) * b)) +
          C * (X : ℝ) ^ (1 / 2 : ℝ) * (1 / ((a : ℝ) * b)) := by
    have ha1 := (mem_Icc.mp ha).1
    have hb1 := (mem_Icc.mp hb).1
    by_cases hab : a ≠ b
    · rw [if_pos hab]
      have hh := hgap {a,b} (by simp) (by simp; omega) (by simp [hab])
      simp only [card_insert_of_notMem (show a ∉ ({b} : Finset ℕ) by simpa), card_singleton,
        Nat.reduceAdd] at hh
      calc
        _ ≤ (C * primePenalty (tupleDiscriminant ({0,a,b} : Finset ℕ)) * X / (Real.log X) ^ 3 +
            C * (X : ℝ) ^ (1 / 2 : ℝ)) / ((a : ℝ) * b) :=
          div_le_div_of_nonneg_right hh (by positivity)
        _ = _ := by simp only [div_eq_mul_inv]; ring
    · rw [if_neg hab]
      have := primePenalty_nonneg (tupleDiscriminant ({0,a,b} : Finset ℕ))
      have := Real.log_natCast_nonneg X
      positivity
  have h := sum_le_sum (fun a ha => sum_le_sum (hpoint a ha))
  simpa only [gapSum2, sum_add_distrib, ← mul_sum, reciprocal_pair_sum] using h

lemma gapSum3_raw (C : ℝ) (X : ℕ) (hC : 0 ≤ C) (hgap : HasGapCountBound C X) :
    gapSum3 X ≤
      (C * X / (Real.log X) ^ 4) *
        (∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, ∑ c ∈ Icc 1 X,
          primePenalty (tupleDiscriminant ({0,a,b,c} : Finset ℕ)) / ((a : ℝ) * b * c)) +
      C * (X : ℝ) ^ (1 / 2 : ℝ) * (∑ a ∈ Icc 1 X, 1 / (a : ℝ)) ^ 3 := by
  classical
  have hpoint (a : ℕ) (ha : a ∈ Icc 1 X) (b : ℕ) (hb : b ∈ Icc 1 X)
      (c : ℕ) (hc : c ∈ Icc 1 X) :
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then (gapCount X {a,b,c} : ℝ) / ((a : ℝ) * b * c) else 0) ≤
        (C * X / (Real.log X) ^ 4) *
          (primePenalty (tupleDiscriminant ({0,a,b,c} : Finset ℕ)) / ((a : ℝ) * b * c)) +
          C * (X : ℝ) ^ (1 / 2 : ℝ) * (1 / ((a : ℝ) * b * c)) := by
    have ha1 := (mem_Icc.mp ha).1
    have hb1 := (mem_Icc.mp hb).1
    have hc1 := (mem_Icc.mp hc).1
    by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · rw [if_pos hdist]
      have hh := hgap {a,b,c} (by simp) (by simp; omega) (by simp [hdist.1, hdist.2.1, hdist.2.2])
      have hcard : ({a,b,c} : Finset ℕ).card = 3 := by simp [hdist.1, hdist.2.1, hdist.2.2]
      rw [hcard] at hh
      calc
        _ ≤ (C * primePenalty (tupleDiscriminant ({0,a,b,c} : Finset ℕ)) * X / (Real.log X) ^ 4 +
            C * (X : ℝ) ^ (1 / 2 : ℝ)) / ((a : ℝ) * b * c) :=
          div_le_div_of_nonneg_right hh (by positivity)
        _ = _ := by simp only [div_eq_mul_inv]; ring
    · rw [if_neg hdist]
      have := primePenalty_nonneg (tupleDiscriminant ({0,a,b,c} : Finset ℕ))
      have := Real.log_natCast_nonneg X
      positivity
  have h := sum_le_sum (fun a ha => sum_le_sum (fun b hb => sum_le_sum (hpoint a ha b hb)))
  simpa only [gapSum3, sum_add_distrib, ← mul_sum, reciprocal_triple_sum] using h

lemma moment_main_scalar (C K x l : ℝ) (k : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hx : 0 ≤ x) (hl : 1 ≤ l) :
    (C * x / l ^ (k + 1)) * (K * (1 + l) ^ k) ≤
      ((2 : ℝ) ^ k * C * K) * x / l := by
  have hl0 : 0 < l := by linarith
  have hp : (1 + l) ^ k ≤ (2 * l) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
  calc
    _ ≤ (C * x / l ^ (k + 1)) * (K * (2 * l) ^ k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hK) (by positivity)
    _ = _ := by
      rw [mul_pow, pow_succ]
      field_simp [hl0.ne']

lemma weighted_moment_scalar (C K x l S P : ℝ) (k : ℕ) (hk : k ≤ 3)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hx : 0 ≤ x) (hl : 1 ≤ l)
    (hS0 : 0 ≤ S) (hS : S ≤ 1 + l) (hP : P ≤ K * (1 + l) ^ k) :
    (C * x / l ^ (k + 1)) * P + C * x ^ (1 / 2 : ℝ) * S ^ k ≤
      ((2 : ℝ) ^ k * C * K) * x / l + C * x ^ (1 / 2 : ℝ) * (1 + l) ^ 3 := by
  have hl0 : 0 < l := by linarith
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hP (by positivity)).trans (moment_main_scalar C K x l k hC hK hx hl)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_left₀ hS0 hS k).trans
      (pow_le_pow_right₀ (show 1 ≤ 1 + l by linarith) hk)

/-- The uncentered third moment over primes is bounded by its sieve main term and a power-saving error. -/
theorem exists_eventual_prime_cube_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ X.primesBelow, gapFunction p ^ 3) ≤
        A * (X : ℝ) / Real.log X +
          A * (X : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log X) ^ 3 := by
  obtain ⟨C, hC, htuple⟩ := tupleCount_uniform_bound
  obtain ⟨K, hK, hpenalty⟩ := exists_gapPenalty_bounds
  let A : ℝ := 22 * C * (K + 1)
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  have hcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ X : ℕ in atTop, (1 : ℝ) ≤ Real.log X :=
    (Real.tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop 1)
  filter_upwards [hlog, eventually_ge_atTop (2 : ℕ)] with X hlogX hX
  have hgap := gapCount_bound_of_tuple_bound C X (htuple X hX)
  obtain ⟨hp1, hp2, hp3⟩ := hpenalty X (by omega)
  let S : ℝ := ∑ a ∈ Icc 1 X, 1 / (a : ℝ)
  let U : ℝ := (X : ℝ) / Real.log X
  let V : ℝ := (X : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log X) ^ 3
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hS : S ≤ 1 + Real.log X := sum_reciprocal_le_log X
  have hb1 := weighted_moment_scalar C K (X : ℝ) (Real.log X) S _ 1
    (by norm_num) hC.le hK.le (Nat.cast_nonneg X) hlogX hS0 hS
    (by simpa only [pow_one] using hp1)
  have hb2 := weighted_moment_scalar C K (X : ℝ) (Real.log X) S _ 2
    (by norm_num) hC.le hK.le (Nat.cast_nonneg X) hlogX hS0 hS hp2
  have hb3 := weighted_moment_scalar C K (X : ℝ) (Real.log X) S _ 3
    (by norm_num) hC.le hK.le (Nat.cast_nonneg X) hlogX hS0 hS hp3
  norm_num only [Nat.reduceAdd, pow_one] at hb1 hb2 hb3
  have h1 := (gapSum1_raw C X hC.le hgap).trans hb1
  have h2 := (gapSum2_raw C X hC.le hgap).trans hb2
  have h3 := (gapSum3_raw C X hC.le hgap).trans hb3
  have h1' : gapSum1 X ≤ 2 * C * K * U + C * V := by
    simpa only [U, V, div_eq_mul_inv, mul_assoc] using h1
  have h2' : gapSum2 X ≤ 4 * C * K * U + C * V := by
    simpa only [U, V, div_eq_mul_inv, mul_assoc] using h2
  have h3' : gapSum3 X ≤ 8 * C * K * U + C * V := by
    simpa only [U, V, div_eq_mul_inv, mul_assoc] using h3
  have hsum : (∑ p ∈ X.primesBelow, gapFunction p ^ 3) ≤ 22 * C * K * U + 5 * C * V := by
    linarith only [prime_cube_sum_le_gapSums X, h1', h2', h3']
  have hmain : 22 * C * K ≤ A := by dsimp [A]; nlinarith
  have herr : 5 * C ≤ A := by
    dsimp [A]
    nlinarith [mul_nonneg hC.le hK.le]
  have hU : 0 ≤ U := div_nonneg (Nat.cast_nonneg X) (by linarith)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hfinal := hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_right hmain hU) (mul_le_mul_of_nonneg_right herr hV))
  simpa only [U, V, div_eq_mul_inv, mul_assoc] using hfinal

end S585
end

end S585Part_MomentBounds

/- FinalGrowth -/

section S585Part_FinalGrowth

open Filter Finset
open scoped BigOperators Topology

namespace S585

theorem eventual_sqrt_log_cube_le :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log X) ^ 3 ≤
        (X : ℝ) / Real.log X := by
  have hsmall : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ 4 ≤ (1 / 8 : ℝ) * x ^ (1 / 2 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 8)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    simpa only [Real.rpow_natCast, Real.rpow_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Real.log_nonneg hx1) 4),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) (1 / 2 : ℝ))] using hx
  have hcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ X : ℕ in atTop, (1 : ℝ) ≤ Real.log X :=
    (Real.tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop 1)
  filter_upwards [hcast.eventually hsmall, hlog, eventually_ge_atTop (3 : ℕ)]
    with X hsmall hlog hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog0 : 0 < Real.log (X : ℝ) := by linarith
  have hr0 : 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hX0.le _
  have hcube : (1 + Real.log (X : ℝ)) ^ 3 ≤ 8 * Real.log (X : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log (X : ℝ))
      (by linarith : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ)) 3
    calc
      _ ≤ (2 * Real.log (X : ℝ)) ^ 3 := h
      _ = _ := by ring
  have hpoly : (1 + Real.log (X : ℝ)) ^ 3 * Real.log (X : ℝ) ≤
      (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (8 * Real.log (X : ℝ) ^ 3) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hcube hlog0.le
      _ = 8 * Real.log (X : ℝ) ^ 4 := by ring
      _ ≤ _ := by linarith
  apply (le_div_iff₀ hlog0).mpr
  calc
    _ = (X : ℝ) ^ (1 / 2 : ℝ) *
        ((1 + Real.log (X : ℝ)) ^ 3 * Real.log (X : ℝ)) := by ring
    _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hpoly hr0
    _ = (X : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) := (Real.rpow_add hX0 _ _).symm
    _ = _ := by norm_num

theorem exists_eventual_x_div_log_le_primeCounting' :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop,
      (X : ℝ) / Real.log X ≤ B * (Nat.primeCounting' X : ℝ) := by
  have hc : (0 : ℝ) < Real.log 2 / 4 := by
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hsmall : ∀ᶠ X : ℕ in atTop,
      Real.log (X : ℝ) ≤ (Real.log 2 / 4) * (X : ℝ) := by
    have h := Real.isLittleO_log_id_atTop.bound hc
    have hcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    filter_upwards [hcast.eventually h, eventually_ge_atTop (1 : ℕ)] with X hx hX
    have hXreal : (1 : ℝ) ≤ X := by exact_mod_cast hX
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hXreal),
      abs_of_nonneg (Nat.cast_nonneg X : (0 : ℝ) ≤ X)] using hx
  refine ⟨(Real.log 2 / 4)⁻¹, inv_pos.mpr hc, ?_⟩
  filter_upwards [hsmall, eventually_ge_atTop (3 : ℕ)] with X hsmall hX
  have hX1 : 1 ≤ X := by omega
  have hXm1 : 1 < X - 1 := by omega
  have hXreal : (2 : ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlogn : 0 < Real.log ((X - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast hXm1)
  have hlogle : Real.log ((X - 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < X - 1 by omega))
      (by exact_mod_cast Nat.sub_le X 1)
  have hncast : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
    rw [Nat.cast_sub hX1, Nat.cast_one]
  have hnum : (Real.log 2 / 4) * (X : ℝ) ≤
      ((X - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (X : ℝ) := by
    rw [hncast]
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    nlinarith
  have hnum0 : 0 ≤ ((X - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (X : ℝ) :=
    (mul_nonneg hc.le (Nat.cast_nonneg X)).trans hnum
  have hcheb := Chebyshev.pi_ge (X - 1)
  have hsucc : (((X - 1 : ℕ) : ℝ) + 1) = (X : ℝ) := by rw [hncast]; ring
  rw [hsucc, Nat.primeCounting_sub_one] at hcheb
  have hlower : (Real.log 2 / 4) * ((X : ℝ) / Real.log X) ≤
      (Nat.primeCounting' X : ℝ) := by
    calc
      _ = ((Real.log 2 / 4) * (X : ℝ)) / Real.log X := by ring
      _ ≤ (((X - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (X : ℝ)) / Real.log X :=
        div_le_div_of_nonneg_right hnum hlogX.le
      _ ≤ (((X - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (X : ℝ)) /
          Real.log ((X - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left hnum0 hlogn hlogle
      _ ≤ _ := hcheb
  exact (le_inv_mul_iff₀ hc).mpr hlower

theorem centered_prime_moment_of_uncentered_bound (A : ℝ) (hA : 0 < A)
    (hm : ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ X.primesBelow, gapFunction p ^ 3) ≤
        A * (X : ℝ) / Real.log X +
          A * (X : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log X) ^ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ X.primesBelow, |gapFunction p - 1| ^ 3) ≤
        C * (Nat.primeCounting' X : ℝ) := by
  obtain ⟨B, hB, hprime⟩ := exists_eventual_x_div_log_le_primeCounting'
  refine ⟨2 * A * B + 1, by positivity, ?_⟩
  filter_upwards [hm, eventual_sqrt_log_cube_le, hprime] with X hm hg hp
  have hcenter : (∑ p ∈ X.primesBelow, |gapFunction p - 1| ^ 3) ≤
      (∑ p ∈ X.primesBelow, gapFunction p ^ 3) + (Nat.primeCounting' X : ℝ) := by
    calc
      _ ≤ ∑ p ∈ X.primesBelow, (gapFunction p ^ 3 + 1) :=
        sum_le_sum (fun p hp => abs_sub_one_cube_le (f_nonneg p))
      _ = _ := by simp [sum_add_distrib, Nat.primesBelow_card_eq_primeCounting']
  have herror := mul_le_mul_of_nonneg_left hg hA.le
  have hmain := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * A by positivity)
  calc
    _ ≤ (∑ p ∈ X.primesBelow, gapFunction p ^ 3) + (Nat.primeCounting' X : ℝ) := hcenter
    _ ≤ (2 * A) * ((X : ℝ) / Real.log X) + (Nat.primeCounting' X : ℝ) := by
      have : (∑ p ∈ X.primesBelow, gapFunction p ^ 3) ≤
          (2 * A) * ((X : ℝ) / Real.log X) := by
        calc
          _ ≤ _ := hm
          _ ≤ (A * ((X : ℝ) / Real.log X)) +
              (A * ((X : ℝ) / Real.log X)) := by
            calc
              _ = A * ((X : ℝ) / Real.log X) +
                  A * ((X : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log X) ^ 3) := by ring
              _ ≤ _ := add_le_add le_rfl herror
          _ = _ := by ring
      exact add_le_add this le_rfl
    _ ≤ (2 * A) * (B * (Nat.primeCounting' X : ℝ)) +
        (Nat.primeCounting' X : ℝ) := add_le_add hmain le_rfl
    _ = _ := by ring

end S585

end S585Part_FinalGrowth

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_sum_primes_R2.H3 := by
  obtain ⟨A, hA, hm⟩ := S585.exists_eventual_prime_cube_bound
  simpa only [OMA.R_Erdos950_erdos_950_variants_sum_primes_R2.H3,
    S585.gapFunction, Erdos950.f, Nat.prime_iff] using
    S585.centered_prime_moment_of_uncentered_bound A hA hm
