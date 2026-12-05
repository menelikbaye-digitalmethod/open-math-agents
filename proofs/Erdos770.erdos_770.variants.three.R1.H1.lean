import OMAReductions.R_Erdos770_erdos_770_variants_three_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- S4.96: the small-multiplier prime-pair estimate. -/

noncomputable section S496_Shared

open Finset Filter
open scoped BigOperators Topology

namespace S496

def pairCount (a X : ℕ) : ℕ :=
  ((Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ (2 * a * p + 1).Prime)).card

def oddPrimes (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun p => p.Prime ∧ 2 < p)

lemma oddPrimes_card (X : ℕ) (hX : 2 ≤ X) :
    (oddPrimes X).card + 1 = Nat.primeCounting X := by
  have he : oddPrimes X = (Nat.primesLE X).erase 2 := by
    ext p
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_range,
      Finset.mem_erase, Nat.mem_primesLE]
    constructor
    · rintro ⟨hpX, hp, hp2⟩
      exact ⟨by omega, by omega, hp⟩
    · rintro ⟨hp2, hpX, hp⟩
      exact ⟨by omega, hp, lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
  rw [he, Finset.card_erase_of_mem]
  · rw [Nat.primesLE_card_eq_primeCounting]
    have hpos : 1 ≤ Nat.primeCounting X := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact Finset.card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨hX, Nat.prime_two⟩⟩
    omega
  · exact Nat.mem_primesLE.mpr ⟨hX, Nat.prime_two⟩

end S496

end S496_Shared

noncomputable section S496_SieveWeights

open Finset Nat ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

namespace S496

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

end S496

end S496_SieveWeights

noncomputable section S496_SieveDenominator

namespace S496

noncomputable def denominatorCore (a M : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 (M * M)).filter
      (fun d => Squarefree d ∧ Nat.Coprime d (6 * a)),
    (d.divisors.card : ℝ) / (d : ℝ)

def avoidRange (s : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun n => ∀ p ∈ s, ¬ p ∣ n)

noncomputable def avoidHarmonic (s : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ n ∈ avoidRange s M, (n : ℝ)⁻¹

lemma mem_avoidRange {s : Finset ℕ} {M n : ℕ} :
    n ∈ avoidRange s M ↔ 1 ≤ n ∧ n ≤ M ∧ ∀ p ∈ s, ¬ p ∣ n := by
  simp only [avoidRange, Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma avoidHarmonic_nonneg (s : Finset ℕ) (M : ℕ) :
    0 ≤ avoidHarmonic s M :=
  Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

lemma avoidRange_div {s : Finset ℕ} {M n r : ℕ}
    (hn : n ∈ avoidRange s M) (hr : r ∣ n) :
    n / r ∈ avoidRange s M := by
  obtain ⟨hn1, hnM, hns⟩ := mem_avoidRange.mp hn
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    simp only [zero_dvd_iff] at hr
    omega
  have hquot : 1 ≤ n / r := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    have := Nat.mul_div_cancel' hr
    rw [h, mul_zero] at this
    omega)
  exact mem_avoidRange.mpr ⟨hquot, (Nat.div_le_self _ _).trans hnM,
    fun p hp hpd => hns p hp (hpd.trans (Nat.div_dvd_of_dvd hr))⟩

lemma avoidHarmonic_multiples (s : Finset ℕ) (M r : ℕ) (hr : 1 ≤ r) :
    (∑ n ∈ (avoidRange s M).filter (fun n => r ∣ n), (n : ℝ)⁻¹) ≤
      (r : ℝ)⁻¹ * avoidHarmonic s M := by
  classical
  let t := (avoidRange s M).filter (fun n => r ∣ n)
  have hinj : Set.InjOn (fun n : ℕ => n / r) t := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    calc
      x = r * (x / r) := (Nat.mul_div_cancel' hx').symm
      _ = r * (y / r) := congrArg (fun k => r * k) hxy
      _ = y := Nat.mul_div_cancel' hy'
  have hsub : t.image (fun n => n / r) ⊆ avoidRange s M := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact avoidRange_div (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
  calc
    (∑ n ∈ t, (n : ℝ)⁻¹) =
        (r : ℝ)⁻¹ * ∑ n ∈ t, ((n / r : ℕ) : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have heq := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      have heq' : (r : ℝ) * ((n / r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast heq
      rw [← mul_inv, heq']
    _ = (r : ℝ)⁻¹ * ∑ n ∈ t.image (fun n => n / r), (n : ℝ)⁻¹ := by
      rw [Finset.sum_image hinj]
    _ ≤ (r : ℝ)⁻¹ * avoidHarmonic s M := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

lemma avoidRange_insert (s : Finset ℕ) (M p : ℕ) :
    avoidRange (insert p s) M = (avoidRange s M).filter (fun n => ¬ p ∣ n) := by
  ext n
  simp only [mem_avoidRange, Finset.mem_filter, Finset.mem_insert]
  aesop

lemma avoidHarmonic_insert (s : Finset ℕ) (M p : ℕ) (hp : 2 ≤ p) :
    avoidHarmonic s M ≤ (p : ℝ) / ((p : ℝ) - 1) *
      avoidHarmonic (insert p s) M := by
  have hsum := Finset.sum_filter_add_sum_filter_not (avoidRange s M)
    (fun n => p ∣ n) (fun n => (n : ℝ)⁻¹)
  rw [← avoidRange_insert] at hsum
  change (∑ n ∈ (avoidRange s M).filter (fun n => p ∣ n), (n : ℝ)⁻¹) +
    avoidHarmonic (insert p s) M = avoidHarmonic s M at hsum
  have hmult := avoidHarmonic_multiples s M p (by omega)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpd : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hpd).mpr
  have hh : (p : ℝ) * ((p : ℝ)⁻¹ * avoidHarmonic s M) = avoidHarmonic s M := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hmult hp0.le]

noncomputable def primeLoss (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, (p : ℝ) / ((p : ℝ) - 1)

lemma primeLoss_nonneg (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    0 ≤ primeLoss s := by
  apply Finset.prod_nonneg
  intro p hp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hs p hp
  exact div_nonneg (by positivity) (by linarith)

lemma harmonic_le_primeLoss_mul (s : Finset ℕ) (M : ℕ)
    (hs : ∀ p ∈ s, 2 ≤ p) :
    (harmonic M : ℝ) ≤ primeLoss s * avoidHarmonic s M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [primeLoss, Finset.prod_empty, avoidHarmonic, avoidRange,
      Finset.notMem_empty, false_implies, implies_true, Finset.filter_true, one_mul]
    rw [harmonic_eq_sum_Icc]
    simp
  | @insert p s hps ih =>
    have hs' : ∀ q ∈ s, 2 ≤ q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hp : 2 ≤ p := hs p (Finset.mem_insert_self _ _)
    calc
      (harmonic M : ℝ) ≤ primeLoss s * avoidHarmonic s M := ih hs'
      _ ≤ primeLoss s * ((p : ℝ) / ((p : ℝ) - 1) *
          avoidHarmonic (insert p s) M) :=
        mul_le_mul_of_nonneg_left (avoidHarmonic_insert s M p hp) (primeLoss_nonneg s hs')
      _ = primeLoss (insert p s) * avoidHarmonic (insert p s) M := by
        simp only [primeLoss, Finset.prod_insert hps]
        ring

lemma avoidRange_primeFactors (q M : ℕ) (hq : q ≠ 0) :
    avoidRange q.primeFactors M = (Finset.Icc 1 M).filter (fun n => Nat.Coprime n q) := by
  ext n
  simp only [avoidRange, Finset.mem_filter]
  apply and_congr_right
  intro hn
  constructor
  · intro h
    exact Nat.coprime_of_dvd fun p hp hpn hpq => h p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq⟩) hpn
  · intro h p hp hpn
    exact (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt
      hpn (Nat.dvd_of_mem_primeFactors hp)) h

lemma ratio_fourth_le (x : ℝ) (hx : 5 ≤ x) : (x / (x - 1)) ^ 4 ≤ x := by
  have hd : 0 < x - 1 := by linarith
  have hr : x / (x - 1) ≤ 5 / 4 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  have h0 : 0 ≤ x / (x - 1) := div_nonneg (by linarith) hd.le
  have hpow := pow_le_pow_left₀ h0 hr 4
  norm_num at hpow
  linarith

lemma primeLoss_fourth_le (a : ℕ) (ha : 1 ≤ a) :
    primeLoss (6 * a).primeFactors ^ 4 ≤ 81 * (a : ℝ) := by
  classical
  let t := (a.primeFactors.erase 2).erase 3
  have ha0 : a ≠ 0 := by omega
  have hs : (6 * a).primeFactors = insert 2 (insert 3 t) := by
    rw [Nat.primeFactors_mul (by norm_num) ha0]
    have h6 : Nat.primeFactors 6 = {2, 3} := by
      change (2 * 3).primeFactors = _
      rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      rfl
    rw [h6]
    ext p
    simp only [t, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase]
    tauto
  have ht3 : 3 ∉ t := Finset.notMem_erase _ _
  have ht2 : 2 ∉ insert 3 t := by
    simp only [t, Finset.mem_insert, Finset.mem_erase]
    omega
  have hfac : primeLoss (6 * a).primeFactors = 3 * primeLoss t := by
    rw [hs]
    simp only [primeLoss, Finset.prod_insert ht2, Finset.prod_insert ht3]
    norm_num
    ring
  have ht5 : ∀ p ∈ t, 5 ≤ p := by
    intro p hp
    obtain ⟨hp3, hp2, hpa⟩ := Finset.mem_erase.mp hp |>.imp_right Finset.mem_erase.mp
    have hpp := Nat.prime_of_mem_primeFactors hpa
    have hp2le := hpp.two_le
    by_contra! hlt
    interval_cases p <;> norm_num [Nat.prime_def_lt] at *
  have hprod : primeLoss t ^ 4 ≤ ∏ p ∈ t, (p : ℝ) := by
    rw [primeLoss, ← Finset.prod_pow]
    exact Finset.prod_le_prod (fun _ _ => by positivity)
      (fun p hp => ratio_fourth_le p (by exact_mod_cast ht5 p hp))
  have hsub : t ⊆ a.primeFactors :=
    (Finset.erase_subset 3 _).trans (Finset.erase_subset 2 _)
  have hdiv : (∏ p ∈ t, p) ∣ a :=
    (Finset.prod_dvd_prod_of_subset t a.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd a)
  have hle : (∏ p ∈ t, (p : ℝ)) ≤ a := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < a) hdiv
  rw [hfac, mul_pow]
  norm_num
  nlinarith

lemma primeLoss_square_le (a : ℕ) (ha : 1 ≤ a) :
    primeLoss (6 * a).primeFactors ^ 2 ≤ 9 * Real.sqrt (a : ℝ) := by
  have h := primeLoss_fourth_le a ha
  have hs := Real.sq_sqrt (Nat.cast_nonneg a)
  have hn := Real.sqrt_nonneg (a : ℝ)
  nlinarith [sq_nonneg (primeLoss (6 * a).primeFactors)]

lemma sum_filter_or_le {α : Type*} (s : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∑ x ∈ s.filter (fun x => P x ∨ Q x), f x) ≤
      (∑ x ∈ s.filter P, f x) + ∑ x ∈ s.filter Q, f x := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have h := hf x hx
  split_ifs <;> first | tauto | linarith

lemma sum_filter_cover_le {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → Prop) (Q : β → α → Prop) [DecidablePred P]
    [∀ i, DecidablePred (Q i)] (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x)
    (hc : ∀ x ∈ s, P x → ∃ i ∈ t, Q i x) :
    (∑ x ∈ s.filter P, f x) ≤ ∑ i ∈ t, ∑ x ∈ s.filter (Q i), f x := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hPx : P x
  · rw [if_pos hPx]
    obtain ⟨i, hi, hQi⟩ := hc x hx hPx
    calc
      f x = if Q i x then f x else 0 := (if_pos hQi).symm
      _ ≤ ∑ j ∈ t, if Q j x then f x else 0 := by
        apply Finset.single_le_sum (f := fun j => if Q j x then f x else 0) _ hi
        intro j hj
        split_ifs <;> first | exact hf x hx | exact le_rfl
  · rw [if_neg hPx]
    exact Finset.sum_nonneg fun j _ => by
      split_ifs <;> first | exact hf x hx | exact le_rfl

noncomputable def pairWeight (uv : ℕ × ℕ) : ℝ := (uv.1 : ℝ)⁻¹ * (uv.2 : ℝ)⁻¹

abbrev pairBad (p : ℕ) (uv : ℕ × ℕ) : Prop :=
  p * p ∣ uv.1 ∨ p * p ∣ uv.2 ∨ p ∣ uv.1 ∧ p ∣ uv.2

lemma pairWeight_nonneg (uv : ℕ × ℕ) : 0 ≤ pairWeight uv := by
  unfold pairWeight
  positivity

lemma avoidRange_prime_divisor (s : Finset ℕ) (M n p : ℕ)
    (h2 : 2 ∈ s) (h3 : 3 ∈ s) (hn : n ∈ avoidRange s M)
    (hp : p.Prime) (hpn : p ∣ n) : p ∈ Finset.Icc 5 M := by
  obtain ⟨hn1, hnM, hns⟩ := mem_avoidRange.mp hn
  have hpM : p ≤ M := (Nat.le_of_dvd (by omega : 0 < n) hpn).trans hnM
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    exact hns 2 h2 hpn
  have hp3 : p ≠ 3 := by
    intro he
    subst p
    exact hns 3 h3 hpn
  have hp5 : 5 ≤ p := by
    have hpge := hp.two_le
    by_contra! hlt
    interval_cases p <;> norm_num [Nat.prime_def_lt] at *
  exact Finset.mem_Icc.mpr ⟨hp5, hpM⟩

lemma pairBad_cover (s : Finset ℕ) (M : ℕ) (h2 : 2 ∈ s) (h3 : 3 ∈ s)
    (uv : ℕ × ℕ) (huv : uv ∈ (avoidRange s M) ×ˢ (avoidRange s M))
    (hbad : ¬ Squarefree (uv.1 * uv.2)) :
    ∃ p ∈ Finset.Icc 5 M, pairBad p uv := by
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  by_cases hsu : Squarefree uv.1
  · by_cases hsv : Squarefree uv.2
    · have hc : ¬ Nat.Coprime uv.1 uv.2 := by
        intro hc
        exact hbad (Nat.squarefree_mul_iff.mpr ⟨hc, hsu, hsv⟩)
      obtain ⟨p, hp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact ⟨p, avoidRange_prime_divisor s M uv.1 p h2 h3 hu hp hpu,
        Or.inr (Or.inr ⟨hpu, hpv⟩)⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsv
      push Not at hsv
      obtain ⟨p, hp, hpv⟩ := hsv
      exact ⟨p, avoidRange_prime_divisor s M uv.2 p h2 h3 hv hp
        ((dvd_mul_right p p).trans hpv), Or.inr (Or.inl hpv)⟩
  · rw [Nat.squarefree_iff_prime_squarefree] at hsu
    push Not at hsu
    obtain ⟨p, hp, hpu⟩ := hsu
    exact ⟨p, avoidRange_prime_divisor s M uv.1 p h2 h3 hu hp
      ((dvd_mul_right p p).trans hpu), Or.inl hpu⟩

lemma sum_pairWeight (s t : Finset ℕ) :
    (∑ uv ∈ s ×ˢ t, pairWeight uv) =
      (∑ u ∈ s, (u : ℝ)⁻¹) * ∑ v ∈ t, (v : ℝ)⁻¹ := by
  simp only [pairWeight, Finset.sum_product, Finset.sum_mul_sum]

lemma pairBad_weight_le (s : Finset ℕ) (M p : ℕ) (hp : 1 ≤ p) :
    (∑ uv ∈ ((avoidRange s M) ×ˢ (avoidRange s M)).filter (pairBad p),
      pairWeight uv) ≤ 3 * ((p : ℝ)⁻¹) ^ 2 * avoidHarmonic s M ^ 2 := by
  classical
  let b := avoidRange s M
  let A := ∑ n ∈ b.filter (fun n => p * p ∣ n), (n : ℝ)⁻¹
  let B := ∑ n ∈ b.filter (fun n => p ∣ n), (n : ℝ)⁻¹
  have hA : A ≤ ((p : ℝ)⁻¹) ^ 2 * avoidHarmonic s M := by
    convert avoidHarmonic_multiples s M (p * p) (by nlinarith) using 1
    simp [Nat.cast_mul, mul_inv, pow_two]
  have hB : B ≤ (p : ℝ)⁻¹ * avoidHarmonic s M := avoidHarmonic_multiples s M p hp
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hH0 := avoidHarmonic_nonneg s M
  have hleft : (∑ uv ∈ (b ×ˢ b).filter (fun uv => p * p ∣ uv.1), pairWeight uv) =
      A * avoidHarmonic s M := by
    rw [Finset.filter_product_left, sum_pairWeight]
    rfl
  have hright : (∑ uv ∈ (b ×ˢ b).filter (fun uv => p * p ∣ uv.2), pairWeight uv) =
      avoidHarmonic s M * A := by
    rw [Finset.filter_product_right, sum_pairWeight]
    rfl
  have hboth : (∑ uv ∈ (b ×ˢ b).filter (fun uv => p ∣ uv.1 ∧ p ∣ uv.2), pairWeight uv) =
      B ^ 2 := by
    rw [Finset.filter_product, sum_pairWeight]
    change B * B = B ^ 2
    ring
  have hsplit := sum_filter_or_le (b ×ˢ b) (fun uv => p * p ∣ uv.1)
    (fun uv => p * p ∣ uv.2 ∨ p ∣ uv.1 ∧ p ∣ uv.2) pairWeight
    (fun uv _ => pairWeight_nonneg uv)
  have hsplit' := sum_filter_or_le (b ×ˢ b) (fun uv => p * p ∣ uv.2)
    (fun uv => p ∣ uv.1 ∧ p ∣ uv.2) pairWeight (fun uv _ => pairWeight_nonneg uv)
  rw [hleft] at hsplit
  rw [hright, hboth] at hsplit'
  have hA' := mul_le_mul_of_nonneg_right hA hH0
  have hB' := pow_le_pow_left₀ hB0 hB 2
  nlinarith

lemma inverse_square_step (x : ℝ) (hx : 1 ≤ x) :
    ((x + 1)⁻¹) ^ 2 ≤ x⁻¹ - (x + 1)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have heq : x⁻¹ - (x + 1)⁻¹ = (x * (x + 1))⁻¹ := by
    field_simp
    ring
  rw [heq, inv_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  nlinarith

lemma inverse_square_tail (M : ℕ) :
    (∑ p ∈ Finset.Icc 5 M, ((p : ℝ)⁻¹) ^ 2) ≤ 1 / 4 := by
  by_cases hM : 4 ≤ M
  · have hstrong : (∑ p ∈ Finset.Icc 5 M, ((p : ℝ)⁻¹) ^ 2) ≤
        1 / 4 - (M : ℝ)⁻¹ := by
      induction M, hM using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 5 ≤ n + 1)]
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        have hstep := inverse_square_step n hn'
        norm_num only [Nat.cast_add, Nat.cast_one] at *
        linarith
    exact hstrong.trans (sub_le_self _ (by positivity))
  · have he : Finset.Icc 5 M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he, Finset.sum_empty]
    norm_num

def goodPairs (s : Finset ℕ) (M : ℕ) : Finset (ℕ × ℕ) :=
  ((avoidRange s M) ×ˢ (avoidRange s M)).filter (fun uv => Squarefree (uv.1 * uv.2))

lemma goodPairs_weight_lower (s : Finset ℕ) (M : ℕ) (h2 : 2 ∈ s) (h3 : 3 ∈ s) :
    avoidHarmonic s M ^ 2 / 4 ≤ ∑ uv ∈ goodPairs s M, pairWeight uv := by
  classical
  let b := (avoidRange s M) ×ˢ (avoidRange s M)
  have hcover : (∑ uv ∈ b.filter (fun uv => ¬ Squarefree (uv.1 * uv.2)), pairWeight uv) ≤
      ∑ p ∈ Finset.Icc 5 M, ∑ uv ∈ b.filter (pairBad p), pairWeight uv :=
    sum_filter_cover_le b (Finset.Icc 5 M) (fun uv => ¬ Squarefree (uv.1 * uv.2))
      pairBad pairWeight (fun uv _ => pairWeight_nonneg uv)
      (pairBad_cover s M h2 h3)
  have hsum : (∑ p ∈ Finset.Icc 5 M, ∑ uv ∈ b.filter (pairBad p), pairWeight uv) ≤
      3 / 4 * avoidHarmonic s M ^ 2 := by
    calc
      _ ≤ ∑ p ∈ Finset.Icc 5 M, 3 * ((p : ℝ)⁻¹) ^ 2 * avoidHarmonic s M ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        exact pairBad_weight_le s M p (by obtain ⟨h, _⟩ := Finset.mem_Icc.mp hp; omega)
      _ = 3 * (∑ p ∈ Finset.Icc 5 M, ((p : ℝ)⁻¹) ^ 2) * avoidHarmonic s M ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 3 / 4 * avoidHarmonic s M ^ 2 := by
        have htail := inverse_square_tail M
        nlinarith [sq_nonneg (avoidHarmonic s M),
          mul_le_mul_of_nonneg_right htail (sq_nonneg (avoidHarmonic s M))]
  have hpart := Finset.sum_filter_add_sum_filter_not b
    (fun uv => Squarefree (uv.1 * uv.2)) pairWeight
  have hall : (∑ uv ∈ b, pairWeight uv) = avoidHarmonic s M ^ 2 := by
    rw [sum_pairWeight]
    change avoidHarmonic s M * avoidHarmonic s M = avoidHarmonic s M ^ 2
    ring
  rw [hall] at hpart
  change (∑ uv ∈ goodPairs s M, pairWeight uv) + _ = _ at hpart
  linarith

lemma goodPairs_weight_le_core (a M : ℕ) (ha : 1 ≤ a) :
    (∑ uv ∈ goodPairs (6 * a).primeFactors M, pairWeight uv) ≤ denominatorCore a M := by
  classical
  let g := goodPairs (6 * a).primeFactors M
  let D := (Finset.Icc 1 (M * M)).filter
    (fun d => Squarefree d ∧ Nat.Coprime d (6 * a))
  have hq : 6 * a ≠ 0 := by omega
  have hmem : ∀ uv ∈ g, 1 ≤ uv.1 ∧ uv.1 ≤ M ∧ 1 ≤ uv.2 ∧ uv.2 ≤ M ∧
      Nat.Coprime uv.1 (6 * a) ∧ Nat.Coprime uv.2 (6 * a) ∧ Squarefree (uv.1 * uv.2) := by
    intro uv huv
    obtain ⟨huv, hsf⟩ := Finset.mem_filter.mp huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    rw [avoidRange_primeFactors _ _ hq] at hu hv
    obtain ⟨huI, huc⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvI, hvc⟩ := Finset.mem_filter.mp hv
    obtain ⟨hu1, huM⟩ := Finset.mem_Icc.mp huI
    obtain ⟨hv1, hvM⟩ := Finset.mem_Icc.mp hvI
    exact ⟨hu1, huM, hv1, hvM, huc, hvc, hsf⟩
  have hmaps : ∀ uv ∈ g, uv.1 * uv.2 ∈ D := by
    intro uv huv
    obtain ⟨hu1, huM, hv1, hvM, huc, hvc, hsf⟩ := hmem uv huv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by nlinarith, Nat.mul_le_mul huM hvM⟩, hsf, ?_⟩
    exact Nat.coprime_mul_iff_left.mpr ⟨huc, hvc⟩
  have hfiber (d : ℕ) (hd : d ∈ D) :
      (∑ uv ∈ g.filter (fun uv => uv.1 * uv.2 = d), pairWeight uv) ≤
        (d.divisors.card : ℝ) / (d : ℝ) := by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    let f := g.filter (fun uv => uv.1 * uv.2 = d)
    have hcard : f.card ≤ d.divisors.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro uv huv
        have heq := (Finset.mem_filter.mp huv).2
        exact Nat.mem_divisors.mpr ⟨⟨uv.2, heq.symm⟩, by omega⟩
      · intro uv huv xy hxy heq
        apply Prod.ext heq
        have hprod := (Finset.mem_filter.mp huv).2
        have hprod' := (Finset.mem_filter.mp hxy).2
        have hu1 := (hmem uv (Finset.mem_filter.mp huv).1).1
        rw [← heq] at hprod'
        nlinarith
    have hsum : (∑ uv ∈ f, pairWeight uv) = (f.card : ℝ) / (d : ℝ) := by
      calc
        _ = ∑ _uv ∈ f, (d : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro uv huv
          have heq := (Finset.mem_filter.mp huv).2
          dsimp only [pairWeight]
          rw [← mul_inv, ← Nat.cast_mul, heq]
        _ = _ := by simp [div_eq_mul_inv]
    rw [hsum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  calc
    (∑ uv ∈ g, pairWeight uv) = ∑ d ∈ D,
        ∑ uv ∈ g.filter (fun uv => uv.1 * uv.2 = d), pairWeight uv :=
      (Finset.sum_fiberwise_of_maps_to hmaps pairWeight).symm
    _ ≤ ∑ d ∈ D, (d.divisors.card : ℝ) / (d : ℝ) := Finset.sum_le_sum hfiber

theorem denominatorCore_lower (a M : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M) :
    Real.log ((M : ℝ) + 1) ^ 2 / (36 * Real.sqrt (a : ℝ)) ≤ denominatorCore a M := by
  have hq : 6 * a ≠ 0 := by omega
  have h2 : 2 ∈ (6 * a).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hq⟩
  have h3 : 3 ∈ (6 * a).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by omega, hq⟩
  have hgood := goodPairs_weight_lower (6 * a).primeFactors M h2 h3
  have hcore := goodPairs_weight_le_core a M ha
  have hH := harmonic_le_primeLoss_mul (6 * a).primeFactors M
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hL := primeLoss_square_le a ha
  have hlog := log_add_one_le_harmonic M
  norm_num only [Nat.cast_add, Nat.cast_one] at hlog
  have hlog0 : 0 ≤ Real.log ((M : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) M; linarith)
  have hlogH := hlog.trans hH
  have hsq := pow_le_pow_left₀ hlog0 hlogH 2
  have hH0 := avoidHarmonic_nonneg (6 * a).primeFactors M
  have hsqrt : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < a by omega))
  have hcore0 : 0 ≤ denominatorCore a M := by nlinarith [sq_nonneg (avoidHarmonic (6 * a).primeFactors M)]
  apply (div_le_iff₀ (by positivity : 0 < 36 * Real.sqrt (a : ℝ))).mpr
  have hmul := mul_le_mul_of_nonneg_right hL (sq_nonneg (avoidHarmonic (6 * a).primeFactors M))
  have hmul' := mul_le_mul_of_nonneg_left
    (show avoidHarmonic (6 * a).primeFactors M ^ 2 ≤ 4 * denominatorCore a M by linarith)
    (show 0 ≤ 9 * Real.sqrt (a : ℝ) by positivity)
  nlinarith

end S496

end S496_SieveDenominator

noncomputable section S496_SieveResidues

open Finset
open scoped BigOperators


namespace S496

def sievePrimeSet (a z : ℕ) : Finset ℕ :=
  (Icc 1 z).filter (fun p => p.Prime ∧ ¬ p ∣ 6 * a)

def sievePrimes (a z : ℕ) : ℕ := ∏ p ∈ sievePrimeSet a z, p

lemma mem_sievePrimeSet {a z p : ℕ} :
    p ∈ sievePrimeSet a z ↔ p.Prime ∧ p ≤ z ∧ ¬ p ∣ 6 * a := by
  simp only [sievePrimeSet, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, hpz⟩, hp, hpa⟩
    exact ⟨hp, hpz, hpa⟩
  · rintro ⟨hp, hpz, hpa⟩
    exact ⟨⟨hp.one_le, hpz⟩, hp, hpa⟩

lemma sievePrimes_squarefree (a z : ℕ) : Squarefree (sievePrimes a z) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_sievePrimeSet.mp hp).1
        (mem_sievePrimeSet.mp hq).1).mpr hpq)
  · intro p hp
    exact (mem_sievePrimeSet.mp hp).1.squarefree

lemma sievePrimes_ne_zero (a z : ℕ) : sievePrimes a z ≠ 0 :=
  (sievePrimes_squarefree a z).ne_zero

lemma sievePrimes_primeFactors (a z : ℕ) :
    (sievePrimes a z).primeFactors = sievePrimeSet a z := by
  exact Nat.primeFactors_prod (fun _ hp => (mem_sievePrimeSet.mp hp).1)

lemma prime_dvd_sievePrimes {a z p : ℕ} (hp : p.Prime) :
    p ∣ sievePrimes a z ↔ p ∈ sievePrimeSet a z := by
  rw [← sievePrimes_primeFactors]
  simp only [Nat.mem_primeFactors_of_ne_zero (sievePrimes_ne_zero a z), hp, true_and]

lemma sievePrime_gt_two {a z p : ℕ} (hp : p ∈ sievePrimeSet a z) : 2 < p := by
  obtain ⟨hpp, _, hpa⟩ := mem_sievePrimeSet.mp hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpa (dvd_mul_of_dvd_left (by norm_num) a)
  have := hpp.two_le
  omega

lemma sievePrimes_coprime (a z : ℕ) : Nat.Coprime (sievePrimes a z) (6 * a) := by
  unfold sievePrimes
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  obtain ⟨hpp, _, hpa⟩ := mem_sievePrimeSet.mp hp
  exact hpp.coprime_iff_not_dvd.mpr hpa

lemma squarefree_dvd_sievePrimes {a z d : ℕ} (hd : Squarefree d)
    (hdz : d ≤ z) (hda : Nat.Coprime d (6 * a)) : d ∣ sievePrimes a z := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  apply mem_sievePrimeSet.mpr
  exact ⟨hpp, (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hpd).trans hdz,
    hpp.coprime_iff_not_dvd.mp (hda.of_dvd_left hpd)⟩

def sieveNu : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => 2 / (p : ℝ))

lemma sieveNu_multiplicative : sieveNu.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

lemma sieveNu_prime {p : ℕ} (hp : p.Prime) : sieveNu p = 2 / (p : ℝ) := by
  simp [sieveNu, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
    hp.primeFactors]

lemma sieveNu_squarefree {d : ℕ} (hd : Squarefree d) :
    sieveNu d = (d.divisors.card : ℝ) / (d : ℝ) := by
  rw [sieveNu, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero,
    Finset.prod_div_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd,
    Nat.card_divisors hd.ne_zero]
  congr 1
  rw [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  norm_num

lemma sieveNu_lower {a z d : ℕ} (hd : d ∣ sievePrimes a z) :
    (1 : ℝ) / (d : ℝ) ≤ sieveNu d := by
  have hsf := (sievePrimes_squarefree a z).squarefree_of_dvd hd
  rw [sieveNu_squarefree hsf]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hsf.ne_zero⟩

def pairValue (a n : ℕ) : ℕ := n * (2 * a * n + 1)

lemma pairValue_strictMono (a : ℕ) : StrictMono (pairValue a) := by
  intro m n hmn
  dsimp [pairValue]
  calc
    m * (2 * a * m + 1) < n * (2 * a * m + 1) :=
      Nat.mul_lt_mul_of_pos_right hmn (by omega)
    _ ≤ n * (2 * a * n + 1) := Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hmn.le) 1)

def pairSieve (a X z : ℕ) : BoundingSieve where
  support := (range (X + 1)).image (pairValue a)
  prodPrimes := sievePrimes a z
  prodPrimes_squarefree := sievePrimes_squarefree a z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := X + 1
  nu := sieveNu
  nu_mult := sieveNu_multiplicative
  nu_pos_of_prime := by
    intro p hp _
    rw [sieveNu_prime hp]
    exact div_pos (by norm_num) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hpd
    rw [sieveNu_prime hp]
    apply (div_lt_one (by exact_mod_cast hp.pos)).mpr
    exact_mod_cast sievePrime_gt_two ((prime_dvd_sievePrimes hp).mp hpd)

lemma pairSieve_nu_lower (a X z : ℕ) {d : ℕ} (hd : d ∣ (pairSieve a X z).prodPrimes) :
    (1 : ℝ) / (d : ℝ) ≤ (pairSieve a X z).nu d :=
  sieveNu_lower hd

lemma pairSieve_multSum (a X z d : ℕ) :
    (pairSieve a X z).multSum d =
      (((range (X + 1)).filter (fun n => d ∣ pairValue a n)).card : ℝ) := by
  simp only [BoundingSieve.multSum, pairSieve]
  rw [sum_image]
  · simp
  · intro m _ n _ h
    exact (pairValue_strictMono a).injective h

def pairRoots (a d : ℕ) :=
  {x : ZMod d // x * ((2 * a : ℕ) * x + 1) = 0}

def rootCount (a d : ℕ) : ℕ := Nat.card (pairRoots a d)

def pairRootsCRT (a : ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    pairRoots a (m * n) ≃ pairRoots a m × pairRoots a n where
  toFun x :=
    (⟨(ZMod.chineseRemainder hmn x.val).1, by
      have h := congrArg (fun t => (ZMod.chineseRemainder hmn t).1) x.property
      simpa only [map_mul, map_add, map_natCast, map_one, map_zero,
        Prod.fst_mul, Prod.fst_add, Prod.fst_natCast, Prod.fst_one, Prod.fst_zero] using h⟩,
     ⟨(ZMod.chineseRemainder hmn x.val).2, by
      have h := congrArg (fun t => (ZMod.chineseRemainder hmn t).2) x.property
      simpa only [map_mul, map_add, map_natCast, map_one, map_zero,
        Prod.snd_mul, Prod.snd_add, Prod.snd_natCast, Prod.snd_one, Prod.snd_zero] using h⟩)
  invFun x := ⟨(ZMod.chineseRemainder hmn).symm (x.1.val, x.2.val), by
    apply (ZMod.chineseRemainder hmn).injective
    simp only [map_mul, map_add, map_natCast, map_one, map_zero,
      RingEquiv.apply_symm_apply]
    exact Prod.ext x.1.property x.2.property⟩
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

lemma rootCount_mul (a : ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    rootCount a (m * n) = rootCount a m * rootCount a n := by
  exact (Nat.card_congr (pairRootsCRT a hmn)).trans (Nat.card_prod _ _)

lemma rootCount_one (a : ℕ) : rootCount a 1 = 1 := by
  have h : ∀ x : ZMod 1, x * ((2 * a : ℕ) * x + 1) = 0 :=
    fun _ => Subsingleton.elim _ _
  unfold rootCount pairRoots
  simp only [h, Nat.card_eq_fintype_card, Fintype.card_subtype_true, ZMod.card]

lemma rootCount_prime {a p : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ 6 * a) :
    rootCount a p = 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hdiv : ¬ p ∣ 2 * a := by
    intro h
    apply hpa
    exact h.trans ⟨3, by ring⟩
  have hc : ((2 * a : ℕ) : ZMod p) ≠ 0 := by
    exact fun h => hdiv ((ZMod.natCast_eq_zero_iff (2 * a) p).mp h)
  have hlinear (x : ZMod p) :
      ((2 * a : ℕ) : ZMod p) * x + 1 = 0 ↔ x = -((2 * a : ℕ) : ZMod p)⁻¹ := by
    constructor
    · intro hx
      apply mul_left_cancel₀ hc
      calc
        ((2 * a : ℕ) : ZMod p) * x = -1 := eq_neg_of_add_eq_zero_left hx
        _ = ((2 * a : ℕ) : ZMod p) * -((2 * a : ℕ) : ZMod p)⁻¹ := by
          rw [mul_neg, mul_inv_cancel₀ hc]
    · rintro rfl
      rw [mul_neg, mul_inv_cancel₀ hc, neg_add_cancel]
  have hfilter :
      (univ.filter (fun x : ZMod p => x * ((2 * a : ℕ) * x + 1) = 0)) =
        {0, -((2 * a : ℕ) : ZMod p)⁻¹} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mul_eq_zero, hlinear, mem_insert,
      mem_singleton]
  unfold rootCount pairRoots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilter]
  rw [card_insert_of_notMem, card_singleton]
  simp only [mem_singleton, eq_comm (a := (0 : ZMod p)), neg_eq_zero, inv_eq_zero,
    hc, not_false_eq_true]

lemma rootCount_prod (a : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ p ∣ 6 * a) :
    rootCount a (∏ p ∈ s, p) = 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [rootCount_one]
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hss : ∀ q ∈ s, q.Prime ∧ ¬ q ∣ 6 * a :=
      fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      apply (Nat.coprime_primes hp.1 (hss q hq).1).mpr
      intro heq
      exact hps (heq ▸ hq)
    rw [prod_insert hps, rootCount_mul a hcop, rootCount_prime hp.1 hp.2, ih hss,
      card_insert_of_notMem hps, pow_succ]
    ring

lemma divisors_card_squarefree {d : ℕ} (hd : Squarefree d) :
    d.divisors.card = 2 ^ d.primeFactors.card := by
  rw [Nat.card_divisors hd.ne_zero]
  calc
    (∏ p ∈ d.primeFactors, (d.factorization p + 1)) = ∏ _p ∈ d.primeFactors, 2 := by
      apply prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := by simp

lemma rootCount_squarefree {a d : ℕ} (hd : Squarefree d)
    (hda : Nat.Coprime d (6 * a)) : rootCount a d = d.divisors.card := by
  rw [divisors_card_squarefree hd]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply rootCount_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact ⟨hpp, hpp.coprime_iff_not_dvd.mp
    (hda.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))⟩

lemma rootCount_eq_count (a d : ℕ) (hd : d ≠ 0) :
    rootCount a d = Nat.count (fun n => d ∣ pairValue a n) d := by
  classical
  letI : NeZero d := ⟨hd⟩
  unfold rootCount pairRoots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.count_eq_card_filter_range]
  symm
  apply Finset.card_bij (fun (n : ℕ) _ => (n : ZMod d))
  · intro n hn
    simp only [mem_filter, mem_univ, true_and]
    have h := (ZMod.natCast_eq_zero_iff (pairValue a n) d).mpr (mem_filter.mp hn).2
    simpa only [pairValue, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h
  · intro m hm n hn heq
    have h := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hm).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hn).1)] using h
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr x.val_lt, ?_⟩
    apply (ZMod.natCast_eq_zero_iff (pairValue a x.val) d).mp
    simpa only [pairValue, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_zmod_val] using (mem_filter.mp hx).2

lemma pairValue_periodic (a d q n : ℕ) :
    d ∣ pairValue a (q * d + n) ↔ d ∣ pairValue a n := by
  have h : q * d + n ≡ n [MOD d] := by simp [Nat.ModEq]
  exact (h.mul (((Nat.ModEq.refl (2 * a)).mul h).add (Nat.ModEq.refl 1))).dvd_iff dvd_rfl

lemma pair_count_blocks (a d q : ℕ) :
    Nat.count (fun n => d ∣ pairValue a n) (q * d) =
      q * Nat.count (fun n => d ∣ pairValue a n) d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.count_add]
    simp_rw [pairValue_periodic]
    rw [ih]
    ring

lemma pair_count_div_mod (a d N : ℕ) :
    Nat.count (fun n => d ∣ pairValue a n) N =
      (N / d) * Nat.count (fun n => d ∣ pairValue a n) d +
        Nat.count (fun n => d ∣ pairValue a n) (N % d) := by
  conv_lhs => rw [← Nat.div_add_mod N d]
  rw [Nat.mul_comm d (N / d)]
  rw [Nat.count_add, pair_count_blocks]
  simp_rw [pairValue_periodic]

lemma pair_count_remainder (a d N : ℕ) (hd : d ≠ 0) :
    |(Nat.count (fun n => d ∣ pairValue a n) N : ℝ) -
      (rootCount a d : ℝ) / (d : ℝ) * (N : ℝ)| ≤ (d : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hcount : (rootCount a d : ℝ) ≤ d := by
    rw [rootCount_eq_count a d hd]
    exact_mod_cast (Nat.count_le (p := fun n => d ∣ pairValue a n) (n := d))
  have htail :
      (Nat.count (fun n => d ∣ pairValue a n) (N % d) : ℝ) ≤ d := by
    exact_mod_cast (Nat.count_le (p := fun n => d ∣ pairValue a n) (n := N % d)).trans
      (Nat.mod_lt N (Nat.pos_of_ne_zero hd)).le
  have hprod : (rootCount a d : ℝ) / (d : ℝ) * (N % d : ℕ) ≤ d := by
    calc
      (rootCount a d : ℝ) / (d : ℝ) * (N % d : ℕ) ≤ 1 * (N % d : ℕ) :=
        mul_le_mul_of_nonneg_right ((div_le_one hdpos).mpr hcount) (by positivity)
      _ ≤ d := by
        rw [one_mul]
        exact_mod_cast (Nat.mod_lt N (Nat.pos_of_ne_zero hd)).le
  have heq : (Nat.count (fun n => d ∣ pairValue a n) N : ℝ) -
      (rootCount a d : ℝ) / (d : ℝ) * (N : ℝ) =
      (Nat.count (fun n => d ∣ pairValue a n) (N % d) : ℝ) -
        (rootCount a d : ℝ) / (d : ℝ) * (N % d : ℕ) := by
    rw [pair_count_div_mod, ← rootCount_eq_count a d hd]
    push_cast
    have hN : (N : ℝ) = (N / d : ℕ) * (d : ℝ) + (N % d : ℕ) := by
      exact_mod_cast (by simpa only [Nat.mul_comm d] using (Nat.div_add_mod N d).symm :
        N = N / d * d + N % d)
    rw [hN]
    field_simp
    ring
  rw [heq]
  apply abs_le.mpr
  have hnonneg : (0 : ℝ) ≤ (rootCount a d : ℝ) / (d : ℝ) * (N % d : ℕ) := by positivity
  have htailnonneg : (0 : ℝ) ≤ (Nat.count (fun n => d ∣ pairValue a n) (N % d) : ℝ) := by positivity
  constructor <;> linarith

lemma pairSieve_rem_bound (a X z : ℕ) {d : ℕ}
    (hd : d ∣ (pairSieve a X z).prodPrimes) :
    |(pairSieve a X z).rem d| ≤ (d : ℝ) := by
  have hsf := (sievePrimes_squarefree a z).squarefree_of_dvd hd
  have hc := (sievePrimes_coprime a z).of_dvd_left hd
  rw [BoundingSieve.rem, pairSieve_multSum, ← Nat.count_eq_card_filter_range]
  change |(Nat.count (fun n => d ∣ pairValue a n) (X + 1) : ℝ) -
    sieveNu d * ((X : ℝ) + 1)| ≤ d
  rw [sieveNu_squarefree hsf, ← rootCount_squarefree hsf hc]
  simpa only [Nat.cast_add, Nat.cast_one] using pair_count_remainder a d (X + 1) hsf.ne_zero

lemma pairSieve_siftedSum (a X z : ℕ) :
    (pairSieve a X z).siftedSum =
      (((range (X + 1)).filter (fun n => Nat.Coprime (sievePrimes a z) (pairValue a n))).card : ℝ) := by
  change (∑ n ∈ (range (X + 1)).image (pairValue a),
    if Nat.Coprime (sievePrimes a z) n then (1 : ℝ) else 0) = _
  rw [sum_image]
  · simp
  · intro m _ n _ h
    exact (pairValue_strictMono a).injective h

lemma prime_pair_coprime {a z p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hq : (2 * a * p + 1).Prime) (hzp : z < p) :
    Nat.Coprime (sievePrimes a z) (pairValue a p) := by
  have hpP : Nat.Coprime (sievePrimes a z) p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hh := (mem_sievePrimeSet.mp ((prime_dvd_sievePrimes hp).mp h)).2.1
    omega
  have hqz : z < 2 * a * p + 1 := by
    have hmul := Nat.mul_le_mul_right p (by omega : 1 ≤ 2 * a)
    omega
  have hqP : Nat.Coprime (sievePrimes a z) (2 * a * p + 1) := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have hh := (mem_sievePrimeSet.mp ((prime_dvd_sievePrimes hq).mp h)).2.1
    omega
  exact hpP.mul_right hqP

lemma pairCount_le_sifted (a X z : ℕ) (ha : 1 ≤ a) :
    (pairCount a X : ℝ) ≤ (z : ℝ) + (pairSieve a X z).siftedSum := by
  have hsub :
      (range (X + 1)).filter (fun p => p.Prime ∧ (2 * a * p + 1).Prime) ⊆
        (Icc 1 z) ∪ ((range (X + 1)).filter
          (fun p => Nat.Coprime (sievePrimes a z) (pairValue a p))) := by
    intro p hp
    obtain ⟨hpX, hpp, hqp⟩ := mem_filter.mp hp
    by_cases hpz : p ≤ z
    · exact mem_union_left _ (mem_Icc.mpr ⟨hpp.one_le, hpz⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨hpX, prime_pair_coprime ha hpp hqp (lt_of_not_ge hpz)⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hbound : pairCount a X ≤ z +
      (((range (X + 1)).filter (fun p => Nat.Coprime (sievePrimes a z) (pairValue a p))).card) := by
    simpa only [pairCount, Nat.card_Icc, Nat.add_sub_cancel] using hc
  rw [pairSieve_siftedSum]
  exact_mod_cast hbound

lemma pairSieve_selbergTerms_ge_nu (a X z : ℕ) {d : ℕ}
    (hd : d ∣ (pairSieve a X z).prodPrimes) :
    (pairSieve a X z).nu d ≤ (pairSieve a X z).selbergTerms d := by
  let s := pairSieve a X z
  change s.nu d ≤ s.selbergTerms d
  rw [s.selbergTerms_apply]
  apply le_mul_of_one_le_right (s.nu_pos_of_dvd_prodPrimes hd).le
  apply Finset.one_le_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  apply (one_le_inv₀ (sub_pos.mpr (s.nu_lt_one_of_prime p hpp hpd))).mpr
  linarith [s.nu_pos_of_prime p hpp hpd]

lemma pairSieve_selbergTerms_formula (a X z : ℕ) {d : ℕ}
    (hd : d ∣ (pairSieve a X z).prodPrimes) :
    (pairSieve a X z).selbergTerms d =
      ∏ p ∈ d.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
  have hsf := (sievePrimes_squarefree a z).squarefree_of_dvd hd
  rw [BoundingSieve.selbergTerms_apply]
  change sieveNu d * (∏ p ∈ d.primeFactors, (1 - sieveNu p)⁻¹) = _
  rw [sieveNu, ArithmeticFunction.prodPrimeFactors_apply hsf.ne_zero,
    ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hp2 : (2 : ℝ) < p := by
    exact_mod_cast sievePrime_gt_two ((prime_dvd_sievePrimes hpp).mp hpd)
  change (2 : ℝ) / p * (1 - sieveNu p)⁻¹ = _
  rw [sieveNu_prime hpp]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp20 : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp

end S496

end S496_SieveResidues

noncomputable section S496_SievePairBound

open Finset
open scoped BigOperators


namespace S496

lemma nu_le_selbergTerms (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    s.nu d ≤ s.selbergTerms d := by
  rw [s.selbergTerms_apply]
  apply le_mul_of_one_le_right (s.nu_pos_of_dvd_prodPrimes hd).le
  apply Finset.one_le_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hnupos := s.nu_pos_of_prime p hpp hpd
  have hnult := s.nu_lt_one_of_prime p hpp hpd
  apply (one_le_inv₀ (by linarith : 0 < 1 - s.nu p)).mpr
  linarith

lemma denominatorCore_le_sieveG (a X M : ℕ) :
    denominatorCore a M ≤ sieveG (pairSieve a X (M * M)) (M * M) := by
  classical
  let s := pairSieve a X (M * M)
  let D := (Finset.Icc 1 (M * M)).filter
    (fun d => Squarefree d ∧ Nat.Coprime d (6 * a))
  have hsub : D ⊆ s.prodPrimes.divisors := by
    intro d hd
    obtain ⟨hdM, hsf, hcop⟩ := Finset.mem_filter.mp hd
    apply Nat.mem_divisors.mpr
    exact ⟨squarefree_dvd_sievePrimes hsf (Finset.mem_Icc.mp hdM).2 hcop,
      sievePrimes_ne_zero a (M * M)⟩
  calc
    denominatorCore a M ≤ ∑ d ∈ D, if d ≤ M * M then s.selbergTerms d else 0 := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdM, hsf, hcop⟩ := Finset.mem_filter.mp hd
      rw [if_pos (Finset.mem_Icc.mp hdM).2]
      change (d.divisors.card : ℝ) / (d : ℝ) ≤ s.selbergTerms d
      rw [← sieveNu_squarefree hsf]
      exact nu_le_selbergTerms s (Nat.dvd_of_mem_divisors
        (hsub (Finset.mem_filter.mpr ⟨hdM, hsf, hcop⟩)))
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, if d ≤ M * M then s.selbergTerms d else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hd _
      split_ifs
      · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
      · rfl
    _ = sieveG (pairSieve a X (M * M)) (M * M) := rfl

def sieveCutoff (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊

lemma sieveCutoff_pos {X : ℕ} (hX : 1 ≤ X) : 1 ≤ sieveCutoff X := by
  unfold sieveCutoff
  apply Nat.le_floor
  simpa only [Nat.cast_one] using (Real.one_le_rpow
    (show (1 : ℝ) ≤ X by exact_mod_cast hX) (show (0 : ℝ) ≤ 1 / 32 by norm_num))

lemma sieveCutoff_log {X : ℕ} (hX : 1 ≤ X) :
    Real.log (X : ℝ) / 32 ≤ Real.log ((sieveCutoff X : ℝ) + 1) := by
  have hxpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hm := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 32 : ℝ))
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hxpos (1 / 32 : ℝ)) hm.le
  rw [Real.log_rpow hxpos] at hlog
  dsimp [sieveCutoff]
  nlinarith

lemma sieveCutoff_error {X : ℕ} (hX : 1 ≤ X) :
    ((sieveCutoff X * sieveCutoff X : ℕ) : ℝ) +
      ((sieveCutoff X * sieveCutoff X : ℕ) : ℝ) ^ 6 ≤
      2 * (X : ℝ) ^ (3 / 8 : ℝ) := by
  have hx : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hfloor : (sieveCutoff X : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hx _)
  have h2 : (sieveCutoff X : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 16 : ℝ) := by
    calc
      _ ≤ ((X : ℝ) ^ (1 / 32 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 2
      _ = _ := by rw [← Real.rpow_mul_natCast hx]; norm_num
  have h12 : (sieveCutoff X : ℝ) ^ 12 ≤ (X : ℝ) ^ (3 / 8 : ℝ) := by
    calc
      _ ≤ ((X : ℝ) ^ (1 / 32 : ℝ)) ^ 12 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 12
      _ = _ := by rw [← Real.rpow_mul_natCast hx]; norm_num
  have hsmall := h2.trans (Real.rpow_le_rpow_of_exponent_le hx1
    (show (1 / 16 : ℝ) ≤ 3 / 8 by norm_num))
  push_cast
  nlinarith

lemma sieveCutoff_main {a X : ℕ} (hX : 2 ≤ X) :
    ((X : ℝ) + 1) * 36 * Real.sqrt (a : ℝ) /
      Real.log ((sieveCutoff X : ℝ) + 1) ^ 2 ≤
      73728 * Real.sqrt (a : ℝ) * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hxlog : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hmlog := sieveCutoff_log (show 1 ≤ X by omega)
  have hmsq : Real.log (X : ℝ) ^ 2 / 1024 ≤
      Real.log ((sieveCutoff X : ℝ) + 1) ^ 2 := by
    have hmsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log (X : ℝ) / 32) hmlog 2
    nlinarith
  have hden : 0 < Real.log (X : ℝ) ^ 2 / 1024 := by positivity
  calc
    _ ≤ ((X : ℝ) + 1) * 36 * Real.sqrt (a : ℝ) /
        (Real.log (X : ℝ) ^ 2 / 1024) :=
      div_le_div_of_nonneg_left (by positivity) hden hmsq
    _ = (((X : ℝ) + 1) * 36864 * Real.sqrt (a : ℝ)) /
        Real.log (X : ℝ) ^ 2 := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hsqrt := Real.sqrt_nonneg (a : ℝ)
      nlinarith

lemma pairCount_bound_from_cutoff (a X : ℕ) (hX : 2 ≤ X)
    (hbound : (pairCount a X : ℝ) ≤
      ((sieveCutoff X * sieveCutoff X : ℕ) : ℝ) +
        ((X : ℝ) + 1) * 36 * Real.sqrt (a : ℝ) /
          Real.log ((sieveCutoff X : ℝ) + 1) ^ 2 +
        ((sieveCutoff X * sieveCutoff X : ℕ) : ℝ) ^ 6) :
    (pairCount a X : ℝ) ≤
      73728 * Real.sqrt (a : ℝ) * (X : ℝ) / Real.log (X : ℝ) ^ 2 +
        2 * (X : ℝ) ^ (3 / 8 : ℝ) := by
  have hmain := sieveCutoff_main (a := a) hX
  have herr := sieveCutoff_error (show 1 ≤ X by omega)
  linarith

lemma pairSieve_main_bound (a X M : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (hcore : Real.log ((M : ℝ) + 1) ^ 2 / (36 * Real.sqrt (a : ℝ)) ≤
      denominatorCore a M) :
    (pairSieve a X (M * M)).totalMass /
      sieveG (pairSieve a X (M * M)) (M * M) ≤
      ((X : ℝ) + 1) * 36 * Real.sqrt (a : ℝ) / Real.log ((M : ℝ) + 1) ^ 2 := by
  have haz : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hsqrt : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr haz
  have hlog : 0 < Real.log ((M : ℝ) + 1) := by
    apply Real.log_pos
    have hmpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    linarith
  have hGpos := sieveG_pos (pairSieve a X (M * M)) (show 1 ≤ M * M by nlinarith)
  have hG := hcore.trans (denominatorCore_le_sieveG a X M)
  have hprod := (div_le_iff₀ (show 0 < 36 * Real.sqrt (a : ℝ) by positivity)).mp hG
  change ((X : ℝ) + 1) / sieveG (pairSieve a X (M * M)) (M * M) ≤ _
  apply (div_le_iff₀ hGpos).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < Real.log ((M : ℝ) + 1) ^ 2 by positivity)).mpr
  have hmass : 0 ≤ (X : ℝ) + 1 := by positivity
  have h := mul_le_mul_of_nonneg_left hprod hmass
  nlinarith

lemma pairCount_sieve_bound (a X M : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M) :
    (pairCount a X : ℝ) ≤ ((M * M : ℕ) : ℝ) +
      ((X : ℝ) + 1) * 36 * Real.sqrt (a : ℝ) / Real.log ((M : ℝ) + 1) ^ 2 +
      ((M * M : ℕ) : ℝ) ^ 6 := by
  have hcount := pairCount_le_sifted a X (M * M) ha
  have hweak := weak_selberg_bound (pairSieve a X (M * M)) (M * M)
    (show 1 ≤ M * M by nlinarith)
    (fun d hd => pairSieve_nu_lower a X (M * M) hd)
    (fun d hd => pairSieve_rem_bound a X (M * M) hd)
  have hmain := pairSieve_main_bound a X M ha hM (denominatorCore_lower a M ha hM)
  linarith

theorem pairCount_upper_bound (a X : ℕ) (ha : 1 ≤ a) (hX : 2 ≤ X) :
    (pairCount a X : ℝ) ≤
      73728 * Real.sqrt (a : ℝ) * (X : ℝ) / Real.log (X : ℝ) ^ 2 +
        2 * (X : ℝ) ^ (3 / 8 : ℝ) := by
  apply pairCount_bound_from_cutoff a X hX
  exact pairCount_sieve_bound a X (sieveCutoff X) ha
    (sieveCutoff_pos (show 1 ≤ X by omega))

end S496

end S496_SievePairBound

noncomputable section S496_AsymptoticFinish

open Finset Filter
open scoped BigOperators Topology

namespace S496

noncomputable def badPrimes (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X + 1)).filter (fun p => p.Prime ∧ 2 < p ∧
    ∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ (q % 24 = 1 ∨ q % 24 = 23) ∧
      q ∣ 2 ^ p - 1 ∧ q ∣ 3 ^ p - 1 ∧ q ≤ p * Nat.sqrt (Nat.log 2 X))

lemma multiplier_of_witness {p q K : ℕ} (hp : 0 < p) (hq : q.Prime)
    (hdiv : 2 * p ∣ q - 1) (hbound : q ≤ p * K) :
    ∃ a ∈ Finset.Icc 1 K, q = 2 * a * p + 1 := by
  obtain ⟨a, ha⟩ := hdiv
  have hqa : q = 2 * a * p + 1 := by
    have hsub := Nat.sub_add_cancel hq.one_le
    rw [ha] at hsub
    nlinarith
  have ha1 : 1 ≤ a := by
    by_contra h
    have : a = 0 := by omega
    simp only [this, mul_zero, zero_mul, zero_add] at hqa
    exact hq.ne_one hqa
  refine ⟨a, Finset.mem_Icc.mpr ⟨ha1, ?_⟩, hqa⟩
  have haK : a * p ≤ K * p := by nlinarith
  exact Nat.le_of_mul_le_mul_right haK hp

lemma badPrimes_card_le_sum (X : ℕ) :
    (badPrimes X).card ≤
      ∑ a ∈ Finset.Icc 1 (Nat.sqrt (Nat.log 2 X)), pairCount a X := by
  classical
  let pairs := fun a => (Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ (2 * a * p + 1).Prime)
  have hsub : badPrimes X ⊆
      (Finset.Icc 1 (Nat.sqrt (Nat.log 2 X))).biUnion pairs := by
    intro p hp
    obtain ⟨hpX, hpP, hp2, q, hqP, hdiv, _, _, _, hq⟩ :=
      Finset.mem_filter.mp hp
    obtain ⟨a, ha, he⟩ := multiplier_of_witness (by omega) hqP hdiv hq
    refine Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
    exact Finset.mem_filter.mpr ⟨hpX, hpP, he ▸ hqP⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)

abbrev cutoff (X : ℕ) : ℕ := Nat.sqrt (Nat.log 2 X)

lemma cutoff_tendsto : Tendsto cutoff atTop atTop := by
  apply tendsto_atTop.2
  intro B
  refine Filter.eventually_atTop.2 ⟨2 ^ (B * B), ?_⟩
  intro X hX
  exact Nat.le_sqrt.mpr (Nat.le_log_of_pow_le (by norm_num) hX)

lemma natlog_mul_log_le (X : ℕ) (hX : X ≠ 0) :
    (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
  have hp : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hX
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 X) hp
  simpa only [Real.log_pow] using hl

lemma cutoff_sq_log_le (X : ℕ) (hX : X ≠ 0) :
    (cutoff X : ℝ)^2 * Real.log 2 ≤ Real.log X := by
  have hk : (cutoff X : ℝ)^2 ≤ (Nat.log 2 X : ℝ) := by
    exact_mod_cast (show cutoff X ^ 2 ≤ Nat.log 2 X by
      simpa only [pow_two] using Nat.sqrt_le (Nat.log 2 X))
  exact (mul_le_mul_of_nonneg_right hk (Real.log_nonneg (by norm_num))).trans
    (natlog_mul_log_le X hX)

lemma cutoff_log_le (X : ℕ) (hX : X ≠ 0) :
    (cutoff X : ℝ) * Real.log 2 ≤ Real.log X := by
  have hk : (cutoff X : ℝ) ≤ (Nat.log 2 X : ℝ) := by
    exact_mod_cast Nat.sqrt_le_self (Nat.log 2 X)
  exact (mul_le_mul_of_nonneg_right hk (Real.log_nonneg (by norm_num))).trans
    (natlog_mul_log_le X hX)

lemma cutoff_ratio_tendsto :
    Tendsto (fun X : ℕ => (cutoff X : ℝ) * Real.sqrt (cutoff X) / Real.log X)
      atTop (𝓝 0) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun X : ℕ => Real.log 2 * Real.sqrt (cutoff X)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop h2
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp cutoff_tendsto))
  apply squeeze_zero' (Filter.Eventually.of_forall fun X =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      (Real.log_natCast_nonneg X)) ?_ (by simpa only [one_div] using ht.inv_tendsto_atTop)
  filter_upwards [eventually_ge_atTop (2 : ℕ), cutoff_tendsto.eventually_ge_atTop 1]
    with X hX hK
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hKpos : (0 : ℝ) < cutoff X := by exact_mod_cast (show 0 < cutoff X by omega)
  have hsqrt := Real.sq_sqrt (le_of_lt hKpos)
  change (cutoff X : ℝ) * Real.sqrt (cutoff X) / Real.log X ≤
    (Real.log 2 * Real.sqrt (cutoff X))⁻¹
  rw [← one_div]
  apply (div_le_div_iff₀ hlog (mul_pos h2 (Real.sqrt_pos.mpr hKpos))).mpr
  calc
    (cutoff X : ℝ) * Real.sqrt (cutoff X) *
        (Real.log 2 * Real.sqrt (cutoff X)) = (cutoff X : ℝ)^2 * Real.log 2 := by
      calc
        _ = (cutoff X : ℝ) * Real.log 2 * (Real.sqrt (cutoff X))^2 := by ring
        _ = _ := by rw [hsqrt]; ring
    _ ≤ 1 * Real.log X := by simpa using cutoff_sq_log_le X (by omega)

lemma cutoff_error_tendsto :
    Tendsto (fun X : ℕ => (cutoff X : ℝ) * Real.log X / (X : ℝ) ^ (5 / 8 : ℝ))
      atTop (𝓝 0) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun X : ℕ =>
      (Real.log (X : ℝ))^2 / (X : ℝ) ^ (5 / 8 : ℝ) / Real.log 2) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 5 / 8)).tendsto_div_nhds_zero
    have hc := (h.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2)
    simpa only [Function.comp_apply, Real.rpow_two, zero_div] using hc
  apply squeeze_zero' (Filter.Eventually.of_forall fun X =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg X))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ ht
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
  have hlog := Real.log_natCast_nonneg X
  have hpow : 0 < (X : ℝ) ^ (5 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hk := mul_le_mul_of_nonneg_right (cutoff_log_le X (by omega)) hlog
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right ?_ hpow.le
  apply (le_div_iff₀ h2).mpr
  nlinarith

lemma oddPrimes_lower : ∀ᶠ X : ℕ in atTop,
    (Real.log 2 / 2) * ((X : ℝ) / Real.log X) ≤ ((oddPrimes X).card : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun X : ℕ => ((X + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hs := ht.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 8 by positivity))
  filter_upwards [hs, eventually_ge_atTop (2 : ℕ)] with X hs hX
  have hx : (0 : ℝ) < X := by positivity
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hl1 : 0 ≤ Real.log ((X + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X + 1 by omega))
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hl1,
    abs_of_nonneg (show (0 : ℝ) ≤ ((X + 1 : ℕ) : ℝ) by positivity)] at hs
  have hsmall : Real.log ((X + 1 : ℕ) : ℝ) ≤ (Real.log 2 / 4) * X := by
    push_cast at hs ⊢
    have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    nlinarith
  have hmono : Real.log (X : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) := by
    exact Real.log_le_log hx (by push_cast; linarith)
  have hp := Chebyshev.pi_ge X
  have hc : ((oddPrimes X).card : ℝ) + 1 = (Nat.primeCounting X : ℝ) := by
    exact_mod_cast oddPrimes_card X hX
  have hmul : (X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1) ≤
      (Nat.primeCounting X : ℝ) * Real.log X := (div_le_iff₀ hl).mp hp
  rw [← hc] at hmul
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hl).mpr
  push_cast at hsmall hmono
  nlinarith

lemma badPrimes_bound (C : ℝ) (hC : 0 ≤ C)
    (hpair : ∀ (a X : ℕ), 1 ≤ a → 2 ≤ X →
      (pairCount a X : ℝ) ≤ C * Real.sqrt a * X / (Real.log X)^2 +
        2 * (X : ℝ) ^ (3 / 8 : ℝ)) (X : ℕ) (hX : 2 ≤ X) :
    ((badPrimes X).card : ℝ) ≤
      C * (cutoff X : ℝ) * Real.sqrt (cutoff X) * X / (Real.log X)^2 +
        2 * (cutoff X : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := by
  calc
    ((badPrimes X).card : ℝ) ≤
        ∑ a ∈ Finset.Icc 1 (cutoff X), (pairCount a X : ℝ) := by
      exact_mod_cast badPrimes_card_le_sum X
    _ ≤ ∑ _a ∈ Finset.Icc 1 (cutoff X),
        (C * Real.sqrt (cutoff X) * X / (Real.log X)^2 +
          2 * (X : ℝ) ^ (3 / 8 : ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      have ha1 := (Finset.mem_Icc.mp ha).1
      have haK := (Finset.mem_Icc.mp ha).2
      refine (hpair a X ha1 hX).trans ?_
      gcongr
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel]
      ring

noncomputable def relativeError (C : ℝ) (X : ℕ) : ℝ :=
  C * ((cutoff X : ℝ) * Real.sqrt (cutoff X) / Real.log X) +
    2 * ((cutoff X : ℝ) * Real.log X / (X : ℝ) ^ (5 / 8 : ℝ))

lemma relativeError_tendsto (C : ℝ) :
    Tendsto (relativeError C) atTop (𝓝 0) := by
  unfold relativeError
  have h := (cutoff_ratio_tendsto.const_mul C).add (cutoff_error_tendsto.const_mul 2)
  simpa only [mul_zero, zero_add] using h

lemma relativeError_mul (C : ℝ) (X : ℕ) (hX : 2 ≤ X) :
    relativeError C X * ((X : ℝ) / Real.log X) =
      C * (cutoff X : ℝ) * Real.sqrt (cutoff X) * X / (Real.log X)^2 +
        2 * (cutoff X : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := by
  have hx : (0 : ℝ) < X := by positivity
  have hl : Real.log (X : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < X by omega))).ne'
  have hp : (X : ℝ) ^ (5 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have he : (X : ℝ) ^ (3 / 8 : ℝ) = (X : ℝ) / (X : ℝ) ^ (5 / 8 : ℝ) := by
    simpa only [show (1 : ℝ) - 5 / 8 = 3 / 8 by norm_num, Real.rpow_one]
      using Real.rpow_sub hx 1 (5 / 8)
  rw [he]
  unfold relativeError
  field_simp

lemma eventual_card_bound_of_pair_bound (C : ℝ) (hC : 0 ≤ C)
    (hpair : ∀ (a X : ℕ), 1 ≤ a → 2 ≤ X →
      (pairCount a X : ℝ) ≤ C * Real.sqrt a * X / (Real.log X)^2 +
        2 * (X : ℝ) ^ (3 / 8 : ℝ)) :
    ∀ᶠ X : ℕ in atTop, 3 * (badPrimes X).card ≤ (oddPrimes X).card := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := (relativeError_tendsto C).eventually_lt_const
    (show 0 < Real.log 2 / 6 by positivity)
  filter_upwards [he, oddPrimes_lower, eventually_ge_atTop (2 : ℕ)] with X he hp hX
  have hx : (0 : ℝ) ≤ (X : ℝ) / Real.log X :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hb := badPrimes_bound C hC hpair X hX
  rw [← relativeError_mul C X hX] at hb
  have hmul := mul_le_mul_of_nonneg_right he.le hx
  have hresult : (3 : ℝ) * (badPrimes X).card ≤ (oddPrimes X).card := by
    nlinarith
  exact_mod_cast hresult


end S496

end S496_AsymptoticFinish

noncomputable section S496_Target

open Finset Filter
open scoped BigOperators Topology

namespace S496

theorem step_statement :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      3 * {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ (q % 24 = 1 ∨ q % 24 = 23) ∧
          q ∣ 2 ^ p - 1 ∧ q ∣ 3 ^ p - 1 ∧ q ≤ p * Nat.sqrt (Nat.log 2 X)}.ncard
      ≤ {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X}.ncard := by
  classical
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (eventual_card_bound_of_pair_bound 73728 (by norm_num) pairCount_upper_bound)
  refine ⟨X₀, fun X hX => ?_⟩
  have hbad : {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X ∧
      ∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ (q % 24 = 1 ∨ q % 24 = 23) ∧
        q ∣ 2 ^ p - 1 ∧ q ∣ 3 ^ p - 1 ∧ q ≤ p * Nat.sqrt (Nat.log 2 X)} =
      (badPrimes X : Set ℕ) := by
    ext p
    simp only [badPrimes, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_ofPred_eq, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hp, hp2, hpX, hq⟩
      exact ⟨hpX, hp, hp2, hq⟩
    · rintro ⟨hpX, hp, hp2, hq⟩
      exact ⟨hp, hp2, hpX, hq⟩
  have hgood : {p : ℕ | p.Prime ∧ 2 < p ∧ p ≤ X} = (oddPrimes X : Set ℕ) := by
    ext p
    simp only [oddPrimes, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_ofPred_eq, Nat.lt_succ_iff]
    tauto
  rw [hbad, hgood, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact hX₀ X hX

end S496

end S496_Target

theorem OMA.solution : OMA.R_Erdos770_erdos_770_variants_three_R1.H1 := by
  exact S496.step_statement
