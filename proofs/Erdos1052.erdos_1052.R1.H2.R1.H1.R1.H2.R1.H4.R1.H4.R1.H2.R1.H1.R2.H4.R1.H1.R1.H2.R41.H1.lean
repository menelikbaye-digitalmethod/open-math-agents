import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1_H2_R41
import Mathlib.Data.Nat.Prime.Int

/-! Bounds on the product of unitary divisor ratios when three does not divide the number. -/

namespace FreiBound1052

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def weight (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

def bound : ℕ → ℚ
  | 0 => 1
  | k + 1 => weight (6 * k + 7) * bound k

lemma weight_one_le (q : ℕ) : 1 ≤ weight q := by
  unfold weight
  exact le_add_of_nonneg_right (by positivity)

lemma weight_anti {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : weight y ≤ weight x := by
  unfold weight
  exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast hxy)) 1

lemma bound_nonneg (k : ℕ) : 0 ≤ bound k := by
  induction k with
  | zero => norm_num [bound]
  | succ k ih => exact mul_nonneg (zero_le_one.trans (weight_one_le _)) ih

lemma bound_mono : Monotone bound := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_mul_of_one_le_left (bound_nonneg k) (weight_one_le _)

lemma prod_le_bound (s : Finset ℕ) :
    (∏ i ∈ s, weight (6 * i + 7)) ≤ bound s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [bound]
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h => lt_irrefl _ (ha _ h)
    have hs : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (ha x hx)
    have hc : s.card ≤ a := by simpa using Finset.card_le_card hs
    rw [Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot, bound]
    exact mul_le_mul (weight_anti (by omega) (by omega)) ih
      (Finset.prod_nonneg fun _ _ => zero_le_one.trans (weight_one_le _))
      (zero_le_one.trans (weight_one_le _))

set_option maxRecDepth 4096 in
lemma bound_small : weight (2 ^ 2) * bound 9 < 2 := by decide +kernel

set_option maxRecDepth 4096 in
lemma bound_large : weight (2 ^ 9) * bound 49 < 2 := by decide +kernel

abbrev primePower (n p : ℕ) := p ^ n.factorization p

lemma power_mod_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : primePower n p % 3 = 1 := by
  have hq : ¬ 3 ∣ primePower n p := fun hd => h3 (hd.trans (Nat.ordProj_dvd n p))
  have hsucc : 1 + primePower n p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun r => 1 + primePower n r) hp
  have hq' : ¬ 3 ∣ 1 + primePower n p := by
    intro hd
    have := hd.trans hsucc
    omega
  omega

lemma prod_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, weight (primePower n p)) = 2 := by
  have hself : (∏ p ∈ n.primeFactors, (primePower n p : ℚ)) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hplus : (∏ p ∈ n.primeFactors, ((1 + primePower n p : ℕ) : ℚ)) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  calc
    _ = ∏ p ∈ n.primeFactors, ((1 + primePower n p : ℕ) : ℚ) / (primePower n p : ℚ) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hq : primePower n p ≠ 0 := pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [weight, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    _ = 2 := by
      rw [Finset.prod_div_distrib, hplus, hself]
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
      field_simp

lemma odd_power {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) : Odd (primePower n p) :=
  ((Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).odd_of_ne_two
    (Finset.mem_erase.mp hp).1).pow

lemma odd_card {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have hd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := calc
    _ = ∏ _ ∈ n.primeFactors.erase 2, 2 := by simp
    _ ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + primePower n p) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by
        rw [add_comm]
        exact even_iff_two_dvd.mp (odd_power hp).add_one)
    _ ∣ ∏ p ∈ n.primeFactors, (1 + primePower n p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
    _ = _ := prod_eq_two_mul hn
  have hc := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero (by decide : 2 ≠ 0) hn.2.ne')).mp hd
  simpa [Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Nat.prime_two.factorization_self, add_comm] using hc

lemma odd_prod_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    (∏ p ∈ n.primeFactors.erase 2, weight (primePower n p)) ≤
      bound (n.primeFactors.erase 2).card := by
  let s := n.primeFactors.erase 2
  let index := fun p => (primePower n p - 7) / 6
  have hexp (p : ℕ) (hp : p ∈ s) : n.factorization p ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hp).2)).ne'
  have hindex (p : ℕ) (hp : p ∈ s) : 6 * index p + 7 = primePower n p := by
    have hodd := Nat.odd_iff.mp (odd_power hp)
    have hmod := power_mod_three hn h3 (Finset.mem_erase.mp hp).2
    have hlt : 1 < primePower n p :=
      one_lt_pow₀ (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).one_lt (hexp p hp)
    dsimp only [index]
    omega
  have hinj : Set.InjOn index s := by
    intro p hp r hr heq
    have hpow : primePower n p = primePower n r := by rw [← hindex p hp, ← hindex r hr, heq]
    exact ((Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).pow_inj'
      (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2) (hexp p hp) (hexp r hr) hpow).1
  have h := prod_le_bound (s.image index)
  rw [Finset.card_image_of_injOn hinj, Finset.prod_image hinj] at h
  calc
    _ = ∏ p ∈ s, weight (6 * index p + 7) :=
      Finset.prod_congr rfl fun p hp => congrArg weight (hindex p hp).symm
    _ ≤ _ := h

lemma small_exponent_bound {a k : ℕ} (ha : 0 < a) (he : Even a) (h50 : a < 50)
    (hk : k ≤ a + 1) : weight (2 ^ a) * bound k < 2 := by
  obtain ⟨b, hb⟩ := he
  by_cases hsmall : a < 9
  · calc
      _ ≤ weight (2 ^ 2) * bound 9 :=
        mul_le_mul (weight_anti (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
          (bound_mono (by omega)) (bound_nonneg _) (zero_le_one.trans (weight_one_le _))
      _ < 2 := bound_small
  · calc
      _ ≤ weight (2 ^ 9) * bound 49 :=
        mul_le_mul (weight_anti (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
          (bound_mono (by omega)) (bound_nonneg _) (zero_le_one.trans (weight_one_le _))
      _ < 2 := bound_large

end FreiBound1052

open FreiBound1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1_H2_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  have h2 := two_dvd_of_isUnitaryPerfect hn
  have hm : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩
  have he : Even (n.factorization 2) := by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    have hd : 3 ∣ primePower n 2 + 1 := by
      simpa using ho.nat_add_dvd_pow_add_pow 2 1
    have hmod := power_mod_three hn h3 hm
    omega
  refine ⟨he, ?_, fun p hp _ => power_mod_three hn h3 hp⟩
  by_contra hlt
  have hprod := prod_weight hn
  rw [← Finset.mul_prod_erase _ _ hm] at hprod
  have hb : 2 ≤ weight (2 ^ n.factorization 2) * bound (n.primeFactors.erase 2).card := calc
    _ = _ := hprod.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (odd_prod_bound hn h3) (zero_le_one.trans (weight_one_le _))
  exact (not_lt_of_ge hb) (small_exponent_bound (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' h2)
    he (by omega) (odd_card hn))
