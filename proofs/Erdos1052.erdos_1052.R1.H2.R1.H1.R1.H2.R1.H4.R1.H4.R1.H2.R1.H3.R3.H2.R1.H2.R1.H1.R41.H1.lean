import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H1_R41

/-! A lower bound on the exponent of two for unitary perfect numbers coprime to three. -/

namespace OMA.FreiBound

open Finset

def factor (q : ℕ) : ℚ := 1 + (q : ℚ)⁻¹

lemma factor_nonneg (q : ℕ) : 0 ≤ factor q := by
  unfold factor
  positivity

lemma factor_anti {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : factor q ≤ factor p := by
  unfold factor
  exact add_le_add le_rfl (inv_anti₀ (by exact_mod_cast hp) (by exact_mod_cast hpq))

/-- Product of the first k factors with denominators 7, 13, 19, and so on. -/
def bound : ℕ → ℚ
  | 0 => 1
  | k + 1 => factor (6 * k + 7) * bound k

lemma bound_nonneg (k : ℕ) : 0 ≤ bound k := by
  induction k with
  | zero => norm_num [bound]
  | succ k ih => exact mul_nonneg (factor_nonneg _) ih

lemma bound_mono : Monotone bound := by
  apply monotone_nat_of_le_succ
  intro k
  have h : 1 ≤ factor (6 * k + 7) := by
    unfold factor
    have : (0 : ℚ) ≤ ((6 * k + 7 : ℕ) : ℚ)⁻¹ := by positivity
    linarith
  exact le_mul_of_one_le_left (bound_nonneg k) h

lemma prod_le_bound (s : Finset ℕ) :
    (∏ j ∈ s, factor (6 * j + 7)) ≤ bound s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [bound]
  | insert j s hlt ih =>
    have hj : j ∉ s := fun h => (lt_irrefl j) (hlt j h)
    have hs : s ⊆ range j := fun x hx => mem_range.mpr (hlt x hx)
    have hcard : s.card ≤ j := (card_le_card hs).trans_eq (card_range _)
    rw [prod_insert hj, card_insert_of_notMem hj, bound]
    exact mul_le_mul (factor_anti (by omega) (by omega)) ih
      (prod_nonneg fun i _ => factor_nonneg _) (factor_nonneg _)

set_option maxRecDepth 10000 in
lemma small_bound : factor 4 * bound 10 < 2 := by decide +kernel

set_option maxRecDepth 10000 in
lemma large_bound : factor 1024 * bound 49 < 2 := by decide +kernel

/-- Below exponent ten there are at most ten odd factors. From ten through forty-eight
the power of two contributes at most the factor for 1024, with at most forty-nine odd factors. -/
lemma insufficient {a k : ℕ} (ha : 2 ≤ a) (ha' : a ≤ 48) (hk : k ≤ a + 1) :
    factor (2 ^ a) * bound k < 2 := by
  by_cases h : a < 10
  · have hp : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    exact lt_of_le_of_lt (mul_le_mul (factor_anti (by decide) hp) (bound_mono (by omega))
      (bound_nonneg k) (factor_nonneg _)) small_bound
  · have hp : 2 ^ 10 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt (mul_le_mul (factor_anti (by decide) hp) (bound_mono (by omega))
      (bound_nonneg k) (factor_nonneg _)) large_bound

lemma prod_factor_eq_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, factor (p ^ n.factorization p)) = 2 := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  have hnum : (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ))) = 2 * n := by
    exact_mod_cast R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hf (p : ℕ) (hp : p ∈ n.primeFactors) :
      factor (p ^ n.factorization p) =
        (1 + ((p ^ n.factorization p : ℕ) : ℚ)) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    have hpos : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [factor, add_div, one_div, div_self hpos, add_comm]
  rw [prod_congr rfl hf, prod_div_distrib, hnum, hden]
  exact mul_div_cancel_right₀ _ hn0

lemma residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hn3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hq : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hs : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp
  have h0 : ¬ 3 ∣ p ^ n.factorization p := fun h => hn3 (h.trans hq)
  have h1 : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (h.trans hs) with h2 | h3
    · norm_num at h2
    · exact hn3 h3
  omega

lemma odd_product_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hn3 : ¬ 3 ∣ n) :
    (∏ p ∈ n.primeFactors.erase 2, factor (p ^ n.factorization p)) ≤
      bound (n.primeFactors.erase 2).card := by
  let s := n.primeFactors.erase 2
  let q (p : ℕ) := p ^ n.factorization p
  let index (p : ℕ) := (q p - 7) / 6
  have hexp {p : ℕ} (hp : p ∈ s) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hp))
  have hindex (p : ℕ) (hp : p ∈ s) : 6 * index p + 7 = q p := by
    obtain ⟨hp2, hpn⟩ := mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hlarge : 1 < q p := one_lt_pow₀ hprime.one_lt (hexp hp).ne'
    have hodd : q p % 2 = 1 := Nat.odd_iff.mp ((hprime.odd_of_ne_two hp2).pow)
    have hthree : q p % 3 = 1 := residue hn hn3 hpn
    have hmod2 := Nat.mod_mod_of_dvd (q p) (by decide : 2 ∣ 6)
    have hmod3 := Nat.mod_mod_of_dvd (q p) (by decide : 3 ∣ 6)
    have hsix : q p % 6 = 1 := by omega
    dsimp only [index]
    omega
  have hinj : Set.InjOn index s := by
    intro p hp r hr heq
    have hqr : q p = q r := by rw [← hindex p hp, ← hindex r hr, heq]
    exact ((Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pow_inj'
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr)) (hexp hp).ne' (hexp hr).ne' hqr).1
  calc
    (∏ p ∈ s, factor (q p)) = ∏ j ∈ s.image index, factor (6 * j + 7) := by
      rw [prod_image hinj]
      exact prod_congr rfl fun p hp => congrArg factor (hindex p hp).symm
    _ ≤ bound (s.image index).card := prod_le_bound _
    _ = bound s.card := by rw [card_image_of_injOn hinj]

end OMA.FreiBound

open OMA.FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H1_R41.H1 := by
  intro n hn hn3
  have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩
  have hfac := Nat.factorization_def n Nat.prime_two
  have hpos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' hd
  have heven : Even (padicValNat 2 n) := by
    rw [Nat.even_iff]
    by_contra h
    have h3 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one
      (m := padicValNat 2 n) (by omega)
    have hres := residue hn hn3 hmem
    rw [hfac] at hres
    omega
  refine ⟨heven, ?_, fun p hp _ => residue hn hn3 hp⟩
  by_contra! hsmall
  have he := Nat.even_iff.mp heven
  have hc := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  rw [Finset.filter_ne'] at hc
  have hlimit := insufficient (a := padicValNat 2 n) (by omega) (by omega) hc
  have hprod := Finset.mul_prod_erase n.primeFactors
    (fun p => factor (p ^ n.factorization p)) hmem
  rw [prod_factor_eq_two hn, hfac] at hprod
  have hle := mul_le_mul_of_nonneg_left (odd_product_le hn hn3) (factor_nonneg (2 ^ padicValNat 2 n))
  linarith
