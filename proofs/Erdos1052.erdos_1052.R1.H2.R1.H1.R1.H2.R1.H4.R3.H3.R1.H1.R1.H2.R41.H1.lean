import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R41

/-! Bounds for the unitary divisor product when three does not divide the number. -/

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)

namespace OMA.FreiBound

def ratio (q : ℕ) : ℚ := (1 + (q : ℚ)) / q

lemma ratio_nonneg (q : ℕ) : 0 ≤ ratio q := by
  unfold ratio
  positivity

lemma ratio_anti {q r : ℕ} (hq : 0 < q) (h : q ≤ r) : ratio r ≤ ratio q := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hr' : (0 : ℚ) < r := by exact_mod_cast hq.trans_le h
  have h' : (q : ℚ) ≤ r := by exact_mod_cast h
  unfold ratio
  rw [div_le_div_iff₀ hr' hq']
  linarith

/-- The product of the first k factors from the progression 7, 13, 19, ... . -/
def bound : ℕ → ℚ
  | 0 => 1
  | k + 1 => bound k * ratio (6 * k + 7)

lemma bound_nonneg (k : ℕ) : 0 ≤ bound k := by
  induction k with
  | zero => decide
  | succ k ih => exact mul_nonneg ih (ratio_nonneg _)

lemma bound_mono : Monotone bound := by
  apply monotone_nat_of_le_succ
  intro k
  apply le_mul_of_one_le_right (bound_nonneg k)
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma index_prod_le (s : Finset ℕ) :
    ∏ j ∈ s, ratio (6 * j + 7) ≤ bound s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [bound]
  | insert j s hlt ih =>
    have hj : j ∉ s := fun hj => (hlt j hj).false
    -- Every smaller index belongs to the range of j.
    have hcard : s.card ≤ j := by
      simpa using Finset.card_le_card (show s ⊆ Finset.range j from
        fun i hi => Finset.mem_range.mpr (hlt i hi))
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, bound, mul_comm]
    exact mul_le_mul ih (ratio_anti (by omega) (by omega)) (ratio_nonneg _) (bound_nonneg _)

set_option maxRecDepth 8192 in
lemma small_bound : ratio (2 ^ 2) * bound 9 < 2 := by decide +kernel

set_option maxRecDepth 8192 in
lemma large_bound : ratio (2 ^ 10) * bound 49 < 2 := by decide +kernel

lemma power_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hs : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  have h0 : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans hd)
  have h2 : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro h
    have ht := h.trans hs
    omega
  omega

lemma ratio_prod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hs : (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ))) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have hn' : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hpos : (0 : ℚ) < n := by exact_mod_cast hn.2
  simp only [ratio, Finset.prod_div_distrib, hs, hn']
  exact (div_eq_iff hpos.ne').mpr rfl

lemma odd_prod_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    (∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p)) ≤
      bound (n.primeFactors.erase 2).card := by
  let S := n.primeFactors.erase 2
  -- Index each exact odd prime power by its position in the progression.
  let idx := fun p : ℕ => p ^ n.factorization p / 6 - 1
  have hexp {p : ℕ} (hp : p ∈ S) : n.factorization p ≠ 0 := by
    exact Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hp : p ∈ n.primeFactors)
  have hprime {p : ℕ} (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hval (p : ℕ) (hp : p ∈ S) : p ^ n.factorization p = 6 * idx p + 7 := by
    have hgt := Nat.one_lt_pow (hexp hp) (hprime hp).one_lt
    have ho := Nat.odd_iff.mp (((hprime hp).odd_of_ne_two (Finset.ne_of_mem_erase hp)).pow
      (n := n.factorization p))
    have hm := power_residue hn h3 (Finset.mem_of_mem_erase hp)
    have hm2 := Nat.mod_mod_of_dvd (p ^ n.factorization p) (by decide : 2 ∣ 6)
    have hm3 := Nat.mod_mod_of_dvd (p ^ n.factorization p) (by decide : 3 ∣ 6)
    dsimp [idx]
    omega
  have hinj : Set.InjOn idx S := by
    intro p hp r hr heq
    apply ((hprime hp).pow_inj' (hprime hr) (hexp hp) (hexp hr) ?_).1
    rw [hval p hp, hval r hr, heq]
  calc
    (∏ p ∈ S, ratio (p ^ n.factorization p)) =
        ∏ i ∈ S.image idx, ratio (6 * i + 7) := by
      rw [Finset.prod_image hinj]
      exact Finset.prod_congr rfl fun p hp => congrArg ratio (hval p hp)
    _ ≤ bound (S.image idx).card := index_prod_le _
    _ = bound S.card := by rw [Finset.card_image_of_injOn hinj]

lemma exponent_bound {a k : ℕ} (hpos : 0 < a) (he : Even a) (hk : k ≤ a + 1)
    (hprod : 2 ≤ ratio (2 ^ a) * bound k) : 50 ≤ a := by
  have he' := Nat.even_iff.mp he
  by_contra hsmall
  have hb {b c : ℕ} (hb : b ≤ a) (hc : k ≤ c) :
      2 ≤ ratio (2 ^ b) * bound c :=
    hprod.trans (mul_le_mul (ratio_anti (by positivity) (Nat.pow_le_pow_right (by decide) hb))
      (bound_mono hc) (bound_nonneg k) (ratio_nonneg _))
  by_cases ha : a < 10
  · exact (not_lt_of_ge (hb (b := 2) (c := 9) (by omega) (by omega))) small_bound
  · exact (not_lt_of_ge (hb (b := 10) (c := 49) (by omega) (by omega))) large_bound

end OMA.FreiBound

open OMA.FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  have hd := two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩
  have hres := power_residue hn h3 h2
  have he : Even (n.factorization 2) := by
    apply Nat.even_iff.mpr
    by_contra h
    have := three_dvd_two_pow_add_one (m := n.factorization 2) (by omega)
    omega
  refine ⟨he, ?_, fun p hp _ => power_residue hn h3 hp⟩
  have hk := card_odd_primeFactors_le hn
  rw [Finset.filter_ne', ← Nat.factorization_def n Nat.prime_two] at hk
  apply exponent_bound (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' hd) he hk
  calc
    (2 : ℚ) = ratio (2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) := by
      rw [← ratio_prod hn]
      exact (Finset.mul_prod_erase _ (fun p => ratio (p ^ n.factorization p)) h2).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (odd_prod_le hn h3) (ratio_nonneg _)
