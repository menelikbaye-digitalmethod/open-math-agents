import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R41

/-! A bound for unitary perfect numbers coprime to three. -/

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)

namespace PrimeToThree

def ratio (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

lemma ratio_one_le (q : ℕ) : 1 ≤ ratio q := by
  unfold ratio
  exact le_add_of_nonneg_right (by positivity)

lemma ratio_antitone {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : ratio y ≤ ratio x := by
  unfold ratio
  exact add_le_add_right (one_div_le_one_div_of_le
    (by exact_mod_cast hx : (0 : ℚ) < x) (by exact_mod_cast hxy : (x : ℚ) ≤ y)) _

def bound : ℕ → ℚ
  | 0 => 1
  | k + 1 => ratio (6 * k + 7) * bound k

lemma bound_nonneg (k : ℕ) : 0 ≤ bound k := by
  induction k with
  | zero => norm_num [bound]
  | succ k ih => exact mul_nonneg (zero_le_one.trans (ratio_one_le _)) ih

lemma bound_mono : Monotone bound := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_mul_of_one_le_left (bound_nonneg k) (ratio_one_le _)

lemma prod_bound (S : Finset ℕ) : ∏ j ∈ S, ratio (6 * j + 7) ≤ bound S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [bound]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (hlt x hx)
    have hcard : s.card ≤ a := by simpa using Finset.card_le_card hsub
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, bound]
    exact mul_le_mul (ratio_antitone (by omega) (by omega)) ih
      (Finset.prod_nonneg fun _ _ => zero_le_one.trans (ratio_one_le _))
      (zero_le_one.trans (ratio_one_le _))

set_option maxRecDepth 10000 in
lemma small_bound : ratio (2 ^ 2) * bound 9 < 2 := by decide +kernel

set_option maxRecDepth 10000 in
lemma large_bound : ratio (2 ^ 9) * bound 49 < 2 := by decide +kernel

lemma perfect_ratio {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  let Q (p : ℕ) := p ^ n.factorization p
  have hc (p) (hp : p ∈ n.primeFactors) :
      ratio (Q p) = (1 + (Q p : ℚ)) / (Q p : ℚ) := by
    have hp0 : 0 < Q p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hq : (Q p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
    unfold ratio
    field_simp
    ring
  have hnum : ∏ p ∈ n.primeFactors, (1 + (Q p : ℚ)) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : ∏ p ∈ n.primeFactors, (Q p : ℚ) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  change ∏ p ∈ n.primeFactors, ratio (Q p) = 2
  rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib, hnum, hden]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast hn.2.ne')

lemma index_eq {q : ℕ} (hlarge : 1 < q) (hodd : q % 2 = 1) (hmod : q % 3 = 1) :
    6 * ((q - 7) / 6) + 7 = q := by
  have h2 := Nat.mod_mod_of_dvd q (by decide : 2 ∣ 6)
  have h3 := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 6)
  omega

lemma odd_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1) :
    (∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p)) ≤
      bound (padicValNat 2 n + 1) := by
  let S := n.primeFactors.erase 2
  let Q (p : ℕ) := p ^ n.factorization p
  let idx (p : ℕ) := (Q p - 7) / 6
  have he (p) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hp)).ne'
  have hidx (p) (hp : p ∈ S) : 6 * idx p + 7 = Q p := by
    obtain ⟨hp2, hp'⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp'
    exact index_eq (one_lt_pow₀ hprime.one_lt (he p hp'))
      (Nat.odd_iff.mp ((hprime.odd_of_ne_two hp2).pow)) (hm p hp')
  have hinj : Set.InjOn idx (S : Set ℕ) := by
    intro x hx y hy hxy
    have hq : Q x = Q y := by rw [← hidx x hx, ← hidx y hy, hxy]
    have hx' := Finset.mem_of_mem_erase hx
    have hy' := Finset.mem_of_mem_erase hy
    have hxq : (Q x).primeFactors = {x} :=
      Nat.primeFactors_prime_pow (he x hx') (Nat.prime_of_mem_primeFactors hx')
    have hyq : (Q y).primeFactors = {y} :=
      Nat.primeFactors_prime_pow (he y hy') (Nat.prime_of_mem_primeFactors hy')
    exact Finset.singleton_inj.mp (hxq.symm.trans ((congrArg Nat.primeFactors hq).trans hyq))
  have hcard : S.card ≤ padicValNat 2 n + 1 := by
    simpa only [S, Finset.filter_ne'] using card_odd_primeFactors_le hn
  calc
    ∏ p ∈ S, ratio (Q p) = ∏ p ∈ S, ratio (6 * idx p + 7) :=
      Finset.prod_congr rfl fun p hp => congrArg ratio (hidx p hp).symm
    _ = ∏ j ∈ S.image idx, ratio (6 * j + 7) :=
      (Finset.prod_image (f := fun j => ratio (6 * j + 7)) hinj).symm
    _ ≤ bound (S.image idx).card := prod_bound _
    _ ≤ bound (padicValNat 2 n + 1) := bound_mono (Finset.card_image_le.trans hcard)

lemma small_exponent {a : ℕ} (ha : 2 ≤ a) (he : Even a) (hlt : a < 50) :
    ratio (2 ^ a) * bound (a + 1) < 2 := by
  by_cases h : a ≤ 8
  · refine lt_of_le_of_lt ?_ small_bound
    exact mul_le_mul (ratio_antitone (by decide) (Nat.pow_le_pow_right (by decide) ha))
      (bound_mono (by omega)) (bound_nonneg _) (zero_le_one.trans (ratio_one_le _))
  · refine lt_of_le_of_lt ?_ large_bound
    obtain ⟨k, hk⟩ := he
    exact mul_le_mul (ratio_antitone (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
      (bound_mono (by omega)) (bound_nonneg _) (zero_le_one.trans (ratio_one_le _))

end PrimeToThree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R41.H1 := by
  intro n hn h3
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 := two_dvd_of_isUnitaryPerfect hn
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hadd (p) (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  have hn3 : ¬ 3 ∣ 2 * n := fun h => h3 ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
  have hm (p) (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
    have hq : p ^ n.factorization p ∣ n :=
      ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn0).mpr le_rfl
    have h0 : ¬ 3 ∣ p ^ n.factorization p := fun hd => h3 (hd.trans hq)
    have h1 : ¬ 3 ∣ 1 + p ^ n.factorization p := fun hd => hn3 (hd.trans (hadd p hp))
    omega
  let a := padicValNat 2 n
  have ha : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have he : Even a := by
    rw [Nat.even_iff]
    by_contra h
    have hd := three_dvd_two_pow_add_one (m := a) (by omega)
    exact hn3 (hd.trans (by simpa [ha, add_comm] using hadd 2 hmem))
  refine ⟨he, ?_, fun p hp _ => hm p hp⟩
  change 50 ≤ a
  by_contra! hlt
  have hpos : 0 < a := ha ▸ Nat.prime_two.factorization_pos_of_dvd hn0 h2
  have hlo : 2 ≤ a := by
    have := Nat.even_iff.mp he
    omega
  have hprod := n.primeFactors.mul_prod_erase
    (fun p => PrimeToThree.ratio (p ^ n.factorization p)) hmem
  rw [PrimeToThree.perfect_ratio hn, ha] at hprod
  have hle := mul_le_mul_of_nonneg_left (PrimeToThree.odd_product hn hm)
    (zero_le_one.trans (PrimeToThree.ratio_one_le (2 ^ a)))
  exact (not_lt_of_ge (hprod ▸ hle)) (PrimeToThree.small_exponent hlo he hlt)
