import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R1_H2_R41

/-! Bounds on the prime-power factors of a unitary perfect number coprime to three. -/

namespace FreiBound

def ratio (q : ℕ) : ℚ := ((q : ℚ) + 1) / q

def progression : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, b => ratio b * progression k (b + 6)

lemma ratio_nonneg (q : ℕ) : 0 ≤ ratio q := by
  unfold ratio
  positivity

lemma one_le_ratio {b : ℕ} (hb : 0 < b) : 1 ≤ ratio b := by
  unfold ratio
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  linarith

lemma ratio_antitone {b q : ℕ} (hb : 0 < b) (hbq : b ≤ q) : ratio q ≤ ratio b := by
  have hq := lt_of_lt_of_le hb hbq
  unfold ratio
  rw [div_le_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hb)]
  have h : (b : ℚ) ≤ q := by exact_mod_cast hbq
  linarith

lemma one_le_progression (k b : ℕ) (hb : 0 < b) : 1 ≤ progression k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    exact one_le_mul_of_one_le_of_one_le (one_le_ratio hb) (ih (b + 6) (by omega))

lemma prod_le_progression (k : ℕ) (S : Finset ℕ) (b : ℕ) (hb : 0 < b)
    (hc : S.card ≤ k) (hs : ∀ q ∈ S, b ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ S, ratio q ≤ progression k b := by
  induction k generalizing S b with
  | zero =>
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he, progression]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simpa using one_le_progression (k + 1) b hb
    · let m := S.min' hS
      have hm : m ∈ S := S.min'_mem hS
      obtain ⟨hbm, hm6⟩ := hs m hm
      have hrest := ih (S.erase m) (b + 6) (by omega)
        (by rw [Finset.card_erase_of_mem hm]; omega) (by
          intro x hx
          obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
          have hlow : m ≤ x := S.min'_le x hxS
          have hx6 := (hs x hxS).2
          exact ⟨by omega, hx6⟩)
      rw [← Finset.mul_prod_erase S ratio hm, progression]
      exact mul_le_mul (ratio_antitone hb hbm) hrest
        (Finset.prod_nonneg fun q _ => ratio_nonneg q) (ratio_nonneg b)

set_option maxRecDepth 10000 in
lemma finite_bound : ∀ i : Fin 25, i.val ≠ 0 →
    ratio (2 ^ (2 * i.val)) * progression (2 * i.val + 1) 7 < 2 := by
  decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R1

lemma prime_power_mod {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have h0 : ¬ 3 ∣ p ^ n.factorization p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have h1 : ¬ 3 ∣ 1 + p ^ n.factorization p := fun h =>
    h3 (odd_dvd (by decide : Nat.Coprime 3 2) (h.trans (single_dvd hn hp)))
  omega

lemma ratio_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  have hnum : ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℚ) + 1) = 2 * n := by
    have h := prod_eq_two_mul hn
    simp_rw [add_comm 1] at h
    exact_mod_cast h
  have hden : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  simp only [ratio, Finset.prod_div_distrib, hnum, hden]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  exact mul_div_cancel_right₀ 2 hnq

lemma odd_product_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) ≤
      progression (padicValNat 2 n + 1) 7 := by
  let P := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  have hmem {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
  have hpr {p : ℕ} (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors (hmem hp)
  have hexp {p : ℕ} (hp : p ∈ P) : 0 < n.factorization p :=
    (hpr hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (hmem hp))
  have hinj : Set.InjOn f P := fun p hp r hr he =>
    ((hpr hp).pow_inj' (hpr hr) (hexp hp).ne' (hexp hr).ne' he).1
  change ∏ p ∈ P, ratio (f p) ≤ _
  rw [← Finset.prod_image hinj]
  apply prod_le_progression _ _ _ (by decide)
  · rw [Finset.card_image_of_injOn hinj]
    simpa only [P, Finset.filter_ne'] using card_odd_primeFactors_le hn
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hodd : Odd (f p) := ((hpr hp).odd_of_ne_two (Finset.ne_of_mem_erase hp)).pow
    have hmod2 := Nat.odd_iff.mp hodd
    have hmod3 : f p % 3 = 1 := prime_power_mod hn h3 (hmem hp)
    have hgt : 1 < f p := one_lt_pow₀ (hpr hp).one_lt (hexp hp).ne'
    constructor <;> omega

end FreiBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R1_H2_R41.H1 := by
  intro n hn h3
  have h2 : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have hm : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩
  let a := padicValNat 2 n
  have ha : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hpos : 0 < a := ha ▸ Nat.prime_two.factorization_pos_of_dvd hn.2.ne' h2
  have hev : Even a := by
    rw [← Nat.not_odd_iff_even]
    intro ho
    have hd : 3 ∣ 2 ^ a + 1 := by simpa using ho.nat_add_dvd_pow_add_pow 2 1
    have h := FreiBound.prime_power_mod hn h3 hm
    rw [ha] at h
    omega
  refine ⟨hev, ?_, fun p hp _ => FreiBound.prime_power_mod hn h3 hp⟩
  change 50 ≤ a
  by_contra! hlt
  obtain ⟨t, ht⟩ := hev
  have hat : a = 2 * t := by omega
  have hlt2 := FreiBound.finite_bound ⟨t, by omega⟩ (by simp; omega)
  change FreiBound.ratio (2 ^ (2 * t)) * FreiBound.progression (2 * t + 1) 7 < 2 at hlt2
  rw [← hat] at hlt2
  have hprod := FreiBound.ratio_product hn
  rw [← Finset.mul_prod_erase _ _ hm, ha] at hprod
  have hub := mul_le_mul_of_nonneg_left (FreiBound.odd_product_bound hn h3)
    (FreiBound.ratio_nonneg (2 ^ a))
  exact (not_lt_of_ge (hprod ▸ hub)) hlt2
