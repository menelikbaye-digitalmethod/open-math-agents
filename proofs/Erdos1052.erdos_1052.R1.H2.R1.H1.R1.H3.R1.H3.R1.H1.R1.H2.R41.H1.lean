import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R41

/-! A lower bound on the exponent of two in a unitary perfect number coprime to three. -/

namespace OMA.FreiBound

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

def ratio (q : ℕ) : ℚ := ((1 + q : ℕ) : ℚ) / q

lemma ratio_nonneg (q : ℕ) : 0 ≤ ratio q := by
  unfold ratio
  positivity

lemma one_le_ratio {q : ℕ} (hq : 0 < q) : 1 ≤ ratio q := by
  unfold ratio
  rw [le_div_iff₀ (by exact_mod_cast hq)]
  push_cast
  linarith

lemma ratio_antitone {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) : ratio q ≤ ratio p := by
  have hq := hp.trans_le hpq
  unfold ratio
  rw [div_le_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hp)]
  push_cast
  have : (p : ℚ) ≤ q := by exact_mod_cast hpq
  nlinarith

-- The product of the first k possible factors starting at s.
def grid : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, s => ratio s * grid k (s + 6)

lemma one_le_grid (k s : ℕ) (hs : 0 < s) : 1 ≤ grid k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (one_le_ratio hs) (ih _ (by omega))

lemma bound_product (k : ℕ) (s : ℕ) (Q : Finset ℕ) (hs : 0 < s) (hc : Q.card ≤ k)
    (hQ : ∀ q ∈ Q, s ≤ q ∧ q % 6 = 1) : ∏ q ∈ Q, ratio q ≤ grid k s := by
  induction k generalizing s Q with
  | zero =>
    have h := Finset.card_eq_zero.mp (show Q.card = 0 by omega)
    simp [h, grid]
  | succ k ih =>
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · simpa only [Finset.prod_empty] using one_le_grid (k + 1) s hs
    let m := Q.min' hne
    have hm : m ∈ Q := Q.min'_mem _
    obtain ⟨hmle, hmod⟩ := hQ m hm
    have hrest : ∀ q ∈ Q.erase m, s + 6 ≤ q ∧ q % 6 = 1 := by
      intro q hq
      have hmem := Finset.mem_of_mem_erase hq
      have hlt : m < q := lt_of_le_of_ne (Q.min'_le q hmem) (Finset.ne_of_mem_erase hq).symm
      have hres := (hQ q hmem).2
      exact ⟨by omega, hres⟩
    rw [← Finset.mul_prod_erase Q ratio hm, grid]
    exact mul_le_mul (ratio_antitone hs hmle)
      (ih (s + 6) (Q.erase m) (by omega) (by rw [Finset.card_erase_of_mem hm]; omega) hrest)
      (Finset.prod_nonneg fun q _ => ratio_nonneg q) (ratio_nonneg s)

lemma small_grid : ratio (2 ^ 2) * grid 9 7 < 2 := by decide +kernel

lemma large_grid : ratio (2 ^ 9) * grid 49 7 < 2 := by decide +kernel

lemma component_mod {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hz : ¬ 3 ∣ p ^ n.factorization p := fun hd => h3 (hd.trans (Nat.ordProj_dvd n p))
  have ht : ¬ 3 ∣ 1 + p ^ n.factorization p := fun hd =>
    h3 (dvd_of_dvd_two_mul (by decide : Nat.Coprime 3 2) (dvd_two_mul_of_src hn hp hd))
  omega

lemma product_identity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p)) = 2 := by
  simp only [ratio, Finset.prod_div_distrib, ← Nat.cast_prod, prod_eq_two_mul hn,
    prod_primeFactors_pow_self hn.2.ne', Nat.cast_mul, Nat.cast_ofNat]
  have hpos : 0 < (n : ℚ) := by exact_mod_cast hn.2
  field_simp

lemma exponent_bound (a : ℕ) (Q : Finset ℕ) (ha : 2 ≤ a) (he : Even a)
    (hcard : Q.card ≤ a + 1) (hQ : ∀ q ∈ Q, 7 ≤ q ∧ q % 6 = 1)
    (hprod : ratio (2 ^ a) * ∏ q ∈ Q, ratio q = 2) : 50 ≤ a := by
  by_contra! hlt
  obtain ⟨d, hd⟩ := he
  have hc := fun k (hk : a + 1 ≤ k) => bound_product k 7 Q (by decide) (hcard.trans hk) hQ
  have hbound (b k : ℕ) (hb : b ≤ a) (hk : a + 1 ≤ k) :
      2 ≤ ratio (2 ^ b) * grid k 7 := by
    rw [← hprod]
    exact mul_le_mul (ratio_antitone (pow_pos (by decide) _) (Nat.pow_le_pow_right (by decide) hb))
      (hc k hk) (Finset.prod_nonneg fun q _ => ratio_nonneg q) (ratio_nonneg _)
  by_cases h : a ≤ 8
  · exact (not_le_of_gt small_grid) (hbound 2 9 ha (by omega))
  · exact (not_le_of_gt large_grid) (hbound 9 49 (by omega) (by omega))

end OMA.FreiBound

open OMA.FreiBound OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R41.H1 := by
  intro n hn h3
  have htwo := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hn.2.ne'⟩
  let a := n.factorization 2
  have ha : Even a := by
    rw [Nat.even_iff]
    have h := component_mod hn h3 h2
    by_contra hne
    have := pmod_two_odd (q := 2) (by decide) (show a % 2 = 1 by omega)
    change 2 ^ a % 3 = 1 at h
    omega
  rw [← fact2_eq]
  refine ⟨ha, ?_, fun p hp _ => component_mod hn h3 hp⟩
  let P := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  let Q := P.image f
  have hinj : Set.InjOn f P := by
    intro p hp r hr heq
    have hp' := Finset.mem_of_mem_erase hp
    have hr' := Finset.mem_of_mem_erase hr
    have hpPow := Nat.primeFactors_prime_pow (show n.factorization p ≠ 0 by
      have := fact_pos hp'; omega) (Nat.prime_of_mem_primeFactors hp')
    have hrPow := Nat.primeFactors_prime_pow (show n.factorization r ≠ 0 by
      have := fact_pos hr'; omega) (Nat.prime_of_mem_primeFactors hr')
    change p ^ n.factorization p = r ^ n.factorization r at heq
    rw [heq, hrPow] at hpPow
    exact (Finset.singleton_inj.mp hpPow).symm
  have hcard : Q.card ≤ a + 1 := by
    have hc := card_odd_primeFactors_le hn
    rw [Finset.filter_ne', ← fact2_eq] at hc
    exact Finset.card_image_le.trans hc
  have hQ : ∀ q ∈ Q, 7 ≤ q ∧ q % 6 = 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have ho : Odd (f p) := (hprime.odd_of_ne_two hp2).pow
    have hm : f p % 3 = 1 := component_mod hn h3 hpn
    have hgt : 1 < f p := one_lt_pow' hprime.one_lt (by have := fact_pos hpn; omega)
    obtain ⟨d, hd⟩ := ho
    omega
  have hprod := product_identity hn
  rw [← Finset.mul_prod_erase _ _ h2] at hprod
  apply exponent_bound a Q (by
    have := fact_pos h2
    obtain ⟨d, hd⟩ := ha
    change 1 ≤ a at this
    omega) ha hcard hQ
  simpa only [Q, Finset.prod_image hinj] using hprod
