import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R41

/-! # Prime powers of a unitary perfect number prime to three -/

namespace Frei1052

def ratio (q : ℕ) : ℚ := 1 + (q : ℚ)⁻¹

lemma ratio_one_le (q : ℕ) : 1 ≤ ratio q := by
  unfold ratio
  have : 0 ≤ (q : ℚ)⁻¹ := by positivity
  linarith

lemma ratio_anti {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : ratio y ≤ ratio x := by
  apply add_le_add_right
  exact inv_anti₀ (by exact_mod_cast hx) (by exact_mod_cast hxy)

-- Product of k successive ratios at b, b + 6, b + 12, and so on.
def envelope : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, b => ratio b * envelope k (b + 6)

lemma envelope_one_le (k b : ℕ) : 1 ≤ envelope k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact one_le_mul_of_one_le_of_one_le (ratio_one_le b) (ih _)

lemma sparse_bound (S : Finset ℕ) (k b : ℕ) (hc : S.card ≤ k) (hb : 0 < b)
    (hs : ∀ q ∈ S, b ≤ q ∧ q % 6 = b % 6) :
    ∏ q ∈ S, ratio q ≤ envelope k b := by
  induction S using Finset.induction_on_min generalizing k b with
  | empty => simpa using envelope_one_le k b
  | insert x S hmin ih =>
    have hx : x ∉ S := fun h => (lt_irrefl x) (hmin x h)
    rw [Finset.card_insert_of_notMem hx] at hc
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨hbx, hxr⟩ := hs x (Finset.mem_insert_self x S)
      have htail : ∀ q ∈ S, b + 6 ≤ q ∧ q % 6 = (b + 6) % 6 := by
        intro q hq
        obtain ⟨_, hqr⟩ := hs q (Finset.mem_insert_of_mem hq)
        have hlt := hmin q hq
        constructor <;> omega
      rw [Finset.prod_insert hx, envelope]
      exact mul_le_mul (ratio_anti hb hbx) (ih k (b + 6) (by omega) (by omega) htail)
        (Finset.prod_nonneg fun q _ => zero_le_one.trans (ratio_one_le q))
        (zero_le_one.trans (ratio_one_le b))

-- For exponents from 2 through 8 there are at most 9 odd powers.
-- For the remaining even exponents below 50 there are at most 49, and the power of 2 is at least 512.
lemma small_bound : ratio 4 * envelope 9 7 < 2 := by decide +kernel
lemma large_bound : ratio 512 * envelope 49 7 < 2 := by decide +kernel
lemma odd_bound : envelope 1 7 < 2 := by decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1

lemma residue {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : p ^ n.factorization p % 3 = 1 := by
  have hq : ¬ 3 ∣ p ^ n.factorization p :=
    fun hd => h3 (hd.trans (Nat.ordProj_dvd n p))
  have hs : ¬ 3 ∣ p ^ n.factorization p + 1 := fun hd =>
    h3 (odd_prime_dvd (by decide) (by decide) (hd.trans
      (ufactor_dvd h (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))))
  omega

lemma odd_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  let S := n.primeFactors.erase 2
  have hd : 2 ^ S.card ∣ 2 * n := calc
    2 ^ S.card = ∏ _p ∈ S, 2 := by simp
    _ ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
      have ho : p ^ n.factorization p % 2 = 1 := Nat.odd_iff.mp
        ((Nat.prime_of_mem_primeFactors hpn).odd_of_ne_two hp2).pow
      omega
    _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
    _ = 2 * n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) h.2.ne')).mp hd
  simpa only [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) h.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1] using hle

lemma balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (p ^ n.factorization p) = 2 := by
  let f := fun p : ℕ => p ^ n.factorization p
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast h.2.ne'
  have hnum : ∏ p ∈ n.primeFactors, ((1 + f p : ℕ) : ℚ) = 2 * n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have hden : ∏ p ∈ n.primeFactors, (f p : ℚ) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization h.2.ne').symm
  have hr (p) (hp : p ∈ n.primeFactors) :
      ratio (f p) = ((1 + f p : ℕ) : ℚ) / (f p : ℚ) := by
    have hpos := pow_pos (Nat.prime_of_mem_primeFactors hp).pos (n.factorization p)
    have hne : (f p : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    unfold ratio
    push_cast
    field_simp
    exact add_comm _ _
  rw [Finset.prod_congr rfl hr, Finset.prod_div_distrib, hnum, hden]
  field_simp

lemma odd_product {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (k : ℕ) (hc : (n.primeFactors.erase 2).card ≤ k) :
    ∏ p ∈ n.primeFactors.erase 2, ratio (p ^ n.factorization p) ≤ envelope k 7 := by
  let S := n.primeFactors.erase 2
  let f := fun p : ℕ => p ^ n.factorization p
  have hfac {p : ℕ} (hp : p ∈ S) : (f p).minFac = p := by
    obtain ⟨_, hpn⟩ := Finset.mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpn
    exact hpr.pow_minFac (hpr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hpn)).ne'
  have hinj : Set.InjOn f S := by
    intro p hp q hq heq
    exact (hfac hp).symm.trans ((congrArg Nat.minFac heq).trans (hfac hq))
  have he := sparse_bound (S.image f) k 7 ((Finset.card_image_le).trans hc) (by decide) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpn
    have hgt : 1 < f p := one_lt_pow₀ hpr.one_lt
      (hpr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hpn)).ne'
    have hodd : f p % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2).pow
    have hmod : f p % 3 = 1 := residue h h3 hpn
    constructor <;> omega)
  rwa [Finset.prod_image hinj] at he

end Frei1052

open Frei1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R41.H1 := by
  intro n hn h3
  rw [← Nat.factorization_def n Nat.prime_two]
  have hc := odd_count hn
  have hbal := balance hn
  have h2 : 2 ∈ n.primeFactors := by
    by_contra hm
    have hz := Nat.factorization_eq_zero_of_not_dvd
      (fun hd => hm (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩))
    have hbound := odd_product hn h3 1 (by omega)
    rw [Finset.erase_eq_of_notMem hm, hbal] at hbound
    exact (not_lt_of_ge hbound) odd_bound
  have he : Even (n.factorization 2) := by
    by_contra ho
    have hd : 3 ∣ 2 ^ n.factorization 2 + 1 := by
      simpa using (Nat.not_even_iff_odd.mp ho).nat_add_dvd_pow_add_pow 2 1
    have hmod := residue hn h3 h2
    omega
  refine ⟨he, ?_, fun p hp _ => residue hn h3 hp⟩
  by_contra hlo
  have hpos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h2)
  obtain ⟨t, ht⟩ := he
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => ratio (p ^ n.factorization p)) h2
  rw [hbal] at hsplit
  have hbound (c k : ℕ) (hcpos : 0 < c) (hpow : c ≤ 2 ^ n.factorization 2)
      (hk : (n.primeFactors.erase 2).card ≤ k) : 2 ≤ ratio c * envelope k 7 := by
    rw [← hsplit]
    exact mul_le_mul (ratio_anti hcpos hpow) (odd_product hn h3 k hk)
      (Finset.prod_nonneg fun p _ => zero_le_one.trans (ratio_one_le _))
      (zero_le_one.trans (ratio_one_le c))
  by_cases hs : n.factorization 2 ≤ 8
  · have hpow : 2 ^ 2 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_lt_of_ge (hbound 4 9 (by decide) hpow (by omega))) small_bound
  · have hpow : 2 ^ 9 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_lt_of_ge (hbound 512 49 (by decide) hpow (by omega))) large_bound
