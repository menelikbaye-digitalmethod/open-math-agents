import OMAStatements.S_arxiv_2308_08034
import Mathlib

-- Numerical part of Theorem 2.1 and Lemma 3.1 of arXiv:2308.08034. The Sylvester numbers satisfy
-- s_{n+1} - 1 = s_0...s_n and s_n = 7 or 3 mod 8, which gives the parity and coprimality claims;
-- the sum of the d/s_i is d - 1 and their product is d^n. Lemma 3.1 is a sum over the contiguous
-- blocks of the list, which is symmetric under reversal.

namespace OMA.Proof_arxiv_2308_08034

open OMA.S_arxiv_2308_08034 Finset

lemma syl_succ (j : ℕ) : sylvester (j + 1) = sylvester j * (sylvester j - 1) + 1 := rfl

lemma two_le (j : ℕ) : 2 ≤ sylvester j := by
  induction j with
  | zero => simp [sylvester]
  | succ j ih =>
    rw [syl_succ]
    have : 1 ≤ sylvester j - 1 := by omega
    nlinarith

lemma syl_prod (j : ℕ) : sylvester (j + 1) = ∏ i ∈ range (j + 1), sylvester i + 1 := by
  induction j with
  | zero => simp [sylvester]
  | succ j ih =>
    rw [prod_range_succ, syl_succ (j + 1)]
    have h2 := two_le (j + 1)
    have : ∏ i ∈ range (j + 1), sylvester i = sylvester (j + 1) - 1 := by omega
    rw [this, mul_comm]

lemma degree_prod (n : ℕ) : degree n = ∏ i ∈ range (n + 1), sylvester i := by
  unfold degree
  rw [syl_prod]
  simp

lemma degree_mul (n : ℕ) : degree n = sylvester n * (sylvester n - 1) := by
  unfold degree
  rw [syl_succ]
  simp

lemma dvd_degree (n i : ℕ) (hi : i ≤ n) : sylvester i ∣ degree n := by
  rw [degree_prod]
  exact dvd_prod_of_mem _ (mem_range.mpr (by omega))

lemma step73 (s : ℕ) (h : s % 8 = 7) : (s * (s - 1) + 1) % 8 = 3 := by
  obtain ⟨q, rfl⟩ : ∃ q, s = 8 * q + 7 := ⟨s / 8, by omega⟩
  have h1 : 8 * q + 7 - 1 = 8 * q + 6 := by omega
  have h2 : (8 * q + 7) * (8 * q + 6) + 1 = 8 * (8 * q * q + 13 * q + 5) + 3 := by ring
  rw [h1, h2]
  omega

lemma step37 (s : ℕ) (h : s % 8 = 3) : (s * (s - 1) + 1) % 8 = 7 := by
  obtain ⟨q, rfl⟩ : ∃ q, s = 8 * q + 3 := ⟨s / 8, by omega⟩
  have h1 : 8 * q + 3 - 1 = 8 * q + 2 := by omega
  have h2 : (8 * q + 3) * (8 * q + 2) + 1 = 8 * (8 * q * q + 5 * q) + 7 := by ring
  rw [h1, h2]
  omega

lemma mod8 (m : ℕ) : sylvester (2 * m + 2) % 8 = 7 ∧ sylvester (2 * m + 3) % 8 = 3 := by
  induction m with
  | zero => exact ⟨by decide, by decide⟩
  | succ m ih =>
    have h1 : sylvester (2 * (m + 1) + 2) % 8 = 7 := by
      have : 2 * (m + 1) + 2 = (2 * m + 3) + 1 := by ring
      rw [this, syl_succ]
      exact step37 _ ih.2
    refine ⟨h1, ?_⟩
    have : 2 * (m + 1) + 3 = (2 * (m + 1) + 2) + 1 := by ring
    rw [this, syl_succ]
    exact step73 _ h1

/-- The shape of s_n and a_{n+1} according to the parity of n. -/
lemma key (n : ℕ) (hn : 2 ≤ n) :
    ∃ q, (Even n ∧ sylvester n = 8 * q + 7 ∧ lastWeight n = 16 * q ^ 2 + 26 * q + 11) ∨
      (¬ Even n ∧ sylvester n = 8 * q + 3 ∧ lastWeight n = 16 * q ^ 2 + 6 * q + 1) := by
  by_cases he : Even n
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := by
      obtain ⟨c, hc⟩ := he
      exact ⟨c - 1, by omega⟩
    have h := (mod8 m).1
    refine ⟨sylvester (2 * m + 2) / 8, Or.inl ⟨he, by omega, ?_⟩⟩
    obtain ⟨q, hq⟩ : ∃ q, sylvester (2 * m + 2) = 8 * q + 7 :=
      ⟨sylvester (2 * m + 2) / 8, by omega⟩
    unfold lastWeight
    rw [if_pos he, hq]
    have h1 : (8 * q + 7) ^ 2 - (8 * q + 7) + 2 = 4 * (16 * q ^ 2 + 26 * q + 11) := by
      have : (8 * q + 7) ^ 2 = 4 * (16 * q ^ 2 + 26 * q + 11) - 2 + (8 * q + 7) := by
        have : 2 ≤ 4 * (16 * q ^ 2 + 26 * q + 11) := by omega
        zify [this]
        ring
      omega
    have h2 : (8 * q + 7) / 8 = q := by omega
    rw [h1, h2]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 3 := by
      obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.mp he
      exact ⟨c - 1, by omega⟩
    have h := (mod8 m).2
    refine ⟨sylvester (2 * m + 3) / 8, Or.inr ⟨he, by omega, ?_⟩⟩
    obtain ⟨q, hq⟩ : ∃ q, sylvester (2 * m + 3) = 8 * q + 3 :=
      ⟨sylvester (2 * m + 3) / 8, by omega⟩
    unfold lastWeight
    rw [if_neg he, hq]
    have h1 : (8 * q + 3) ^ 2 - 3 * (8 * q + 3) + 4 = 4 * (16 * q ^ 2 + 6 * q + 1) := by
      have : (8 * q + 3) ^ 2 = 4 * (16 * q ^ 2 + 6 * q + 1) - 4 + 3 * (8 * q + 3) := by
        have : 4 ≤ 4 * (16 * q ^ 2 + 6 * q + 1) := by omega
        zify [this]
        ring
      omega
    have h2 : (8 * q + 3) / 8 = q := by omega
    rw [h1, h2]
    omega

lemma cop (x a : ℕ) (ha : Odd a) (h : ∃ u v : ℤ, u * x + v * a = 4) : Nat.Coprime x a := by
  obtain ⟨u, v, huv⟩ := h
  have hg : ((Nat.gcd x a : ℕ) : ℤ) ∣ 4 := by
    rw [← huv]
    exact dvd_add (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left x a)) _)
      (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right x a)) _)
  have hg' : Nat.gcd x a ∣ 2 ^ 2 := by exact_mod_cast hg
  have hodd : Odd (Nat.gcd x a) := Odd.of_dvd_nat ha (Nat.gcd_dvd_right x a)
  have hc : Nat.Coprime (Nat.gcd x a) (2 ^ 2) :=
    Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hodd)
  exact Nat.Coprime.eq_one_of_dvd hc hg'

lemma cop_degree (n : ℕ) (hn : 2 ≤ n) : Nat.Coprime (degree n) (lastWeight n) := by
  rw [degree_mul]
  obtain ⟨q, ⟨_, hs, ha⟩ | ⟨_, hs, ha⟩⟩ := key n hn
  · rw [hs, ha]
    have h1 : 8 * q + 7 - 1 = 8 * q + 6 := by omega
    rw [h1]
    have ho : Odd (16 * q ^ 2 + 26 * q + 11) := ⟨8 * q ^ 2 + 13 * q + 5, by ring⟩
    refine Nat.Coprime.mul_left (cop _ _ ho ⟨-2 * (8 * q + 6), 8, ?_⟩)
      (cop _ _ ho ⟨-2 * (8 * q + 7), 8, ?_⟩) <;> push_cast <;> ring
  · rw [hs, ha]
    have h1 : 8 * q + 3 - 1 = 8 * q + 2 := by omega
    rw [h1]
    have ho : Odd (16 * q ^ 2 + 6 * q + 1) := ⟨8 * q ^ 2 + 3 * q, by ring⟩
    refine Nat.Coprime.mul_left (cop _ _ ho ⟨-(8 * q), 4, ?_⟩)
      (cop _ _ ho ⟨-2 * (8 * q + 1), 8, ?_⟩) <;> push_cast <;> ring

lemma syl_pos (j : ℕ) : 0 < sylvester j := by
  have := two_le j
  omega

lemma sum_lem (n : ℕ) :
    ∑ i ∈ range (n + 1), (∏ k ∈ range (n + 1), sylvester k) / sylvester i + 1 =
      ∏ k ∈ range (n + 1), sylvester k := by
  induction n with
  | zero => simp [sylvester]
  | succ n ih =>
    rw [sum_range_succ, prod_range_succ]
    set P := ∏ k ∈ range (n + 1), sylvester k with hP
    have hS : sylvester (n + 1) = P + 1 := syl_prod n
    have h1 : ∀ i ∈ range (n + 1), P * sylvester (n + 1) / sylvester i =
        P / sylvester i * sylvester (n + 1) := by
      intro i hi
      obtain ⟨c, hc⟩ : sylvester i ∣ P := dvd_prod_of_mem _ hi
      rw [hc, mul_assoc, Nat.mul_div_cancel_left _ (syl_pos i),
        Nat.mul_div_cancel_left _ (syl_pos i)]
    rw [sum_congr rfl h1, ← sum_mul, Nat.mul_div_cancel _ (syl_pos (n + 1)), hS]
    set σ := ∑ i ∈ range (n + 1), P / sylvester i
    rw [← ih]
    ring

lemma sum_weight (n : ℕ) : ∑ i ∈ range (n + 1), weight n i + 1 = degree n := by
  rw [degree_prod]
  rw [← sum_lem n]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have : i ≤ n := by
    have := mem_range.mp hi
    omega
  simp [weight, this, degree_prod]

lemma prod_weight (n : ℕ) : (∏ i ∈ range (n + 1), weight n i) * degree n = degree n ^ (n + 1) := by
  have h1 : ∀ i ∈ range (n + 1), weight n i * sylvester i = degree n := by
    intro i hi
    have hi' : i ≤ n := by
      have := mem_range.mp hi
      omega
    simp only [weight, if_pos hi']
    exact Nat.div_mul_cancel (dvd_degree n i hi')
  have h2 : (∏ i ∈ range (n + 1), weight n i) * ∏ i ∈ range (n + 1), sylvester i =
      degree n ^ (n + 1) := by
    rw [← prod_mul_distrib, prod_congr rfl h1]
    simp
  rw [← degree_prod] at h2
  exact h2

lemma aux (X s : ℕ) (hX : 1 ≤ X) (h : X + 1 ≤ s) :
    X * X + 1 ≤ s * (s - 1) + 1 ∧ X * X < s * (s - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, s = X + 1 + e := ⟨s - (X + 1), by omega⟩
  have : X + 1 + e - 1 = X + e := by omega
  rw [this]
  constructor <;> nlinarith

lemma big (m : ℕ) : 2 ^ 2 ^ m + 1 ≤ sylvester (m + 1) := by
  induction m with
  | zero => simp [sylvester]
  | succ m ih =>
    rw [syl_succ (m + 1)]
    have h : (2 : ℕ) ^ 2 ^ (m + 1) = 2 ^ 2 ^ m * 2 ^ 2 ^ m := by
      rw [pow_succ, pow_mul, sq]
    rw [h]
    exact (aux _ _ Nat.one_le_two_pow ih).1

lemma big_degree (n : ℕ) (hn : 1 ≤ n) : 2 ^ 2 ^ n < degree n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [degree_mul]
  have h : (2 : ℕ) ^ 2 ^ (m + 1) = 2 ^ 2 ^ m * 2 ^ 2 ^ m := by
    rw [pow_succ, pow_mul, sq]
  rw [h]
  exact (aux _ _ Nat.one_le_two_pow (big m)).2

/-! Lemma 3.1 -/

lemma rev_prod (l : List ℤ) (j m : ℕ) (h : j + m ≤ l.length) :
    ((l.reverse.drop j).take m).prod = ((l.drop (l.length - m - j)).take m).prod := by
  rw [List.drop_reverse, List.take_reverse, List.prod_reverse, List.length_take, List.drop_take]
  have h1 : min (l.length - j) l.length - m = l.length - m - j := by omega
  have h2 : l.length - j - (l.length - m - j) = m := by omega
  rw [h1, h2]

lemma reorg (k : ℕ) (Pf : ℕ → ℕ → ℤ) (h0 : ∀ j, Pf j 0 = 1) :
    ∑ j ∈ range k, (-1 : ℤ) ^ j * ∑ m ∈ range (k - j + 1), (-1) ^ (k - j - m) * Pf j m =
      k * (-1) ^ k + ∑ m ∈ range k, (-1) ^ (k - (m + 1)) * ∑ j ∈ range (k - m), Pf j (m + 1) := by
  have h1 : ∀ j ∈ range k,
      (-1 : ℤ) ^ j * ∑ m ∈ range (k - j + 1), (-1) ^ (k - j - m) * Pf j m =
        (-1) ^ k + ∑ m ∈ range (k - j), (-1) ^ (k - (m + 1)) * Pf j (m + 1) := by
    intro j hj
    have hj' := mem_range.mp hj
    rw [sum_range_succ', mul_add, add_comm, mul_sum]
    congr 1
    · rw [h0, mul_one, Nat.sub_zero, ← pow_add]
      congr 1
      omega
    · refine sum_congr rfl fun m hm => ?_
      have hm' := mem_range.mp hm
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
  rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  congr 1
  rw [sum_comm' (s' := fun m => range (k - m)) (t' := range k)]
  · refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
  · intro x y
    simp only [mem_range]
    omega

lemma altSum_eq (l : List ℤ) :
    altSum l = l.length * (-1) ^ l.length + ∑ m ∈ range l.length,
      (-1) ^ (l.length - (m + 1)) * ∑ j ∈ range (l.length - m), ((l.drop j).take (m + 1)).prod := by
  rw [← reorg l.length (fun j m => ((l.drop j).take m).prod) (by simp)]
  unfold altSum altB
  simp only [List.length_drop]

theorem lemma31 (l : List ℤ) : altSum l = altSum l.reverse := by
  rw [altSum_eq, altSum_eq, List.length_reverse]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_range.mp hm
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [rev_prod l _ _ (by omega)]
  congr 3

end OMA.Proof_arxiv_2308_08034

open OMA.S_arxiv_2308_08034 OMA.Proof_arxiv_2308_08034 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_08034.main := by
  refine ⟨fun n hn => ?_, lemma31⟩
  have hcop := cop_degree n hn
  have hsum := sum_weight n
  have hprod := prod_weight n
  have hbig := big_degree n (by omega)
  have hlast : weight n (n + 1) = lastWeight n := by simp [weight]
  have hodd : Odd (lastWeight n) := by
    obtain ⟨q, ⟨_, _, ha⟩ | ⟨_, _, ha⟩⟩ := key n hn
    · exact ⟨8 * q ^ 2 + 13 * q + 5, by rw [ha]; ring⟩
    · exact ⟨8 * q ^ 2 + 3 * q, by rw [ha]; ring⟩
  have hapos : 1 ≤ lastWeight n := hodd.pos
  have hdpos : 0 < degree n := by omega
  refine ⟨fun i hi => dvd_degree n i hi, ?_, hodd, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, ⟨he, hs, ha⟩ | ⟨he, hs, ha⟩⟩ := key n hn
    · rw [if_pos he, hs, ha]
      push_cast
      ring
    · rw [if_neg he, hs, ha]
      push_cast
      ring
  · intro j hj
    rw [← Nat.dvd_one]
    set g := ((range (n + 2)).erase j).gcd (weight n) with hg
    have hgd : ∀ i, i ≤ n + 1 → i ≠ j → g ∣ weight n i := fun i hi hij =>
      Finset.gcd_dvd (mem_erase.mpr ⟨hij, mem_range.mpr (by omega)⟩)
    have hwd : ∀ i, i ≤ n → weight n i ∣ degree n := by
      intro i hi
      simp only [weight, if_pos hi]
      exact Nat.div_dvd_of_dvd (dvd_degree n i hi)
    by_cases hjn : j ≤ n
    · have h1 : g ∣ lastWeight n := hlast ▸ hgd (n + 1) le_rfl (by omega)
      have h2 : g ∣ degree n := by
        by_cases hj0 : j = 0
        · exact (hgd 1 (by omega) (by omega)).trans (hwd 1 (by omega))
        · exact (hgd 0 (by omega) (Ne.symm hj0)).trans (hwd 0 (by omega))
      have := Nat.dvd_gcd h2 h1
      rwa [Nat.Coprime.gcd_eq_one hcop] at this
    · have hj' : j = n + 1 := by omega
      have h1 : g ∣ ∑ i ∈ range (n + 1), weight n i :=
        Finset.dvd_sum fun i hi => hgd i (by have := mem_range.mp hi; omega)
          (by have := mem_range.mp hi; omega)
      have h2 : g ∣ degree n := (hgd 0 (by omega) (by omega)).trans (hwd 0 (by omega))
      rw [← hsum] at h2
      exact (Nat.dvd_add_right h1).mp h2
  · rw [sum_range_succ, hlast]
    have : ((∑ i ∈ range (n + 1), weight n i : ℕ) : ℤ) + 1 = degree n := by exact_mod_cast hsum
    push_cast at this
    linarith
  · rw [prod_range_succ, hlast]
    have hp : (∏ i ∈ range (n + 1), (weight n i : ℚ)) * degree n = (degree n : ℚ) ^ (n + 1) := by
      exact_mod_cast hprod
    have hd : (degree n : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have ha : (lastWeight n : ℚ) ≠ 0 := by exact_mod_cast (by omega : lastWeight n ≠ 0)
    have hp' : ∏ i ∈ range (n + 1), (weight n i : ℚ) = (degree n : ℚ) ^ n := by
      rw [pow_succ] at hp
      exact mul_right_cancel₀ hd hp
    rw [hp']
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  · have h1 : 2 ^ 2 ^ n < degree n ^ (n - 1) * lastWeight n := by
      calc 2 ^ 2 ^ n < degree n := hbig
        _ = degree n ^ 1 * 1 := by ring
        _ ≤ degree n ^ (n - 1) * lastWeight n :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hdpos (by omega)) hapos
    have h2 : (2 : ℚ) ^ 2 ^ n < (degree n : ℚ) ^ (n - 1) * lastWeight n := by exact_mod_cast h1
    exact one_div_lt_one_div_of_lt (by positivity) h2
