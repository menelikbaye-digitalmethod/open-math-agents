import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H3.R1.H2
-- Credit: @garywaterspout-ship-it

/-!
Eliminate all small-supplier options in `H2` except `u = 19` and `v = 13`, then split
on `37 ∣ n` (`19` supplied by `37` vs `¬ 37 ∣ n`).

Using Graham's leaf-absorption abundancy bound (`master_gen` and `mersenne_bound`),
together with `¬ 17 ∣ n`, `¬ 367 ∣ n`, `23 ∣ n`, the 3-adic budget `≤ 1`, and
uniqueness of prime suppliers in `P`, every case with `u ∈ {29, 59, 79, 89}`,
`v ∈ {41, 83}`, `(u = 19 ∧ v ≠ 13)`, or `(v = 13 ∧ u ≠ 19)` yields a contradiction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2
  (fermat_root_ge_two_pow_34 eq_one_of_pos_not_ge_two)

def H1 : Prop := ∃ A : ℕ, ∀ n R : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
  n.factorization 3 = 5 ∧ 2 ^ 33 ∣ padicValNat 2 n ∧
  padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 ∧ ¬ 367 ∣ n ∧
  (∀ p ∈ ({5,7,11,31,43,61,5503} : Finset ℕ), p ∣ n) ∧
  (∀ p ∈ ((n.primeFactors.erase 2).erase 3), ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) ∧
  R ∈ ((n.primeFactors.erase 2).erase 3) ∧ R % 3 = 2 ∧ 2^34+1 ≤ R ∧ R ∣ 2^padicValNat 2 n + 1) →
    ¬17 ∣ n → 23 ∣ n → 19 ∣ n → 13 ∣ n → 37 ∣ n →
    (∑ q ∈ (((((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R})).erase 5).erase 23, (q+1).factorization 3) ≤ 1 →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n R : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
  n.factorization 3 = 5 ∧ 2 ^ 33 ∣ padicValNat 2 n ∧
  padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 ∧ ¬ 367 ∣ n ∧
  (∀ p ∈ ({5,7,11,31,43,61,5503} : Finset ℕ), p ∣ n) ∧
  (∀ p ∈ ((n.primeFactors.erase 2).erase 3), ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) ∧
  R ∈ ((n.primeFactors.erase 2).erase 3) ∧ R % 3 = 2 ∧ 2^34+1 ≤ R ∧ R ∣ 2^padicValNat 2 n + 1) →
    ¬17 ∣ n → 23 ∣ n → 19 ∣ n → 13 ∣ n → ¬ 37 ∣ n →
    (∑ q ∈ (((((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R})).erase 5).erase 23, (q+1).factorization 3) ≤ 1 →
    padicValNat 2 n ≤ A

lemma hK_three : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 5 → c ∈ ({3} : Finset ℕ) := by
  intro c hc hd
  simpa using (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd)

lemma has_supplier {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm33 : 2 ^ 33 ∣ m)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    {c : ℕ} (hcP : c ∈ P) (hc61 : c ≠ 61) (hc_small : c < 2 ^ 34 + 1) :
    ∃ w ∈ P, c ∣ w + 1 := by
  obtain ⟨hc, hc2⟩ := hP c hcP
  have hd : c ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hcP).mul_left _
  rcases hc.dvd_mul.mp hd with hd' | hd'
  · rcases hc.dvd_mul.mp hd' with hd'' | hd''
    · have hh := fermat_root_ge_two_pow_34 hm33 hc hc2 hd''
      omega
    · have h244 : 1 + 3 ^ 5 = 2 ^ 2 * 61 := by norm_num
      rw [h244] at hd''
      rcases hc.dvd_mul.mp hd'' with h2 | h61
      · exact False.elim (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)))
      · exact False.elim (hc61 ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp h61))
  · exact (Prime.dvd_finsetProd_iff hc.prime _).mp hd'

lemma singleton_prod_le {L : Finset ℕ} (v : ℚ) (hv : 1 ≤ v) (k : ℕ) :
    (∏ q ∈ L, (if q = k then v else 1)) ≤ v := by
  classical
  by_cases hk : k ∈ L <;> simp [Finset.prod_ite_eq', hk, hv]

lemma master_contradiction {m R : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 20 ≤ m) (hR : 1000000 ≤ R)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (β : ℕ → ℚ) (F5 F7 F23 y : ℚ) (b_rem : ℕ)
    (hweak : ∀ p : ℕ, p.Prime → 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hlow : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p)
    (hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hβ3 : β 3 = 1) (hβ31 : β 31 = 64 / 61)
    (hβ11 : β 11 = (12 / 11) * (44 / 43) * ((5503 + 1 : ℚ) / (5503 - 1)))
    (hβ5 : β 5 ≤ F5) (hβ7 : β 7 ≤ F7) (hβ23 : β 23 ≤ F23)
    (hZ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3} : Finset ℕ)) →
      ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤
        β 11 * ((1000000 + 1 : ℚ) / (1000000 - 1)) * F5 * F23 * y ^ b_rem)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) *
      ((1 * F7 * (64 / 61) * ((127 + 1 : ℚ) / (127 - 1))) * (2048 / 2047)) *
      (β 11 * ((1000000 + 1 : ℚ) / (1000000 - 1)) * F5 * F23 * y ^ b_rem) < 2) :
    False := by
  classical
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen hP hK_three (by decide) E β
    (fun p hp => ⟨hlow p hp, (hweak p (hP p hp).1).2⟩) hstep
  let M := L.filter (fun q => ¬ 3 ∣ q + 1)
  let Z := L.filter (fun q => 3 ∣ q + 1)
  have hLpos : ∀ q ∈ L, 0 < β q := fun q hq => by linarith only [(hweak q (hP q (hLP hq)).1).1]
  have hM : ∏ q ∈ M, β q ≤ (1 * F7 * (64 / 61) * B 127) * (2048 / 2047) := by
    have hm0 := mersenne_bound β M (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => by
        obtain ⟨hqL, hnd⟩ := Finset.mem_filter.mp hq
        apply two_pow_of_no_odd_prime
        intro c hc hc2 hcd
        exact hnd ((Finset.mem_singleton.mp (hleaf q hqL c hc hc2 hcd)) ▸ hcd))
      (fun q hq => ⟨hLpos q (Finset.mem_filter.mp hq).1, (hweak q (hP q (hLP (Finset.mem_filter.mp hq).1)).1).2⟩)
      ⟨(hweak 3 (by decide)).1, (hweak 7 (by decide)).1, (hweak 31 (by decide)).1, (hweak 127 (by decide)).1⟩
    rw [hβ3, hβ31] at hm0
    have h7nn : 0 ≤ β 7 := by linarith only [(hweak 7 (by decide)).1]
    have hF7nn : 0 ≤ F7 := h7nn.trans hβ7
    have h127nn : 0 ≤ β 127 := by linarith only [(hweak 127 (by decide)).1]
    have h127le : β 127 ≤ B 127 := (hweak 127 (by decide)).2
    have h7mul : 1 * β 7 * (64 / 61 : ℚ) ≤ 1 * F7 * (64 / 61) := by gcongr
    have hmul : 1 * β 7 * (64 / 61 : ℚ) * β 127 ≤ 1 * F7 * (64 / 61) * B 127 :=
      mul_le_mul h7mul h127le h127nn (by positivity)
    exact hm0.trans (mul_le_mul_of_nonneg_right hmul (by norm_num))
  have hZ0 := hZ L hLP hleaf
  have hbin : 1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 20)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm)
    linarith
  have hsplit : ∏ q ∈ L, β q = (∏ q ∈ M, β q) * (∏ q ∈ Z, β q) := by
    dsimp only [M, Z]
    simpa only [not_not] using (Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ 3 ∣ q + 1) β).symm
  have hM_nonneg : 0 ≤ ∏ q ∈ M, β q := Finset.prod_nonneg fun q hq => (hLpos q (Finset.mem_filter.mp hq).1).le
  have hZ_nonneg : 0 ≤ ∏ q ∈ Z, β q := Finset.prod_nonneg fun q hq => (hLpos q (Finset.mem_filter.mp hq).1).le
  norm_num only [Nat.reducePow, Nat.reduceAdd, Nat.cast_ofNat] at hmain
  rw [hsplit] at hmain
  have hZ0' : ∏ q ∈ Z, β q ≤ β 11 * B 1000000 * F5 * F23 * y ^ b_rem := hZ0
  have hA : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) := by gcongr
  have hAM : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ q ∈ M, β q ≤
      (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((1 * F7 * (64 / 61) * B 127) * (2048 / 2047)) :=
    mul_le_mul hA hM hM_nonneg (by positivity)
  have hAM_nn : 0 ≤ (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) * ((1 * F7 * (64 / 61) * B 127) * (2048 / 2047)) :=
    (mul_nonneg (by positivity) hM_nonneg).trans hAM
  have hbound : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) *
      ((1 * F7 * (64 / 61) * B 127) * (2048 / 2047)) *
      (β 11 * B 1000000 * F5 * F23 * y ^ b_rem) :=
    (hmain.trans_eq (by ring)).trans (mul_le_mul hAM hZ0' hZ_nonneg hAM_nn)
  exact not_lt_of_ge hbound hnum

lemma z_bound_zero {R : ℕ} {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hR : 1000000 ≤ R) (hLP : L ⊆ P)
    (β : ℕ → ℚ) (F5 F23 : ℚ) (hF5 : 1 ≤ F5) (hF23 : 1 ≤ F23)
    (hweak : ∀ p : ℕ, p.Prime → 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hβ5 : β 5 ≤ F5) (hβ23 : β 23 ≤ F23)
    (hnoQ : ∀ q ∈ L, q ∈ P \ {11, 31, 43, 61, 5503, R} → q ≠ 5 → q ≠ 23 → ¬ 3 ∣ q + 1) :
    ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤
      β 11 * ((1000000 + 1 : ℚ) / (1000000 - 1)) * F5 * F23 * (1 : ℚ) ^ 0 := by
  classical
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let Z := L.filter (fun q => 3 ∣ q + 1)
  have h11 : 1 ≤ β 11 := (hweak 11 (by decide)).1
  have hB1000000 : 1 ≤ B 1000000 := by norm_num [B]
  let a := fun q : ℕ => if q = 11 then β 11 else 1
  let b := fun q : ℕ => if q = R then B 1000000 else 1
  let c := fun q : ℕ => if q = 5 then F5 else 1
  let d := fun q : ℕ => if q = 23 then F23 else 1
  have pa (q : ℕ) : 1 ≤ a q := by dsimp [a]; split_ifs <;> first | exact h11 | exact le_rfl
  have pb (q : ℕ) : 1 ≤ b q := by dsimp [b]; split_ifs <;> first | exact hB1000000 | exact le_rfl
  have pc (q : ℕ) : 1 ≤ c q := by dsimp [c]; split_ifs <;> first | exact hF5 | exact le_rfl
  have pd (q : ℕ) : 1 ≤ d q := by dsimp [d]; split_ifs <;> first | exact hF23 | exact le_rfl
  have localB (q : ℕ) (hq : q ∈ Z) : β q ≤ a q * b q * c q * d q := by
    obtain ⟨hqL, hdq⟩ := Finset.mem_filter.mp hq
    have hqP := hLP hqL
    by_cases he : q = 11
    · subst q
      simp only [a, ite_true, eq_self]
      have h1 : 1 ≤ b 11 * c 11 * d 11 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (pb 11) (pc 11)) (pd 11)
      exact (le_mul_of_one_le_right (by linarith) h1).trans_eq (by ring)
    by_cases hqR : q = R
    · subst q
      have hn := (hweak R (hP R hqP).1).2.trans (B_anti (by decide) hR)
      simp only [a, b, he, ite_false, ite_true, one_mul]
      have h1 : 1 ≤ c R * d R := one_le_mul_of_one_le_of_one_le (pc R) (pd R)
      exact hn.trans ((le_mul_of_one_le_right (by linarith) h1).trans_eq (by dsimp [B]; ring))
    by_cases hq5 : q = 5
    · subst q
      simp only [a, b, c, d, ite_true, ite_false, show (5 : ℕ) ≠ 11 by decide,
        show (5 : ℕ) ≠ R by omega, show (5 : ℕ) ≠ 23 by decide, one_mul, mul_one, hβ5]
    by_cases hq23 : q = 23
    · subst q
      simp only [a, b, c, d, ite_true, ite_false, show (23 : ℕ) ≠ 11 by decide,
        show (23 : ℕ) ≠ R by omega, show (23 : ℕ) ≠ 5 by decide, one_mul, hβ23]
    exfalso
    apply hnoQ q hqL _ hq5 hq23 hdq
    refine Finset.mem_sdiff.mpr ⟨hqP, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨he, ?_, ?_, ?_, ?_, hqR⟩
    · rintro rfl; exact absurd hdq (by decide)
    · rintro rfl; exact absurd hdq (by decide)
    · rintro rfl; exact absurd hdq (by decide)
    · rintro rfl; exact absurd hdq (by decide)
  have hprod := Finset.prod_le_prod (fun q hq => by linarith only [(hweak q (hP q (hLP (Finset.mem_filter.mp hq).1)).1).1]) localB
  simp only [Finset.prod_mul_distrib] at hprod
  rw [pow_zero, mul_one]
  refine hprod.trans ?_
  gcongr
  · exact singleton_prod_le _ h11 _
  · exact singleton_prod_le _ hB1000000 _
  · exact singleton_prod_le _ hF5 _
  · exact singleton_prod_le _ hF23 _

lemma z_bound_one {R : ℕ} {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hR : 1000000 ≤ R) (hLP : L ⊆ P)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3} : Finset ℕ))
    (β : ℕ → ℚ) (F5 F23 : ℚ) (hF5 : 1 ≤ F5) (hF23 : 1 ≤ F23)
    (hweak : ∀ p : ℕ, p.Prime → 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hβ5 : β 5 ≤ F5) (hβ23 : β 23 ≤ F23)
    (h17 : 17 ∉ P) (h29 : 29 ∉ P) (h41 : 41 ∉ P) (h59 : 59 ∉ P) (h83 : 83 ∉ P)
    (hβ47 : β 47 ≤ 128 / 125)
    (hbudget : ∑ q ∈ ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23, (q + 1).factorization 3 ≤ 1) :
    ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤
      β 11 * ((1000000 + 1 : ℚ) / (1000000 - 1)) * F5 * F23 * (128 / 125 : ℚ) ^ 1 := by
  classical
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let Q := ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23
  let Z := L.filter (fun q => 3 ∣ q + 1)
  let cost (q : ℕ) : ℕ := if q ∈ Q then (q + 1).factorization 3 else 0
  have hcost : ∑ q ∈ Z, cost q ≤ 1 := by
    calc ∑ q ∈ Z, cost q
        = ∑ q ∈ Z.filter (· ∈ Q), (q + 1).factorization 3 := by simp [cost, Finset.sum_filter]
      _ ≤ ∑ q ∈ Q, (q + 1).factorization 3 :=
          Finset.sum_le_sum_of_subset (fun q hq => (Finset.mem_filter.mp hq).2)
      _ ≤ 1 := hbudget
  have h11 : 1 ≤ β 11 := (hweak 11 (by decide)).1
  have hB1000000 : 1 ≤ B 1000000 := by norm_num [B]
  let y : ℚ := 128 / 125
  have hy : 1 ≤ y := by norm_num [y]
  let a := fun q : ℕ => if q = 11 then β 11 else 1
  let b := fun q : ℕ => if q = R then B 1000000 else 1
  let c := fun q : ℕ => if q = 5 then F5 else 1
  let d := fun q : ℕ => if q = 23 then F23 else 1
  have pa (q : ℕ) : 1 ≤ a q := by dsimp [a]; split_ifs <;> first | exact h11 | exact le_rfl
  have pb (q : ℕ) : 1 ≤ b q := by dsimp [b]; split_ifs <;> first | exact hB1000000 | exact le_rfl
  have pc (q : ℕ) : 1 ≤ c q := by dsimp [c]; split_ifs <;> first | exact hF5 | exact le_rfl
  have pd (q : ℕ) : 1 ≤ d q := by dsimp [d]; split_ifs <;> first | exact hF23 | exact le_rfl
  have base (q : ℕ) : 1 ≤ y ^ cost q := one_le_pow₀ hy
  have localB (q : ℕ) (hq : q ∈ Z) : β q ≤ a q * b q * c q * d q * y ^ cost q := by
    obtain ⟨hqL, hdq⟩ := Finset.mem_filter.mp hq
    have hqP := hLP hqL
    by_cases he : q = 11
    · subst q
      simp only [a, ite_true, eq_self]
      have h1 : 1 ≤ b 11 * c 11 * d 11 * y ^ cost 11 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (pb 11) (pc 11)) (pd 11)) (base 11)
      exact (le_mul_of_one_le_right (by linarith) h1).trans_eq (by ring)
    by_cases hqR : q = R
    · subst q
      have hn := (hweak R (hP R hqP).1).2.trans (B_anti (by decide) hR)
      simp only [a, b, he, ite_false, ite_true, one_mul]
      have h1 : 1 ≤ c R * d R * y ^ cost R :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (pc R) (pd R)) (base R)
      exact hn.trans ((le_mul_of_one_le_right (by linarith) h1).trans_eq (by dsimp [B]; ring))
    by_cases hq5 : q = 5
    · subst q
      simp only [a, b, c, d, ite_true, ite_false, show (5 : ℕ) ≠ 11 by decide,
        show (5 : ℕ) ≠ R by omega, show (5 : ℕ) ≠ 23 by decide, one_mul, mul_one]
      exact hβ5.trans (le_mul_of_one_le_right (by linarith) (base 5))
    by_cases hq23 : q = 23
    · subst q
      simp only [a, b, c, d, ite_true, ite_false, show (23 : ℕ) ≠ 11 by decide,
        show (23 : ℕ) ≠ R by omega, show (23 : ℕ) ≠ 5 by decide, one_mul, mul_one]
      exact hβ23.trans (le_mul_of_one_le_right (by linarith) (base 23))
    have hqQ : q ∈ Q := by
      refine Finset.mem_erase.mpr ⟨hq23, Finset.mem_erase.mpr ⟨hq5, Finset.mem_sdiff.mpr ⟨hqP, ?_⟩⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨he, ?_, ?_, ?_, ?_, hqR⟩
      · rintro rfl; exact absurd hdq (by decide)
      · rintro rfl; exact absurd hdq (by decide)
      · rintro rfl; exact absurd hdq (by decide)
      · rintro rfl; exact absurd hdq (by decide)
    have hcostq : cost q = (q + 1).factorization 3 := if_pos hqQ
    have hpos3 : 1 ≤ (q + 1).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by omega) hdq
    have hle1 : (q + 1).factorization 3 ≤ 1 := by
      calc (q + 1).factorization 3
          ≤ ∑ x ∈ Q, (x + 1).factorization 3 :=
            Finset.single_le_sum (f := fun x => (x + 1).factorization 3) (fun _ _ => Nat.zero_le _) hqQ
        _ ≤ 1 := hbudget
    have heq1 : (q + 1).factorization 3 = 1 := by omega
    simp only [a, b, c, d, he, hqR, hq5, hq23, ite_false, one_mul, hcostq, heq1, pow_one]
    by_cases hq47 : q = 47
    · subst q; exact hβ47
    · have h113 : 113 ≤ q := by
        by_contra! hlt
        have hcheck : ∀ x : Fin 113, x.val.Prime → x.val ≠ 2 → 3 ∣ x.val + 1 →
            ¬ 9 ∣ x.val + 1 →
            x.val = 5 ∨ x.val = 11 ∨ x.val = 17 ∨ x.val = 23 ∨ x.val = 29 ∨
            x.val = 41 ∨ x.val = 47 ∨ x.val = 59 ∨ x.val = 83 ∨ x.val = 101 := by
          decide +kernel
        have h9 : ¬ 9 ∣ q + 1 := by
          intro h9d
          have h2 : 2 ≤ (q + 1).factorization 3 :=
            (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h9d
          omega
        rcases hcheck ⟨q, hlt⟩ (hP q hqP).1 (hP q hqP).2 hdq h9 with
          h | h | h | h | h | h | h | h | h | h
        · exact hq5 h
        · exact he h
        · exact h17 (h ▸ hqP)
        · exact hq23 h
        · exact h29 (h ▸ hqP)
        · exact h41 (h ▸ hqP)
        · exact hq47 h
        · exact h59 (h ▸ hqP)
        · exact h83 (h ▸ hqP)
        · dsimp at h; subst h
          have := hleaf 101 hqL 17 (by decide) (by decide) (by decide)
          simp at this
      exact (hweak q (hP q hqP).1).2.trans ((B_anti (by decide) h113).trans (by norm_num [B, y]))
  have hprod := Finset.prod_le_prod (fun q hq => by linarith only [(hweak q (hP q (hLP (Finset.mem_filter.mp hq).1)).1).1]) localB
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  refine hprod.trans ?_
  gcongr
  · exact singleton_prod_le _ h11 _
  · exact singleton_prod_le _ hB1000000 _
  · exact singleton_prod_le _ hF5 _
  · exact singleton_prod_le _ hF23 _

lemma no_Q_div3_of_witness {P L : Finset ℕ} {R z : ℕ}
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3} : Finset ℕ))
    (hzQ : z ∈ ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23)
    (hz3 : 3 ∣ z + 1) (hzNotL : z ∉ L)
    (hbudget : ∑ q ∈ ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23, (q + 1).factorization 3 ≤ 1) :
    ∀ q ∈ L, q ∈ P \ {11, 31, 43, 61, 5503, R} → q ≠ 5 → q ≠ 23 → ¬ 3 ∣ q + 1 := by
  intro q hqL hqS hq5 hq23 hq3
  let Q := ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23
  have hqQ : q ∈ Q := Finset.mem_erase.mpr ⟨hq23, Finset.mem_erase.mpr ⟨hq5, hqS⟩⟩
  have hqz : q ≠ z := fun e => hzNotL (e ▸ hqL)
  have hpos_z : 1 ≤ (z + 1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by omega) hz3
  have hpos_q : 1 ≤ (q + 1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by omega) hq3
  have hsub : ({q, z} : Finset ℕ) ⊆ Q := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hqQ
    · rw [Finset.mem_singleton.mp hx]; exact hzQ
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    (f := fun x => (x + 1).factorization 3)
  rw [Finset.sum_pair hqz] at hsum
  dsimp only [Q] at hsum
  omega

lemma budget_zero_contra {P : Finset ℕ} {R z : ℕ}
    (hzQ : z ∈ ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23)
    (hz3 : 3 ∣ z + 1)
    {w : ℕ} (hwQ : w ∈ ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23)
    (hw3 : 3 ∣ w + 1) (hne : w ≠ z)
    (hbudget : ∑ q ∈ ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23, (q + 1).factorization 3 ≤ 1) :
    False := by
  have hpos_z : 1 ≤ (z + 1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by omega) hz3
  have hpos_w : 1 ≤ (w + 1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by omega) hw3
  have hsub : ({w, z} : Finset ℕ) ⊆ ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hwQ
    · rw [Finset.mem_singleton.mp hx]; exact hzQ
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    (f := fun x => (x + 1).factorization 3)
  rw [Finset.sum_pair hne] at hsum
  omega

lemma mem_Q_of_small {P : Finset ℕ} {R q : ℕ}
    (hqP : q ∈ P) (hR : 1000000 ≤ R) (hq_small : q < 1000000)
    (hq5 : q ≠ 5) (hq11 : q ≠ 11) (hq23 : q ≠ 23) (hq31 : q ≠ 31)
    (hq43 : q ≠ 43) (hq61 : q ≠ 61) (hq5503 : q ≠ 5503) :
    q ∈ ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23 := by
  refine Finset.mem_erase.mpr ⟨hq23, Finset.mem_erase.mpr ⟨hq5, Finset.mem_sdiff.mpr ⟨hqP, ?_⟩⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hq11, hq31, hq43, hq61, hq5503, by omega⟩

lemma mem_Q_of_dvd_add_one {P : Finset ℕ} {R c w : ℕ}
    (hwP : w ∈ P) (hwR : w ≠ R) (hcw : c ∣ w + 1)
    (hsmall : ∀ x ∈ ({5, 11, 23, 31, 43, 61, 5503} : Finset ℕ), ¬ c ∣ x + 1) :
    w ∈ ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23 := by
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨hwP, ?_⟩⟩⟩
  · rintro rfl; exact hsmall 23 (by decide) hcw
  · rintro rfl; exact hsmall 5 (by decide) hcw
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, hwR⟩
    · rintro rfl; exact hsmall 11 (by decide) hcw
    · rintro rfl; exact hsmall 31 (by decide) hcw
    · rintro rfl; exact hsmall 43 (by decide) hcw
    · rintro rfl; exact hsmall 61 (by decide) hcw
    · rintro rfl; exact hsmall 5503 (by decide) hcw

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma kill_branch {m R u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 20 ≤ m) (hm33 : 2 ^ 33 ∣ m) (hR : 1000000 ≤ R)
    (h3 : 3 ∉ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P) (h23 : 23 ∈ P)
    (h31 : 31 ∈ P) (h43 : 43 ∈ P) (h61 : 61 ∈ P) (h5503 : 5503 ∈ P) (hRP : R ∈ P)
    (h17 : 17 ∉ P) (h367 : 367 ∉ P)
    (hsat : ∀ p ∈ P, ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1))
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hbudget : ∑ q ∈ ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23, (q + 1).factorization 3 ≤ 1)
    (huP : u ∈ P) (hvP : v ∈ P) (h5u : 5 ∣ u + 1) (h7v : 7 ∣ v + 1)
    (huv_cases : u ∈ ({19, 29, 59, 79, 89} : Finset ℕ) ∨ v ∈ ({13, 41, 83} : Finset ℕ))
    (hnot_19_13 : ¬ (u = 19 ∧ v = 13)) : False := by
  classical
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  obtain ⟨S1, -, S3, -, -, -, -, _⟩ := facts hP hK_three E
  let Q := ((P \ {11, 31, 43, 61, 5503, R}).erase 5).erase 23
  have uniq5 : ∀ p ∈ P, 5 ∣ p + 1 → p = u := fun p hp h => S3 5 (by decide) (by decide) (by decide) p hp u huP h h5u
  have uniq7 : ∀ p ∈ P, 7 ∣ p + 1 → p = v := fun p hp h => S3 7 (by decide) (by decide) (by decide) p hp v hvP h h7v
  let W₀ (p : ℕ) : ℚ :=
    if p = 3 then 1
    else if p = 31 then 64 / 61
    else if p = 61 then 62 / 61
    else if p = 11 then (12 / 11) * (44 / 43) * B 5503
    else if p = 43 then (44 / 43) * B 5503
    else B p
  have hW₀_weak : ∀ p : ℕ, p.Prime → 1 ≤ W₀ p ∧ W₀ p ≤ B p := by
    intro p hp
    dsimp [W₀]
    split_ifs
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · refine ⟨?_, le_rfl⟩
      have h1 := one_add_le_B hp.two_le
      have h2 : (0 : ℚ) ≤ 1 / p := by positivity
      dsimp [B]
      linarith
  have hW₀_low : ∀ p ∈ P, p ≠ 3 → 1 + 1 / (p : ℚ) ≤ W₀ p := by
    intro p hp hp3
    dsimp [W₀]
    rw [if_neg hp3]
    split_ifs
    · subst p; norm_num
    · subst p; norm_num
    · subst p; norm_num [B]
    · subst p; norm_num [B]
    · exact one_add_le_B (hP p hp).1.two_le
  have hW₀_step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (c = 31 ∨ c = 61 ∨ c = 11 ∨ c = 43) → (1 + 1 / (c : ℚ)) * W₀ p ≤ W₀ c := by
    intro p hp c hc hdiv hcase
    rcases hcase with rfl | rfl | rfl | rfl
    · have hp61 : p = 61 := by by_contra hpne; exact (hsat p hp).2 hpne hdiv
      subst p; norm_num [W₀]
    · exact ((hsat p hp).1 hdiv).elim
    · have hp43 : p = 43 := S3 11 (by decide) (by decide) (by decide) p hp 43 h43 hdiv (by decide)
      subst p; norm_num [W₀, B]
    · have hp5503 : p = 5503 := S3 43 (by decide) (by decide) (by decide) p hp 5503 h5503 hdiv (by decide)
      subst p; norm_num [W₀, B]
  have leB (F5 F7 F23 : ℚ) (c1 : ℕ) (v1 : ℚ) (c2 : ℕ) (v2 : ℚ)
      (hF5 : F5 ≤ B 5) (hF7 : F7 ≤ B 7) (hF23 : F23 ≤ B 23) (hv1 : v1 ≤ B c1) (hv2 : v2 ≤ B c2)
      (p : ℕ) (hp : p ∈ P) :
      (if p = 5 then F5 else if p = 7 then F7 else if p = 23 then F23
        else if p = c1 then v1 else if p = c2 then v2 else W₀ p) ≤ B p := by
    split_ifs
    · subst p; exact hF5
    · subst p; exact hF7
    · subst p; exact hF23
    · subst p; exact hv1
    · subst p; exact hv2
    · exact (hW₀_weak p (hP p hp).1).2
  have leB1 (F5 F7 F23 : ℚ) (c1 : ℕ) (v1 : ℚ)
      (hF5 : F5 ≤ B 5) (hF7 : F7 ≤ B 7) (hF23 : F23 ≤ B 23) (hv1 : v1 ≤ B c1)
      (p : ℕ) (hp : p ∈ P) :
      (if p = 5 then F5 else if p = 7 then F7 else if p = 23 then F23
        else if p = 47 then 128 / 125 else if p = c1 then v1 else W₀ p) ≤ B p := by
    split_ifs
    · subst p; exact hF5
    · subst p; exact hF7
    · subst p; exact hF23
    · subst p; norm_num [B]
    · subst p; exact hv1
    · exact (hW₀_weak p (hP p hp).1).2
  have run_zero (F5 F7 F23 : ℚ) (c1 : ℕ) (v1 : ℚ) (c2 : ℕ) (v2 : ℚ)
      (hF5 : 1 ≤ F5 ∧ F5 ≤ B 5) (hF7 : 1 ≤ F7 ∧ F7 ≤ B 7) (hF23 : 1 ≤ F23 ∧ F23 ≤ B 23)
      (hv1 : 1 ≤ v1 ∧ v1 ≤ B c1) (hv2 : 1 ≤ v2 ∧ v2 ≤ B c2)
      (hlow5 : 1 + 1 / (5 : ℚ) ≤ F5) (hlow7 : 1 + 1 / (7 : ℚ) ≤ F7) (hlow23 : 1 + 1 / (23 : ℚ) ≤ F23)
      (hlow1 : ∀ p ∈ P, p = c1 → 1 + 1 / (c1 : ℚ) ≤ v1)
      (hlow2 : ∀ p ∈ P, p = c2 → 1 + 1 / (c2 : ℚ) ≤ v2)
      (hc1_disj : c1 ∉ ({3, 5, 7, 11, 23, 31, 43, 61} : Finset ℕ))
      (hc2_disj : c2 ∉ ({3, 5, 7, 11, 23, 31, 43, 61} : Finset ℕ))
      (h12 : c1 ≠ c2)
      (hstep5 : (1 + 1 / (5 : ℚ)) * (if u = 5 then F5 else if u = 7 then F7 else if u = 23 then F23 else if u = c1 then v1 else if u = c2 then v2 else W₀ u) ≤ F5)
      (hstep7 : (1 + 1 / (7 : ℚ)) * (if v = 5 then F5 else if v = 7 then F7 else if v = 23 then F23 else if v = c1 then v1 else if v = c2 then v2 else W₀ v) ≤ F7)
      (hstep23 : ∀ p ∈ P, 23 ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ p + 1 → 23 ≤ c') →
        F23 ≠ B 23 →
        (1 + 1 / (23 : ℚ)) * (if p = 5 then F5 else if p = 7 then F7 else if p = 23 then F23 else if p = c1 then v1 else if p = c2 then v2 else W₀ p) ≤ F23)
      (hstep1 : ∀ p ∈ P, c1 ∈ P → c1 ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ p + 1 → c1 ≤ c') →
        v1 ≠ B c1 →
        (1 + 1 / (c1 : ℚ)) * (if p = 5 then F5 else if p = 7 then F7 else if p = 23 then F23 else if p = c1 then v1 else if p = c2 then v2 else W₀ p) ≤ v1)
      (hstep2 : ∀ p ∈ P, c2 ∈ P → c2 ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ p + 1 → c2 ≤ c') →
        v2 ≠ B c2 →
        (1 + 1 / (c2 : ℚ)) * (if p = 5 then F5 else if p = 7 then F7 else if p = 23 then F23 else if p = c1 then v1 else if p = c2 then v2 else W₀ p) ≤ v2)
      (hz : ∃ z ∈ Q, 3 ∣ z + 1 ∧ ∃ cz ∈ P, cz ≠ 2 ∧ cz ≠ 3 ∧ cz ∣ z + 1)
      (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) *
        ((1 * F7 * (64 / 61) * B 127) * (2048 / 2047)) *
        (((12 / 11) * (44 / 43) * B 5503) * B 1000000 * F5 * F23 * (1 : ℚ) ^ 0) < 2) :
      False := by
    let β (p : ℕ) : ℚ :=
      if p = 5 then F5 else if p = 7 then F7 else if p = 23 then F23
      else if p = c1 then v1 else if p = c2 then v2 else W₀ p
    have hβ_weak : ∀ p : ℕ, p.Prime → 1 ≤ β p ∧ β p ≤ B p := by
      intro p hp
      dsimp [β]
      split_ifs
      · subst p; exact hF5
      · subst p; exact hF7
      · subst p; exact hF23
      · subst p; exact hv1
      · subst p; exact hv2
      · exact hW₀_weak p hp
    have hβ_low : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p := by
      intro p hp
      have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
      dsimp [β]
      split_ifs with h_5 h_7 h_23 h_c1 h_c2
      · subst p; exact hlow5
      · subst p; exact hlow7
      · subst p; exact hlow23
      · rw [h_c1]; exact hlow1 p hp h_c1
      · rw [h_c2]; exact hlow2 p hp h_c2
      · exact hW₀_low p hp hp3
    have hβ_step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ B c → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hdiv hleast hne
      have hleast' : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ p + 1 → c ≤ c' :=
        fun c' ha hb hc3 hd => hleast c' ha hb (by simpa using hc3) hd
      by_cases hc5 : c = 5
      · subst c; have hpu := uniq5 p hp hdiv; subst p; simp only [β, if_pos rfl]; exact hstep5
      by_cases hc7 : c = 7
      · subst c; have hpv := uniq7 p hp hdiv; subst p; simp only [β, if_neg (by decide : (7 : ℕ) ≠ 5), if_pos rfl]; exact hstep7
      by_cases hc23 : c = 23
      · subst c; simp only [β, if_neg (by decide : (23 : ℕ) ≠ 5), if_neg (by decide : (23 : ℕ) ≠ 7), if_pos rfl] at hne ⊢
        exact hstep23 p hp hdiv hleast' hne
      by_cases hcc1 : c = c1
      · subst c
        have h51 : c1 ≠ 5 := fun e => hc1_disj (by simp [e])
        have h71 : c1 ≠ 7 := fun e => hc1_disj (by simp [e])
        have h231 : c1 ≠ 23 := fun e => hc1_disj (by simp [e])
        simp only [β, if_neg h51, if_neg h71, if_neg h231, if_pos rfl] at hne ⊢
        exact hstep1 p hp hc hdiv hleast' hne
      by_cases hcc2 : c = c2
      · subst c
        have h52 : c2 ≠ 5 := fun e => hc2_disj (by simp [e])
        have h72 : c2 ≠ 7 := fun e => hc2_disj (by simp [e])
        have h232 : c2 ≠ 23 := fun e => hc2_disj (by simp [e])
        have h12' : c2 ≠ c1 := h12.symm
        simp only [β, if_neg h52, if_neg h72, if_neg h232, if_neg h12', if_pos rfl] at hne ⊢
        exact hstep2 p hp hc hdiv hleast' hne
      have hW_eq : β c = W₀ c := by simp [β, hc5, hc7, hc23, hcc1, hcc2]
      rw [hW_eq] at hne ⊢
      have hcore : c = 31 ∨ c = 61 ∨ c = 11 ∨ c = 43 := by
        by_contra hnot
        simp only [not_or] at hnot
        have : W₀ c = B c := by simp [W₀, show c ≠ 3 from fun e => h3 (e ▸ hc), hnot]
        exact hne this
      rcases hcore with rfl | rfl | rfl | rfl
      · have hp61 : p = 61 := by by_contra hpne; exact (hsat p hp).2 hpne hdiv
        subst p
        have h61c1 : (61 : ℕ) ≠ c1 := fun e => hc1_disj (by simp [← e])
        have h61c2 : (61 : ℕ) ≠ c2 := fun e => hc2_disj (by simp [← e])
        simp [β, W₀, h61c1, h61c2]
        norm_num
      · exact ((hsat p hp).1 hdiv).elim
      · have hp43 : p = 43 := S3 11 (by decide) (by decide) (by decide) p hp 43 h43 hdiv (by decide)
        subst p
        have h43c1 : (43 : ℕ) ≠ c1 := fun e => hc1_disj (by simp [← e])
        have h43c2 : (43 : ℕ) ≠ c2 := fun e => hc2_disj (by simp [← e])
        simp [β, W₀, h43c1, h43c2]
        norm_num [B]
      · have hp5503 : p = 5503 := S3 43 (by decide) (by decide) (by decide) p hp 5503 h5503 hdiv (by decide)
        subst p
        have hle5503 : β 5503 ≤ B 5503 := (hβ_weak 5503 (by norm_num)).2
        have hstep43 : (1 + 1 / (43 : ℚ)) * B 5503 ≤ W₀ 43 := by norm_num [W₀, B]
        exact (mul_le_mul_of_nonneg_left hle5503 (by positivity)).trans hstep43
    have hβ3 : β 3 = 1 := by
      have h3c1 : (3 : ℕ) ≠ c1 := fun e => hc1_disj (by simp [← e])
      have h3c2 : (3 : ℕ) ≠ c2 := fun e => hc2_disj (by simp [← e])
      simp [β, W₀, h3c1, h3c2]
    have hβ31 : β 31 = 64 / 61 := by
      have h31c1 : (31 : ℕ) ≠ c1 := fun e => hc1_disj (by simp [← e])
      have h31c2 : (31 : ℕ) ≠ c2 := fun e => hc2_disj (by simp [← e])
      simp [β, W₀, h31c1, h31c2]
    have hβ11 : β 11 = (12 / 11) * (44 / 43) * B 5503 := by
      have h11c1 : (11 : ℕ) ≠ c1 := fun e => hc1_disj (by simp [← e])
      have h11c2 : (11 : ℕ) ≠ c2 := fun e => hc2_disj (by simp [← e])
      simp [β, W₀, h11c1, h11c2]
    have hβ5 : β 5 ≤ F5 := by simp [β]
    have hβ7 : β 7 ≤ F7 := by simp [β]
    have hβ23 : β 23 ≤ F23 := by simp [β]
    obtain ⟨z, hzQ, hz3, cz, hczP, hcz2, hcz3, hczd⟩ := hz
    refine master_contradiction hP hm hR E β F5 F7 F23 1 0 hβ_weak hβ_low hβ_step
      hβ3 hβ31 hβ11 hβ5 hβ7 hβ23 ?_ (by simpa only [B, hβ11, Nat.cast_ofNat] using hnum)
    intro L hLP hleaf
    have hzNotL : z ∉ L := fun hzL => hcz3 (Finset.mem_singleton.mp (hleaf z hzL cz (hP cz hczP).1 hcz2 hczd))
    exact z_bound_zero hP hR hLP β F5 F23 hF5.1 hF23.1 hβ_weak hβ5 hβ23
      (no_Q_div3_of_witness hleaf hzQ hz3 hzNotL hbudget)
  have run_one (F5 F7 F23 : ℚ) (c1 : ℕ) (v1 : ℚ)
      (hF5 : 1 ≤ F5 ∧ F5 ≤ B 5) (hF7 : 1 ≤ F7 ∧ F7 ≤ B 7) (hF23 : 1 ≤ F23 ∧ F23 ≤ B 23)
      (hv1 : 1 ≤ v1 ∧ v1 ≤ B c1)
      (hlow5 : 1 + 1 / (5 : ℚ) ≤ F5) (hlow7 : 1 + 1 / (7 : ℚ) ≤ F7) (hlow23 : 1 + 1 / (23 : ℚ) ≤ F23)
      (hlow1 : ∀ p ∈ P, p = c1 → 1 + 1 / (c1 : ℚ) ≤ v1)
      (hc1_disj : c1 ∉ ({3, 5, 7, 11, 23, 31, 43, 47, 61} : Finset ℕ))
      (h29 : 29 ∉ P) (h41 : 41 ∉ P) (h59 : 59 ∉ P) (h83 : 83 ∉ P)
      (hstep5 : (1 + 1 / (5 : ℚ)) * (if u = 5 then F5 else if u = 7 then F7 else if u = 23 then F23 else if u = 47 then 128 / 125 else if u = c1 then v1 else W₀ u) ≤ F5)
      (hstep7 : (1 + 1 / (7 : ℚ)) * (if v = 5 then F5 else if v = 7 then F7 else if v = 23 then F23 else if v = 47 then 128 / 125 else if v = c1 then v1 else W₀ v) ≤ F7)
      (hstep23 : ∀ p ∈ P, 23 ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ p + 1 → 23 ≤ c') →
        (1 + 1 / (23 : ℚ)) * (if p = 5 then F5 else if p = 7 then F7 else if p = 23 then F23 else if p = 47 then 128 / 125 else if p = c1 then v1 else W₀ p) ≤ F23)
      (hstep1 : ∀ p ∈ P, c1 ∈ P → c1 ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ p + 1 → c1 ≤ c') →
        v1 ≠ B c1 →
        (1 + 1 / (c1 : ℚ)) * (if p = 5 then F5 else if p = 7 then F7 else if p = 23 then F23 else if p = 47 then 128 / 125 else if p = c1 then v1 else W₀ p) ≤ v1)
      (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (244 / 243) *
        ((1 * F7 * (64 / 61) * B 127) * (2048 / 2047)) *
        (((12 / 11) * (44 / 43) * B 5503) * B 1000000 * F5 * F23 * (128 / 125 : ℚ) ^ 1) < 2) :
      False := by
    let β (p : ℕ) : ℚ :=
      if p = 5 then F5 else if p = 7 then F7 else if p = 23 then F23
      else if p = 47 then 128 / 125 else if p = c1 then v1 else W₀ p
    have hβ_weak : ∀ p : ℕ, p.Prime → 1 ≤ β p ∧ β p ≤ B p := by
      intro p hp
      dsimp [β]
      split_ifs
      · subst p; exact hF5
      · subst p; exact hF7
      · subst p; exact hF23
      · subst p; norm_num [B]
      · subst p; exact hv1
      · exact hW₀_weak p hp
    have hβ_low : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p := by
      intro p hp
      have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
      dsimp [β]
      split_ifs with h_5 h_7 h_23 h_47 h_c1
      · subst p; exact hlow5
      · subst p; exact hlow7
      · subst p; exact hlow23
      · subst p; norm_num
      · rw [h_c1]; exact hlow1 p hp h_c1
      · exact hW₀_low p hp hp3
    have hβ_step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ B c → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hdiv hleast hne
      have hleast' : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ p + 1 → c ≤ c' :=
        fun c' ha hb hc3 hd => hleast c' ha hb (by simpa using hc3) hd
      by_cases hc5 : c = 5
      · subst c; have hpu := uniq5 p hp hdiv; subst p; simp only [β, if_pos rfl]; exact hstep5
      by_cases hc7 : c = 7
      · subst c; have hpv := uniq7 p hp hdiv; subst p; simp only [β, if_neg (by decide : (7 : ℕ) ≠ 5), if_pos rfl]; exact hstep7
      by_cases hc23 : c = 23
      · subst c; simp only [β, if_neg (by decide : (23 : ℕ) ≠ 5), if_neg (by decide : (23 : ℕ) ≠ 7), if_pos rfl]; exact hstep23 p hp hdiv hleast'
      by_cases hc47 : c = 47
      · subst c
        have h47Q : 47 ∈ Q := mem_Q_of_small hc hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hp_ge_751 : 751 ≤ p := by
          by_cases hpR : p = R
          · omega
          · have hpQ : p ∈ Q := mem_Q_of_dvd_add_one hp hpR hdiv (by decide)
            have hnd3 : ¬ 3 ∣ p + 1 := fun hd3 =>
              budget_zero_contra h47Q (by decide) hpQ hd3 (by rintro rfl; exact absurd hdiv (by decide)) hbudget
            by_contra! hlt
            obtain ⟨k, hk⟩ := hdiv
            have hk_lt : k < 16 := by omega
            have chk : ∀ k : Fin 16, ¬ 3 ∣ 47 * k.val → (47 * k.val - 1).Prime → 47 * k.val - 1 ≠ 2 → False := by decide
            exact chk ⟨k, hk_lt⟩ (hk ▸ hnd3) (by rw [show 47 * k - 1 = p by omega]; exact (hP p hp).1) (by omega)
        have hpB : β p ≤ 376 / 375 :=
          (hβ_weak p (hP p hp).1).2.trans ((B_anti (by decide) hp_ge_751).trans (by norm_num [B]))
        have h47eq : β 47 = 128 / 125 := by simp [β]
        change (1 + 1 / (47 : ℚ)) * β p ≤ β 47
        rw [h47eq]
        linarith
      by_cases hcc1 : c = c1
      · subst c
        have h51 : c1 ≠ 5 := fun e => hc1_disj (by simp [e])
        have h71 : c1 ≠ 7 := fun e => hc1_disj (by simp [e])
        have h231 : c1 ≠ 23 := fun e => hc1_disj (by simp [e])
        have h471 : c1 ≠ 47 := fun e => hc1_disj (by simp [e])
        simp only [β, if_neg h51, if_neg h71, if_neg h231, if_neg h471, if_pos rfl] at hne ⊢
        exact hstep1 p hp hc hdiv hleast' hne
      have hW_eq : β c = W₀ c := by simp [β, hc5, hc7, hc23, hc47, hcc1]
      rw [hW_eq] at hne ⊢
      have hcore : c = 31 ∨ c = 61 ∨ c = 11 ∨ c = 43 := by
        by_contra hnot
        simp only [not_or] at hnot
        have : W₀ c = B c := by simp [W₀, show c ≠ 3 from fun e => h3 (e ▸ hc), hnot]
        exact hne this
      rcases hcore with rfl | rfl | rfl | rfl
      · have hp61 : p = 61 := by by_contra hpne; exact (hsat p hp).2 hpne hdiv
        subst p
        have h61c1 : (61 : ℕ) ≠ c1 := fun e => hc1_disj (by simp [← e])
        simp [β, W₀, h61c1]
        norm_num
      · exact ((hsat p hp).1 hdiv).elim
      · have hp43 : p = 43 := S3 11 (by decide) (by decide) (by decide) p hp 43 h43 hdiv (by decide)
        subst p
        have h43c1 : (43 : ℕ) ≠ c1 := fun e => hc1_disj (by simp [← e])
        simp [β, W₀, h43c1]
        norm_num [B]
      · have hp5503 : p = 5503 := S3 43 (by decide) (by decide) (by decide) p hp 5503 h5503 hdiv (by decide)
        subst p
        have hle5503 : β 5503 ≤ B 5503 := (hβ_weak 5503 (by norm_num)).2
        have hstep43 : (1 + 1 / (43 : ℚ)) * B 5503 ≤ W₀ 43 := by norm_num [W₀, B]
        exact (mul_le_mul_of_nonneg_left hle5503 (by positivity)).trans hstep43
    have hβ3 : β 3 = 1 := by
      have h3c1 : (3 : ℕ) ≠ c1 := fun e => hc1_disj (by simp [← e])
      simp [β, W₀, h3c1]
    have hβ31 : β 31 = 64 / 61 := by
      have h31c1 : (31 : ℕ) ≠ c1 := fun e => hc1_disj (by simp [← e])
      simp [β, W₀, h31c1]
    have hβ11 : β 11 = (12 / 11) * (44 / 43) * B 5503 := by
      have h11c1 : (11 : ℕ) ≠ c1 := fun e => hc1_disj (by simp [← e])
      simp [β, W₀, h11c1]
    have hβ5 : β 5 ≤ F5 := by simp [β]
    have hβ7 : β 7 ≤ F7 := by simp [β]
    have hβ23 : β 23 ≤ F23 := by simp [β]
    have hβ47 : β 47 ≤ 128 / 125 := by simp [β]
    refine master_contradiction hP hm hR E β F5 F7 F23 (128 / 125) 1 hβ_weak hβ_low hβ_step
      hβ3 hβ31 hβ11 hβ5 hβ7 hβ23 ?_ (by simpa only [B, hβ11, Nat.cast_ofNat] using hnum)
    intro L hLP hleaf
    exact z_bound_one hP hR hLP hleaf β F5 F23 hF5.1 hF23.1 hβ_weak hβ5 hβ23
      h17 h29 h41 h59 h83 hβ47 hbudget
  -- Eliminate u = 89 first
  have hu89 : u ≠ 89 := by
    rintro rfl
    have h89Q : 89 ∈ Q := mem_Q_of_small huP hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h2 : 2 ≤ (89 + 1 : ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide : 3 ^ 2 ∣ 89 + 1)
    have hle := Finset.single_le_sum (f := fun q => (q + 1).factorization 3) (fun _ _ => Nat.zero_le _) h89Q
    dsimp only [Q] at hle
    omega
  -- Common floor helpers
  have u_floor_79 : u ∉ ({19, 29, 59} : Finset ℕ) → 79 ≤ u := by
    intro hnot; by_contra! hlt
    obtain ⟨k, hk⟩ := h5u
    have hk_lt : k < 16 := by omega
    have chk : ∀ k : Fin 16, (5 * k.val - 1).Prime → 5 * k.val - 1 ≠ 2 →
        5 * k.val - 1 = 19 ∨ 5 * k.val - 1 = 29 ∨ 5 * k.val - 1 = 59 := by decide
    have hu_eq : 5 * k - 1 = u := by omega
    rcases chk ⟨k, hk_lt⟩ (hu_eq ▸ (hP u huP).1) (hu_eq ▸ (hP u huP).2) with h | h | h <;>
      exact hnot (by simp [← hu_eq, h])
  have u_floor_97 : u ∉ ({19, 29, 59, 79} : Finset ℕ) → 97 ≤ u := by
    intro hnot; by_contra! hlt
    obtain ⟨k, hk⟩ := h5u
    have hk_lt : k < 20 := by omega
    have chk : ∀ k : Fin 20, (5 * k.val - 1).Prime → 5 * k.val - 1 ≠ 2 →
        5 * k.val - 1 = 19 ∨ 5 * k.val - 1 = 29 ∨ 5 * k.val - 1 = 59 ∨ 5 * k.val - 1 = 79 ∨ 5 * k.val - 1 = 89 := by decide
    have hu_eq : 5 * k - 1 = u := by omega
    rcases chk ⟨k, hk_lt⟩ (hu_eq ▸ (hP u huP).1) (hu_eq ▸ (hP u huP).2) with h | h | h | h | h
    · exact hnot (by simp [← hu_eq, h])
    · exact hnot (by simp [← hu_eq, h])
    · exact hnot (by simp [← hu_eq, h])
    · exact hnot (by simp [← hu_eq, h])
    · exact hu89 (hu_eq ▸ h)
  have v_floor_97 : v ∉ ({13, 41, 83} : Finset ℕ) → 97 ≤ v := by
    intro hnot; by_contra! hlt
    obtain ⟨k, hk⟩ := h7v
    have hk_lt : k < 14 := by omega
    have chk : ∀ k : Fin 14, (7 * k.val - 1).Prime → 7 * k.val - 1 ≠ 2 →
        7 * k.val - 1 = 13 ∨ 7 * k.val - 1 = 41 ∨ 7 * k.val - 1 = 83 := by decide
    have hv_eq : 7 * k - 1 = v := by omega
    rcases chk ⟨k, hk_lt⟩ (hv_eq ▸ (hP v hvP).1) (hv_eq ▸ (hP v hvP).2) with h | h | h <;>
      exact hnot (by simp [← hv_eq, h])
  obtain ⟨w23, hw23P, hw23⟩ := has_supplier hP hm33 E h23 (by decide) (by decide)
  have hw23_ge_137 : 3 ∣ w23 + 1 → 137 ≤ w23 := by
    intro hd3; by_contra! hlt
    obtain ⟨k, hk⟩ := hw23
    have hk_lt : k < 6 := by omega
    have chk : ∀ k : Fin 6, 3 ∣ 23 * k.val → (23 * k.val - 1).Prime → False := by decide
    exact chk ⟨k, hk_lt⟩ (hk ▸ hd3) (by rw [show 23 * k - 1 = w23 by omega]; exact (hP w23 hw23P).1)
  have hw23_no3_ge : ¬ 3 ∣ w23 + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ w23 + 1 → 23 ≤ c') →
      1471 ≤ w23 := by
    intro hnd3 hleast; by_contra! hlt
    obtain ⟨k, hk⟩ := hw23
    have hk_lt : k < 64 := by omega
    have chk : ∀ k : Fin 64, ¬ 3 ∣ 23 * k.val → (23 * k.val - 1).Prime →
        23 * k.val - 1 = 229 ∨ 23 * k.val - 1 = 367 ∨ 23 * k.val - 1 = 643 ∨ 23 * k.val - 1 = 919 := by decide
    have hw_eq : 23 * k - 1 = w23 := by omega
    rcases chk ⟨k, hk_lt⟩ (hk ▸ hnd3) (hw_eq ▸ (hP w23 hw23P).1) with h | h | h | h
    · have := hleast 5 (by decide) (by decide) (by decide) (by rw [← hw_eq, h]; decide); omega
    · exact h367 (by rw [← hw_eq, h] at hw23P; exact hw23P)
    · have := hleast 7 (by decide) (by decide) (by decide) (by rw [← hw_eq, h]; decide); omega
    · have := hleast 5 (by decide) (by decide) (by decide) (by rw [← hw_eq, h]; decide); omega
  have w23_ge_of_witness : ∀ z ∈ Q, 3 ∣ z + 1 → ¬ 23 ∣ z + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ w23 + 1 → 23 ≤ c') →
      1471 ≤ w23 := by
    intro z hzQ hz3 hz23 hleast
    by_cases hwR : w23 = R
    · omega
    · have hwQ : w23 ∈ Q := mem_Q_of_dvd_add_one hw23P hwR hw23 (by decide)
      have hne : w23 ≠ z := fun e => hz23 (e ▸ hw23)
      exact hw23_no3_ge (fun hd3 => budget_zero_contra hzQ hz3 hwQ hd3 hne hbudget) hleast
  have hw13_ge : ∀ p ∈ P, 13 ∣ p + 1 → 103 ≤ p := by
    intro p hp hdiv; by_contra! hlt
    obtain ⟨k, hk⟩ := hdiv
    have hk_lt : k < 8 := by omega
    have chk : ∀ k : Fin 8, (13 * k.val - 1).Prime → False := by decide
    exact chk ⟨k, hk_lt⟩ (by rw [show 13 * k - 1 = p by omega]; exact (hP p hp).1)
  have hw79_ge : ∀ p ∈ P, 79 ∣ p + 1 → 157 ≤ p := by
    intro p hp hdiv; by_contra! hlt
    obtain ⟨k, hk⟩ := hdiv
    have hk_lt : k < 2 := by omega
    have chk : ∀ k : Fin 2, (79 * k.val - 1).Prime → False := by decide
    exact chk ⟨k, hk_lt⟩ (by rw [show 79 * k - 1 = p by omega]; exact (hP p hp).1)
  -- 1. u = 29
  by_cases h_u29 : u = 29
  · subst u
    have h29Q : 29 ∈ Q := mem_Q_of_small huP hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hv41 : v ≠ 41 := by
      rintro rfl
      exact budget_zero_contra h29Q (by decide)
        (mem_Q_of_small hvP hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) hbudget
    have hv83 : v ≠ 83 := by
      rintro rfl
      exact budget_zero_contra h29Q (by decide)
        (mem_Q_of_small hvP hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) hbudget
    by_cases hv13 : v = 13
    · subst v
      refine run_zero ((6 / 5 : ℚ) * (30 / 29) * B 463) ((8 / 7 : ℚ) * (14 / 13) * B 103)
        ((24 / 23 : ℚ) * B 1471) 29 ((30 / 29 : ℚ) * B 463) 13 ((14 / 13 : ℚ) * B 103)
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by intro p hp e; subst p; norm_num [B])
        (by intro p hp e; subst p; norm_num [B])
        (by decide) (by decide) (by decide)
        (by simp [B]; norm_num) (by simp [B]; norm_num)
        (fun p hp hdiv hleast _ => by
          have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
          subst p
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ w23 hw23P).trans
            (B_anti (by decide) (w23_ge_of_witness 29 h29Q (by decide) (by decide) hleast))) (by positivity)).trans ?_ <;> norm_num [B])
        (fun p hp _ hdiv _ _ => by
          have hp463 : 463 ≤ p := by
            by_cases hpR : p = R
            · omega
            · have hpQ : p ∈ Q := mem_Q_of_dvd_add_one hp hpR hdiv (by decide)
              have hnd3 : ¬ 3 ∣ p + 1 := fun hd3 =>
                budget_zero_contra h29Q (by decide) hpQ hd3 (by rintro rfl; exact absurd hdiv (by decide)) hbudget
              by_contra! hlt
              obtain ⟨k, hk⟩ := hdiv
              have hk_lt : k < 16 := by omega
              have chk : ∀ k : Fin 16, ¬ 3 ∣ 29 * k.val → (29 * k.val - 1).Prime → 29 * k.val - 1 ≠ 2 → False := by decide
              exact chk ⟨k, hk_lt⟩ (hk ▸ hnd3) (by rw [show 29 * k - 1 = p by omega]; exact (hP p hp).1) (by omega)
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ p hp).trans
            (B_anti (by decide) hp463)) (by positivity)).trans ?_ <;> norm_num [B])
        (fun p hp _ hdiv _ _ => by
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ p hp).trans
            (B_anti (by decide) (hw13_ge p hp hdiv))) (by positivity)).trans ?_ <;> norm_num [B])
        ⟨29, h29Q, by decide, 5, h5, by decide, by decide, by decide⟩
        (by norm_num [B])
    · have hv97 : 97 ≤ v := v_floor_97 (by simp [hv13, hv41, hv83])
      refine run_zero ((6 / 5 : ℚ) * B 29) ((8 / 7 : ℚ) * B 97) (B 23) 2 1 4 1
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (fun p hp e => absurd e (hP p hp).2)
        (fun p hp e => absurd (e ▸ (hP p hp).1) (by decide))
        (by decide) (by decide) (by decide)
        (by simp [W₀, B]; norm_num)
        (by
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ v hvP).trans
            (B_anti (by decide) hv97)) (by positivity)).trans ?_ <;> norm_num [B])
        (fun _ _ _ _ hne => absurd rfl hne)
        (fun _ _ h2 => absurd h2 (fun h => (hP 2 h).2 rfl))
        (fun _ _ h4 => absurd (hP 4 h4).1 (by decide))
        ⟨29, h29Q, by decide, 5, h5, by decide, by decide, by decide⟩
        (by norm_num [B])
  -- 2. u = 59
  by_cases h_u59 : u = 59
  · subst u
    have h59Q : 59 ∈ Q := mem_Q_of_small huP hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hv41 : v ≠ 41 := by
      rintro rfl
      exact budget_zero_contra h59Q (by decide)
        (mem_Q_of_small hvP hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) hbudget
    have hv83 : v ≠ 83 := by
      rintro rfl
      exact budget_zero_contra h59Q (by decide)
        (mem_Q_of_small hvP hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) hbudget
    by_cases hv13 : v = 13
    · subst v
      refine run_zero ((6 / 5 : ℚ) * (60 / 59) * B 463) ((8 / 7 : ℚ) * (14 / 13) * B 103)
        ((24 / 23 : ℚ) * B 1471) 59 ((60 / 59 : ℚ) * B 463) 13 ((14 / 13 : ℚ) * B 103)
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by intro p hp e; subst p; norm_num [B])
        (by intro p hp e; subst p; norm_num [B])
        (by decide) (by decide) (by decide)
        (by simp [B]; norm_num) (by simp [B]; norm_num)
        (fun p hp hdiv hleast _ => by
          have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
          subst p
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ w23 hw23P).trans
            (B_anti (by decide) (w23_ge_of_witness 59 h59Q (by decide) (by decide) hleast))) (by positivity)).trans ?_ <;> norm_num [B])
        (fun p hp _ hdiv _ _ => by
          have hp463 : 463 ≤ p := by
            by_cases hpR : p = R
            · omega
            · have hpQ : p ∈ Q := mem_Q_of_dvd_add_one hp hpR hdiv (by decide)
              have hnd3 : ¬ 3 ∣ p + 1 := fun hd3 =>
                budget_zero_contra h59Q (by decide) hpQ hd3 (by rintro rfl; exact absurd hdiv (by decide)) hbudget
              by_contra! hlt
              obtain ⟨k, hk⟩ := hdiv
              have hk_lt : k < 8 := by omega
              have chk : ∀ k : Fin 8, ¬ 3 ∣ 59 * k.val → (59 * k.val - 1).Prime → 59 * k.val - 1 ≠ 2 → False := by decide
              exact chk ⟨k, hk_lt⟩ (hk ▸ hnd3) (by rw [show 59 * k - 1 = p by omega]; exact (hP p hp).1) (by omega)
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ p hp).trans
            (B_anti (by decide) hp463)) (by positivity)).trans ?_ <;> norm_num [B])
        (fun p hp _ hdiv _ _ => by
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ p hp).trans
            (B_anti (by decide) (hw13_ge p hp hdiv))) (by positivity)).trans ?_ <;> norm_num [B])
        ⟨59, h59Q, by decide, 5, h5, by decide, by decide, by decide⟩
        (by norm_num [B])
    · have hv97 : 97 ≤ v := v_floor_97 (by simp [hv13, hv41, hv83])
      refine run_zero ((6 / 5 : ℚ) * B 59) ((8 / 7 : ℚ) * B 97) (B 23) 2 1 4 1
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (fun p hp e => absurd e (hP p hp).2)
        (fun p hp e => absurd (e ▸ (hP p hp).1) (by decide))
        (by decide) (by decide) (by decide)
        (by simp [W₀, B]; norm_num)
        (by
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ v hvP).trans
            (B_anti (by decide) hv97)) (by positivity)).trans ?_ <;> norm_num [B])
        (fun _ _ _ _ hne => absurd rfl hne)
        (fun _ _ h2 => absurd h2 (fun h => (hP 2 h).2 rfl))
        (fun _ _ h4 => absurd (hP 4 h4).1 (by decide))
        ⟨59, h59Q, by decide, 5, h5, by decide, by decide, by decide⟩
        (by norm_num [B])
  -- 3. v = 41
  by_cases h_v41 : v = 41
  · subst v
    have h41Q : 41 ∈ Q := mem_Q_of_small hvP hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    by_cases hu19 : u = 19
    · subst u
      refine run_zero ((6 / 5 : ℚ) * B 19) ((8 / 7 : ℚ) * (42 / 41) * B 163)
        ((24 / 23 : ℚ) * B 1471) 41 ((42 / 41 : ℚ) * B 163) 4 1
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by intro p hp e; subst p; norm_num [B])
        (fun p hp e => absurd (e ▸ (hP p hp).1) (by decide))
        (by decide) (by decide) (by decide)
        (by simp [W₀, B]; norm_num) (by simp [B]; norm_num)
        (fun p hp hdiv hleast _ => by
          have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
          subst p
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ w23 hw23P).trans
            (B_anti (by decide) (w23_ge_of_witness 41 h41Q (by decide) (by decide) hleast))) (by positivity)).trans ?_ <;> norm_num [B])
        (fun p hp _ hdiv _ _ => by
          have hp163 : 163 ≤ p := by
            by_cases hpR : p = R
            · omega
            · have hpQ : p ∈ Q := mem_Q_of_dvd_add_one hp hpR hdiv (by decide)
              have hnd3 : ¬ 3 ∣ p + 1 := fun hd3 =>
                budget_zero_contra h41Q (by decide) hpQ hd3 (by rintro rfl; exact absurd hdiv (by decide)) hbudget
              by_contra! hlt
              obtain ⟨k, hk⟩ := hdiv
              have hk_lt : k < 4 := by omega
              have chk : ∀ k : Fin 4, ¬ 3 ∣ 41 * k.val → (41 * k.val - 1).Prime → 41 * k.val - 1 ≠ 2 → False := by decide
              exact chk ⟨k, hk_lt⟩ (hk ▸ hnd3) (by rw [show 41 * k - 1 = p by omega]; exact (hP p hp).1) (by omega)
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ p hp).trans
            (B_anti (by decide) hp163)) (by positivity)).trans ?_ <;> norm_num [B])
        (fun _ _ h4 => absurd (hP 4 h4).1 (by decide))
        ⟨41, h41Q, by decide, 7, h7, by decide, by decide, by decide⟩
        (by norm_num [B])
    · have hu79 : 79 ≤ u := u_floor_79 (by simp [hu19, h_u29, h_u59])
      refine run_zero ((6 / 5 : ℚ) * B 79) ((8 / 7 : ℚ) * B 41) (B 23) 2 1 4 1
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (fun p hp e => absurd e (hP p hp).2)
        (fun p hp e => absurd (e ▸ (hP p hp).1) (by decide))
        (by decide) (by decide) (by decide)
        (by
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ u huP).trans
            (B_anti (by decide) hu79)) (by positivity)).trans ?_ <;> norm_num [B])
        (by simp [W₀, B]; norm_num)
        (fun _ _ _ _ hne => absurd rfl hne)
        (fun _ _ h2 => absurd h2 (fun h => (hP 2 h).2 rfl))
        (fun _ _ h4 => absurd (hP 4 h4).1 (by decide))
        ⟨41, h41Q, by decide, 7, h7, by decide, by decide, by decide⟩
        (by norm_num [B])
  -- 4. v = 83
  by_cases h_v83 : v = 83
  · subst v
    have h83Q : 83 ∈ Q := mem_Q_of_small hvP hR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    by_cases hu19 : u = 19
    · subst u
      refine run_zero ((6 / 5 : ℚ) * B 19) ((8 / 7 : ℚ) * (84 / 83) * B 331)
        ((24 / 23 : ℚ) * B 1471) 83 ((84 / 83 : ℚ) * B 331) 4 1
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by intro p hp e; subst p; norm_num [B])
        (fun p hp e => absurd (e ▸ (hP p hp).1) (by decide))
        (by decide) (by decide) (by decide)
        (by simp [W₀, B]; norm_num) (by simp [B]; norm_num)
        (fun p hp hdiv hleast _ => by
          have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
          subst p
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ w23 hw23P).trans
            (B_anti (by decide) (w23_ge_of_witness 83 h83Q (by decide) (by decide) hleast))) (by positivity)).trans ?_ <;> norm_num [B])
        (fun p hp _ hdiv _ _ => by
          have hp331 : 331 ≤ p := by
            by_cases hpR : p = R
            · omega
            · have hpQ : p ∈ Q := mem_Q_of_dvd_add_one hp hpR hdiv (by decide)
              have hnd3 : ¬ 3 ∣ p + 1 := fun hd3 =>
                budget_zero_contra h83Q (by decide) hpQ hd3 (by rintro rfl; exact absurd hdiv (by decide)) hbudget
              by_contra! hlt
              obtain ⟨k, hk⟩ := hdiv
              have hk_lt : k < 4 := by omega
              have chk : ∀ k : Fin 4, ¬ 3 ∣ 83 * k.val → (83 * k.val - 1).Prime → 83 * k.val - 1 ≠ 2 → False := by decide
              exact chk ⟨k, hk_lt⟩ (hk ▸ hnd3) (by rw [show 83 * k - 1 = p by omega]; exact (hP p hp).1) (by omega)
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ p hp).trans
            (B_anti (by decide) hp331)) (by positivity)).trans ?_ <;> norm_num [B])
        (fun _ _ h4 => absurd (hP 4 h4).1 (by decide))
        ⟨83, h83Q, by decide, 7, h7, by decide, by decide, by decide⟩
        (by norm_num [B])
    · have hu79 : 79 ≤ u := u_floor_79 (by simp [hu19, h_u29, h_u59])
      refine run_zero ((6 / 5 : ℚ) * B 79) ((8 / 7 : ℚ) * B 83) (B 23) 2 1 4 1
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (fun p hp e => absurd e (hP p hp).2)
        (fun p hp e => absurd (e ▸ (hP p hp).1) (by decide))
        (by decide) (by decide) (by decide)
        (by
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ u huP).trans
            (B_anti (by decide) hu79)) (by positivity)).trans ?_ <;> norm_num [B])
        (by simp [W₀, B]; norm_num)
        (fun _ _ _ _ hne => absurd rfl hne)
        (fun _ _ h2 => absurd h2 (fun h => (hP 2 h).2 rfl))
        (fun _ _ h4 => absurd (hP 4 h4).1 (by decide))
        ⟨83, h83Q, by decide, 7, h7, by decide, by decide, by decide⟩
        (by norm_num [B])
  have hn29 : 29 ∉ P := fun h => h_u29 (uniq5 29 h (by decide)).symm
  have hn59 : 59 ∉ P := fun h => h_u59 (uniq5 59 h (by decide)).symm
  have hn41 : 41 ∉ P := fun h => h_v41 (uniq7 41 h (by decide)).symm
  have hn83 : 83 ∉ P := fun h => h_v83 (uniq7 83 h (by decide)).symm
  have w23_split : ∀ (_ : 3 ∣ w23 + 1), w23 ≠ R → w23 ∈ Q :=
    fun _ hwR => mem_Q_of_dvd_add_one hw23P hwR hw23 (by decide)
  have w23_else_ge : ¬ (w23 ≠ R ∧ 3 ∣ w23 + 1) →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ w23 + 1 → 23 ≤ c') →
      1471 ≤ w23 := by
    intro hnot hleast
    by_cases hwR : w23 = R
    · omega
    · exact hw23_no3_ge (fun hd3 => hnot ⟨hwR, hd3⟩) hleast
  -- 5. u = 79
  by_cases h_u79 : u = 79
  · subst u
    by_cases hv13 : v = 13
    · subst v
      by_cases hw_yes : w23 ≠ R ∧ 3 ∣ w23 + 1
      · refine run_zero ((6 / 5 : ℚ) * (80 / 79) * B 157) ((8 / 7 : ℚ) * (14 / 13) * B 103)
          ((24 / 23 : ℚ) * B 137) 79 ((80 / 79 : ℚ) * B 157) 13 ((14 / 13 : ℚ) * B 103)
          (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
          (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
          (by intro p hp e; subst p; norm_num [B])
          (by intro p hp e; subst p; norm_num [B])
          (by decide) (by decide) (by decide)
          (by simp [B]; norm_num) (by simp [B]; norm_num)
          (fun p hp hdiv _ _ => by
            have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
            subst p
            refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ w23 hw23P).trans
              (B_anti (by decide) (hw23_ge_137 hw_yes.2))) (by positivity)).trans ?_ <;> norm_num [B])
          (fun p hp _ hdiv _ _ => by
            refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ p hp).trans
              (B_anti (by decide) (hw79_ge p hp hdiv))) (by positivity)).trans ?_ <;> norm_num [B])
          (fun p hp _ hdiv _ _ => by
            refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ p hp).trans
              (B_anti (by decide) (hw13_ge p hp hdiv))) (by positivity)).trans ?_ <;> norm_num [B])
          ⟨w23, w23_split hw_yes.2 hw_yes.1, hw_yes.2, 23, h23, by decide, by decide, hw23⟩
          (by norm_num [B])
      · refine run_one ((6 / 5 : ℚ) * (80 / 79) * B 157) ((8 / 7 : ℚ) * (14 / 13) * B 103)
          ((24 / 23 : ℚ) * B 1471) 13 ((14 / 13 : ℚ) * B 103)
          (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
          (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
          (by intro p hp e; subst p; norm_num [B])
          (by decide) hn29 hn41 hn59 hn83
          (by simp [W₀, B]; norm_num) (by simp [B]; norm_num)
          (fun p hp hdiv hleast => by
            have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
            subst p
            refine (mul_le_mul_of_nonneg_left ((leB1 _ _ _ _ _ ?_ ?_ ?_ ?_ w23 hw23P).trans
              (B_anti (by decide) (w23_else_ge hw_yes hleast))) (by positivity)).trans ?_ <;> norm_num [B])
          (fun p hp _ hdiv _ _ => by
            refine (mul_le_mul_of_nonneg_left ((leB1 _ _ _ _ _ ?_ ?_ ?_ ?_ p hp).trans
              (B_anti (by decide) (hw13_ge p hp hdiv))) (by positivity)).trans ?_ <;> norm_num [B])
          (by norm_num [B])
    · have hv97 : 97 ≤ v := v_floor_97 (by simp [hv13, h_v41, h_v83])
      by_cases hw_yes : w23 ≠ R ∧ 3 ∣ w23 + 1
      · refine run_zero ((6 / 5 : ℚ) * B 79) ((8 / 7 : ℚ) * B 97) ((24 / 23 : ℚ) * B 137) 2 1 4 1
          (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
          (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
          (fun p hp e => absurd e (hP p hp).2)
          (fun p hp e => absurd (e ▸ (hP p hp).1) (by decide))
          (by decide) (by decide) (by decide)
          (by simp [W₀, B]; norm_num)
          (by
            refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ v hvP).trans
              (B_anti (by decide) hv97)) (by positivity)).trans ?_ <;> norm_num [B])
          (fun p hp hdiv _ _ => by
            have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
            subst p
            refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ w23 hw23P).trans
              (B_anti (by decide) (hw23_ge_137 hw_yes.2))) (by positivity)).trans ?_ <;> norm_num [B])
          (fun _ _ h2 => absurd h2 (fun h => (hP 2 h).2 rfl))
          (fun _ _ h4 => absurd (hP 4 h4).1 (by decide))
          ⟨w23, w23_split hw_yes.2 hw_yes.1, hw_yes.2, 23, h23, by decide, by decide, hw23⟩
          (by norm_num [B])
      · refine run_one ((6 / 5 : ℚ) * B 79) ((8 / 7 : ℚ) * B 97) ((24 / 23 : ℚ) * B 1471) 2 1
          (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
          (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
          (fun p hp e => absurd e (hP p hp).2)
          (by decide) hn29 hn41 hn59 hn83
          (by simp [W₀, B]; norm_num)
          (by
            refine (mul_le_mul_of_nonneg_left ((leB1 _ _ _ _ _ ?_ ?_ ?_ ?_ v hvP).trans
              (B_anti (by decide) hv97)) (by positivity)).trans ?_ <;> norm_num [B])
          (fun p hp hdiv hleast => by
            have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
            subst p
            refine (mul_le_mul_of_nonneg_left ((leB1 _ _ _ _ _ ?_ ?_ ?_ ?_ w23 hw23P).trans
              (B_anti (by decide) (w23_else_ge hw_yes hleast))) (by positivity)).trans ?_ <;> norm_num [B])
          (fun _ _ h2 => absurd h2 (fun h => (hP 2 h).2 rfl))
          (by norm_num [B])
  -- 6. u = 19 (so v ≠ 13, hence 97 ≤ v)
  by_cases h_u19 : u = 19
  · subst u
    have hv13 : v ≠ 13 := fun e => hnot_19_13 ⟨rfl, e⟩
    have hv97 : 97 ≤ v := v_floor_97 (by simp [hv13, h_v41, h_v83])
    by_cases hw_yes : w23 ≠ R ∧ 3 ∣ w23 + 1
    · refine run_zero ((6 / 5 : ℚ) * B 19) ((8 / 7 : ℚ) * B 97) ((24 / 23 : ℚ) * B 137) 2 1 4 1
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (fun p hp e => absurd e (hP p hp).2)
        (fun p hp e => absurd (e ▸ (hP p hp).1) (by decide))
        (by decide) (by decide) (by decide)
        (by simp [W₀, B]; norm_num)
        (by
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ v hvP).trans
            (B_anti (by decide) hv97)) (by positivity)).trans ?_ <;> norm_num [B])
        (fun p hp hdiv _ _ => by
          have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
          subst p
          refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ w23 hw23P).trans
            (B_anti (by decide) (hw23_ge_137 hw_yes.2))) (by positivity)).trans ?_ <;> norm_num [B])
        (fun _ _ h2 => absurd h2 (fun h => (hP 2 h).2 rfl))
        (fun _ _ h4 => absurd (hP 4 h4).1 (by decide))
        ⟨w23, w23_split hw_yes.2 hw_yes.1, hw_yes.2, 23, h23, by decide, by decide, hw23⟩
        (by norm_num [B])
    · refine run_one ((6 / 5 : ℚ) * B 19) ((8 / 7 : ℚ) * B 97) ((24 / 23 : ℚ) * B 1471) 2 1
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
        (fun p hp e => absurd e (hP p hp).2)
        (by decide) hn29 hn41 hn59 hn83
        (by simp [W₀, B]; norm_num)
        (by
          refine (mul_le_mul_of_nonneg_left ((leB1 _ _ _ _ _ ?_ ?_ ?_ ?_ v hvP).trans
            (B_anti (by decide) hv97)) (by positivity)).trans ?_ <;> norm_num [B])
        (fun p hp hdiv hleast => by
          have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
          subst p
          refine (mul_le_mul_of_nonneg_left ((leB1 _ _ _ _ _ ?_ ?_ ?_ ?_ w23 hw23P).trans
            (B_anti (by decide) (w23_else_ge hw_yes hleast))) (by positivity)).trans ?_ <;> norm_num [B])
        (fun _ _ h2 => absurd h2 (fun h => (hP 2 h).2 rfl))
        (by norm_num [B])
  -- 7. Remaining case: v = 13 and 97 ≤ u
  have hv13 : v = 13 := by
    rcases huv_cases with hu_mem | hv_mem
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with h | h | h | h | h
      · exact False.elim (h_u19 h)
      · exact False.elim (h_u29 h)
      · exact False.elim (h_u59 h)
      · exact False.elim (h_u79 h)
      · exact False.elim (hu89 h)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
      rcases hv_mem with h | h | h
      · exact h
      · exact False.elim (h_v41 h)
      · exact False.elim (h_v83 h)
  subst v
  have hu97 : 97 ≤ u := u_floor_97 (by simp [h_u19, h_u29, h_u59, h_u79])
  by_cases hw_yes : w23 ≠ R ∧ 3 ∣ w23 + 1
  · refine run_zero ((6 / 5 : ℚ) * B 97) ((8 / 7 : ℚ) * (14 / 13) * B 103)
      ((24 / 23 : ℚ) * B 137) 13 ((14 / 13 : ℚ) * B 103) 4 1
      (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
      (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
      (by intro p hp e; subst p; norm_num [B])
      (fun p hp e => absurd (e ▸ (hP p hp).1) (by decide))
      (by decide) (by decide) (by decide)
      (by
        refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ u huP).trans
          (B_anti (by decide) hu97)) (by positivity)).trans ?_ <;> norm_num [B])
      (by simp [B]; norm_num)
      (fun p hp hdiv _ _ => by
        have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
        subst p
        refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ w23 hw23P).trans
          (B_anti (by decide) (hw23_ge_137 hw_yes.2))) (by positivity)).trans ?_ <;> norm_num [B])
      (fun p hp _ hdiv _ _ => by
        refine (mul_le_mul_of_nonneg_left ((leB _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ p hp).trans
          (B_anti (by decide) (hw13_ge p hp hdiv))) (by positivity)).trans ?_ <;> norm_num [B])
      (fun _ _ h4 => absurd (hP 4 h4).1 (by decide))
      ⟨w23, w23_split hw_yes.2 hw_yes.1, hw_yes.2, 23, h23, by decide, by decide, hw23⟩
      (by norm_num [B])
  · refine run_one ((6 / 5 : ℚ) * B 97) ((8 / 7 : ℚ) * (14 / 13) * B 103)
      ((24 / 23 : ℚ) * B 1471) 13 ((14 / 13 : ℚ) * B 103)
      (by norm_num [B]) (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
      (by norm_num [B]) (by norm_num [B]) (by norm_num [B])
      (by intro p hp e; subst p; norm_num [B])
      (by decide) hn29 hn41 hn59 hn83
      (by
        refine (mul_le_mul_of_nonneg_left ((leB1 _ _ _ _ _ ?_ ?_ ?_ ?_ u huP).trans
          (B_anti (by decide) hu97)) (by positivity)).trans ?_ <;> norm_num [B])
      (by simp [B]; norm_num)
      (fun p hp hdiv hleast => by
        have hpw := S3 23 (by decide) (by decide) (by decide) p hp w23 hw23P hdiv hw23
        subst p
        refine (mul_le_mul_of_nonneg_left ((leB1 _ _ _ _ _ ?_ ?_ ?_ ?_ w23 hw23P).trans
          (B_anti (by decide) (w23_else_ge hw_yes hleast))) (by positivity)).trans ?_ <;> norm_num [B])
      (fun p hp _ hdiv _ _ => by
        refine (mul_le_mul_of_nonneg_left ((leB1 _ _ _ _ _ ?_ ?_ ?_ ?_ p hp).trans
          (B_anti (by decide) (hw13_ge p hp hdiv))) (by positivity)).trans ?_ <;> norm_num [B])
      (by norm_num [B])

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n R u v hall hsup hn17 h23 huv_cases hbudget
  have hall' := hall
  obtain ⟨hn, hiff, he, h33, h117, hn367, hknown, hsat, hRP, hRmod, hRge, hRseed⟩ := hall
  obtain ⟨huP, hvP, -, h5u, h7v⟩ := hsup
  by_cases huv19_13 : u = 19 ∧ v = 13
  · obtain ⟨rfl, rfl⟩ := huv19_13
    have n0 : n ≠ 0 := hn.2.ne'
    have h19 : 19 ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huP))
    have h13 : 13 ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvP))
    by_cases h37 : 37 ∣ n
    · exact (hA1 n R hall' hn17 h23 h19 h13 h37 hbudget).trans (le_max_left A1 A2)
    · exact (hA2 n R hall' hn17 h23 h19 h13 h37 hbudget).trans (le_max_right A1 A2)
  · exfalso
    have n0 : n ≠ 0 := hn.2.ne'
    have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
      intro r hr' hr2 hr3
      have pr := Nat.prime_of_mem_primeFactors hr'
      have pos := pr.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors hr')
      apply eq_one_of_pos_not_ge_two pos
      exact fun h => hr3 ((hiff r).mp ⟨pr, hr2, (pr.pow_dvd_iff_le_factorization n0).mpr h⟩)
    have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by rw [he]; decide), n0⟩
    obtain ⟨hp, E⟩ := kernel_balance_one hn h3pf (by decide) simple
    rw [he, Nat.factorization_def n Nat.prime_two] at E
    let P := (n.primeFactors.erase 2).erase 3
    have heq : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P := by
      ext x; simp [P, Finset.mem_erase, and_comm]
    rw [heq] at hp E
    have hm_ne0 : padicValNat 2 n ≠ 0 := by
      intro hz
      rw [hz, pow_zero] at hRseed
      have := Nat.le_of_dvd (by decide) hRseed
      omega
    have hm33_le : 2 ^ 33 ≤ padicValNat 2 n := Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne0) h33
    have hm : 20 ≤ padicValNat 2 n := by omega
    have hR1000000 : 1000000 ≤ R := by omega
    have mem (p : ℕ) (hpp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : p ∈ P ↔ p ∣ n := by
      simp [P, Finset.mem_erase, h2, h3, Nat.mem_primeFactors, hpp, n0]
    have h3not : 3 ∉ P := Finset.notMem_erase 3 _
    have h5 : 5 ∈ P := (mem 5 (by decide) (by decide) (by decide)).mpr (hknown 5 (by decide))
    have h7 : 7 ∈ P := (mem 7 (by decide) (by decide) (by decide)).mpr (hknown 7 (by decide))
    have h11 : 11 ∈ P := (mem 11 (by decide) (by decide) (by decide)).mpr (hknown 11 (by decide))
    have h23P : 23 ∈ P := (mem 23 (by decide) (by decide) (by decide)).mpr h23
    have h31 : 31 ∈ P := (mem 31 (by decide) (by decide) (by decide)).mpr (hknown 31 (by decide))
    have h43 : 43 ∈ P := (mem 43 (by decide) (by decide) (by decide)).mpr (hknown 43 (by decide))
    have h61 : 61 ∈ P := (mem 61 (by decide) (by decide) (by decide)).mpr (hknown 61 (by decide))
    have h5503 : 5503 ∈ P := (mem 5503 (by norm_num) (by decide) (by decide)).mpr (hknown 5503 (by decide))
    have hn17P : 17 ∉ P := fun h => hn17 ((mem 17 (by decide) (by decide) (by decide)).mp h)
    have hn367P : 367 ∉ P := fun h => hn367 ((mem 367 (by norm_num) (by decide) (by decide)).mp h)
    exact kill_branch hp hm h33 hR1000000 h3not h5 h7 h11 h23P h31 h43 h61 h5503 hRP
      hn17P hn367P hsat E hbudget huP hvP h5u h7v huv_cases huv19_13

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1_H2_R1