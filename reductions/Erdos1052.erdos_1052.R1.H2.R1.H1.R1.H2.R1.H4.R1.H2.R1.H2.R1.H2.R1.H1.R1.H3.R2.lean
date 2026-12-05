import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3
-- Credit: @Nutcasey


/-!
The two even-exponent components supply none of the primes above 11 whose
successor is supported on 2 and 11. For a successor with exactly one factor
of 2, quadratic reciprocity at 11 excludes both components. Every such
prime therefore has a larger simple supplier outside the smooth set.
Split the remaining counts according to whether the successor contains 11.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2

open scoped BigOperators

private theorem twoVal_one {a : ℕ} (ha : a % 4 = 2) : padicValNat 2 a = 1 := by
  have ha0 : a ≠ 0 := by omega
  have hlo := (padicValNat_dvd_iff_le ha0).mp (show 2 ^ 1 ∣ a by omega)
  have hhi : ¬ 2 ≤ padicValNat 2 a := fun h =>
    (show ¬ 2 ^ 2 ∣ a by omega) ((padicValNat_dvd_iff_le ha0).mpr h)
  omega

private theorem neg_one_exp_val_not_lt {q m k : ℕ} [Fact q.Prime] (x : ZMod q)
    (hneg : (-1 : ZMod q) ≠ 1) (hm0 : m ≠ 0) (hk0 : k ≠ 0)
    (hm : x ^ m = -1) (hk : x ^ k = -1) :
    ¬ padicValNat 2 m < padicValNat 2 k := by
  intro hlt
  let s := padicValNat 2 m
  obtain ⟨u, hu⟩ : 2 ^ s ∣ m := pow_padicValNat_dvd
  obtain ⟨v, hv⟩ : 2 ^ (s + 1) ∣ k := (padicValNat_dvd_iff_le hk0).mpr hlt
  have hodd : Odd u := by
    rw [← Nat.not_even_iff_odd]
    intro he
    obtain ⟨w, hw⟩ := even_iff_two_dvd.mp he
    have hdvd : 2 ^ (s + 1) ∣ m := ⟨w, by rw [hu, hw, pow_succ]; ac_rfl⟩
    have hbad := (padicValNat_dvd_iff_le hm0).mp hdvd
    exact (Nat.not_succ_le_self s) hbad
  have heq : m * (2 * v) = k * u := by
    rw [hu, hv, pow_succ]
    ac_rfl
  have heven : Even (2 * v) := even_iff_two_dvd.mpr (dvd_mul_right 2 v)
  have hleft : x ^ (m * (2 * v)) = 1 := by rw [pow_mul, hm, heven.neg_one_pow]
  have hright : x ^ (k * u) = -1 := by rw [pow_mul, hk, hodd.neg_one_pow]
  rw [heq, hright] at hleft
  exact hneg hleft

private theorem eq_neg_one_of_dvd {q b a : ℕ} (h : q ∣ 1 + b ^ a) :
    (b : ZMod q) ^ a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr h
  push_cast at hz
  linear_combination hz

private theorem not_dvd_even_source {q b a : ℕ} (hq : q.Prime)
    (hmod : q % 4 = 3) (ha : Even a) : ¬ q ∣ 1 + b ^ a := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, rfl⟩ := ha
  intro h
  have hz := eq_neg_one_of_dvd h
  rw [pow_add] at hz
  exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨(b : ZMod q) ^ t, hz.symm⟩ hmod

private theorem one_two_power_source {q j a e : ℕ} (hq : q.Prime) (hq11 : 11 < q)
    (hshape : q + 1 = 2 * 11 ^ j) (ha : a % 4 = 2) (he : e % 4 = 2) :
    (¬ q ∣ 1 + 2 ^ a) ∧ (¬ q ∣ 1 + 11 ^ e) := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hj0 : j ≠ 0 := by
    intro hj
    simp [hj] at hshape
    omega
  have hjEven : Even j := by
    by_contra hj
    have ho := Nat.not_even_iff_odd.mp hj
    have hc := congrArg (fun n : ℕ => (n : ZMod 3)) hshape
    push_cast at hc
    rw [show (11 : ZMod 3) = -1 by decide, ho.neg_one_pow,
      show (2 : ZMod 3) * (-1) = 1 by decide] at hc
    have hq3 : (q : ZMod 3) = 0 := add_right_cancel (hc.trans (zero_add 1).symm)
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hq3
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
    omega
  have hpowOdd : (11 ^ j : ℕ) % 2 = 1 :=
    Nat.odd_iff.mp ((by decide : Odd (11 : ℕ)).pow)
  have hqmod : q % 4 = 1 := by omega
  have hqInt : (q : ℤ) + 1 = 2 * 11 ^ j := by exact_mod_cast hshape
  have hqmod11 : (q : ℤ) % 11 = 10 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [pow_succ] at hqInt
    omega
  have hleg : legendreSym q 11 = -1 := by
    change legendreSym q (↑(11 : ℕ)) = -1
    rw [← legendreSym.quadratic_reciprocity_one_mod_four hqmod (by decide : 11 ≠ 2),
      legendreSym.mod 11 q]
    change legendreSym 11 ((q : ℤ) % 11) = -1
    rw [hqmod11]
    exact (show @legendreSym 11 ⟨by decide⟩ 10 = -1 by decide)
  have hauto : (11 : ZMod q) ^ (q / 2) = -1 := by
    have hz := legendreSym.eq_pow q 11
    rw [hleg] at hz
    push_cast at hz
    exact hz.symm
  have hb : q / 2 = 11 ^ j - 1 := by omega
  have hb0 : q / 2 ≠ 0 := by omega
  have hlow := padicValNat.pow_two_sub_one_ge (x := 11) (by decide) (by decide) hj0 hjEven
  rw [← hb] at hlow
  have hneg : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination -h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h2)
    have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    omega
  constructor
  · intro hd
    have h2 : (2 : ZMod q) ^ a = -1 := eq_neg_one_of_dvd hd
    have hmodShape := congrArg (fun n : ℕ => (n : ZMod q)) hshape
    push_cast at hmodShape
    rw [ZMod.natCast_self, zero_add] at hmodShape
    have hm : (11 : ZMod q) ^ (j * a) = -1 := by
      have hp := congrArg (fun x : ZMod q => x ^ a) hmodShape
      rw [mul_pow, ← pow_mul, h2, one_pow] at hp
      linear_combination hp
    have ha0 : a ≠ 0 := by omega
    have hval : padicValNat 2 (j * a) < padicValNat 2 (q / 2) := by
      rw [padicValNat.mul hj0 ha0, twoVal_one ha]
      omega
    exact neg_one_exp_val_not_lt 11 hneg (mul_ne_zero hj0 ha0) hb0 hm hauto hval
  · intro hd
    have he0 : e ≠ 0 := by omega
    have hval : padicValNat 2 e < padicValNat 2 (q / 2) := by
      rw [twoVal_one he]
      omega
    exact neg_one_exp_val_not_lt 11 hneg he0 hb0 (eq_neg_one_of_dvd hd) hauto hval

private theorem neither_root {q i j a e : ℕ} (hq : q.Prime) (hq11 : 11 < q)
    (hshape : q + 1 = 2 ^ i * 11 ^ j) (ha : a % 4 = 2) (he : e % 4 = 2) :
    (¬ q ∣ 1 + 2 ^ a) ∧ (¬ q ∣ 1 + 11 ^ e) := by
  have hq2 : q ≠ 2 := by omega
  have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hoddfactor : (11 ^ j : ℕ) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (11 : ℕ)).pow)
  have hi0 : i ≠ 0 := by
    intro h
    simp only [h, pow_zero, one_mul] at hshape
    omega
  by_cases hi1 : i = 1
  · apply one_two_power_source (j := j) hq hq11 _ ha he
    simpa only [hi1, pow_one] using hshape
  · have hi2 : 2 ≤ i := by omega
    have hd4 : 4 ∣ q + 1 := by
      rw [hshape]
      exact (pow_dvd_pow 2 hi2).trans (dvd_mul_right _ _)
    have hmod : q % 4 = 3 := by
      have := Nat.mod_eq_zero_of_dvd hd4
      omega
    exact ⟨not_dvd_even_source hq hmod (even_iff_two_dvd.mpr (by omega)),
      not_dvd_even_source hq hmod (even_iff_two_dvd.mpr (by omega))⟩

private theorem smooth_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (ha : padicValNat 2 n % 4 = 2) (he : n.factorization 11 % 4 = 2) :
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    let S := P.filter fun q => 1 + q = 2 ^ padicValNat 2 (1 + q) * 11 ^ padicValNat 11 (1 + q)
    ∀ q ∈ S, ∃ r ∈ P, r ∉ S ∧ q < r ∧ q ∣ r + 1 := by
  dsimp only
  intro q hqS
  obtain ⟨hqP, hshape⟩ := Finset.mem_filter.mp hqS
  obtain ⟨hqmem, hq11, _⟩ := Finset.mem_filter.mp hqP
  have hq := Nat.prime_of_mem_primeFactors hqmem
  have hq2 : q ≠ 2 := by omega
  have hqne11 : q ≠ 11 := by omega
  have hroots := neither_root hq hq11 (by simpa only [Nat.add_comm q 1] using hshape) ha he
  have hprod : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors hqmem).mul_left 2
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hprod
  have hr2 : r ≠ 2 := by
    intro eq
    subst r
    rw [Nat.factorization_def n Nat.prime_two] at hqr
    exact hroots.1 hqr
  have hr11 : r ≠ 11 := by
    intro eq
    subst r
    exact hroots.2 hqr
  have hre := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated
    hn.2.ne' hUnique).2 r hr hr2 hr11
  have hdiv : q ∣ r + 1 := by simpa only [hre, pow_one, Nat.add_comm] using hqr
  have hrPrime := Nat.prime_of_mem_primeFactors hr
  have hrEven : 2 ∣ r + 1 := even_iff_two_dvd.mp ((hrPrime.odd_of_ne_two hr2).add_odd odd_one)
  have hle := Nat.le_of_dvd (Nat.succ_pos r)
    (Nat.Prime.dvd_mul_of_dvd_ne hq2 hq Nat.prime_two hdiv hrEven)
  have hlt : q < r := by omega
  have hrP : r ∈ (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1) :=
    Finset.mem_filter.mpr ⟨hr, hq11.trans hlt, hre⟩
  refine ⟨r, hrP, ?_, hlt, hdiv⟩
  intro hrS
  have hrshape := (Finset.mem_filter.mp hrS).2
  rw [Nat.add_comm r 1, hrshape] at hdiv
  rcases hq.dvd_mul.mp hdiv with hd | hd
  · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
  · exact hqne11 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd))

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    let S := P.filter fun q => 1 + q = 2 ^ padicValNat 2 (1+q) * 11 ^ padicValNat 11 (1+q)
    (∀ q ∈ S, ∃ r ∈ P, r ∉ S ∧ q < r ∧ q ∣ r + 1) →
    (S.filter fun q => ¬ 11 ∣ q + 1).card ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    let S := P.filter fun q => 1 + q = 2 ^ padicValNat 2 (1+q) * 11 ^ padicValNat 11 (1+q)
    (∀ q ∈ S, ∃ r ∈ P, r ∉ S ∧ q < r ∧ q ∣ r + 1) →
    (S.filter fun q => 11 ∣ q + 1).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, ?_⟩
  intro n hn hUnique he6 he ha ha20 ha28 h7 h13 hexcluded
  let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
  let S := P.filter fun q => 1 + q = 2 ^ padicValNat 2 (1 + q) * 11 ^ padicValNat 11 (1 + q)
  change S.card ≤ A + B
  have hsupply := smooth_supplier hn hUnique ha he
  have hno : (S.filter fun q => ¬ 11 ∣ q + 1).card ≤ A :=
    hA n hn hUnique he6 he ha ha20 ha28 h7 h13 hexcluded hsupply
  have hyes : (S.filter fun q => 11 ∣ q + 1).card ≤ B :=
    hB n hn hUnique he6 he ha ha20 ha28 h7 h13 hexcluded hsupply
  have hcard := Finset.card_filter_add_card_filter_not (s := S) (p := fun q => 11 ∣ q + 1)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2
