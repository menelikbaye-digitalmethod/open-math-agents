import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1
import Mathlib

/-!
# Valuation Boost to 20, Residue Exclusions, {13, 43, 61} Suppliers, and 17-Divisibility Split

In `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R2.H1.R1.H2` (unique repeated odd
prime `17` with `32768 ∣ e`, `a % 8 = 4`, `¬ 5 ∣ n`, `{3, 7, 11, 13, 31, 43, 61} ⊆ n.primeFactors`):
- The eight factors `1 + p` for `p ∈ {3, 7, 11, 13, 31, 43, 61}` together with `1 + 17 ^ e`
  contribute at least `2 ^ 17` to `2 * n`, forcing `16 ≤ a` and hence `20 ≤ a` (since `a % 8 = 4`).
- Since `11, 13, 43, 61` supply the sole copies of `3, 7, 11, 31` respectively and `¬ 5 ∣ n`,
  every other simple odd prime `p ∣ n` satisfies `p % 3 = 1`, `p % 5 ≠ 4`, `p % 7 ≠ 6`,
  `p % 11 ≠ 10`, and `p % 31 ≠ 30`.
- Since `4 ∣ a` prevents `13, 43, 61` from dividing `1 + 2 ^ a` and `p % 196608 = 1` prevents
  them from dividing `1 + 17 ^ e`, each `q ∈ {13, 43, 61}` has a simple supplier `p ∣ n`
  with `q ∣ p + 1`.
- We split on `17 ∣ padicValNat 2 n` (`H1`) versus `¬ 17 ∣ padicValNat 2 n` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul sum_udiv_of_isUnitaryPerfect)

private lemma simple_fac_eq_one {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n)
    (hnsq : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpn
  have h2 : ¬ 2 ≤ n.factorization p := fun hle =>
    hnsq ((hp.pow_dvd_iff_le_factorization hn0).mpr hle)
  omega

private lemma not_dvd_one_add_two_pow_of_odd_ord {a q d m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : d ∣ a) (hm : Odd m) (hord : (2 : ZMod q) ^ (d * m) = 1) :
    ¬ q ∣ 1 + 2 ^ a := by
  intro hqd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, hk⟩ := hd
  have hz : ((1 + 2 ^ a : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
  push_cast at hz
  have h2a : (2 : ZMod q) ^ a = -1 := by linear_combination hz
  have hpow1 : ((2 : ZMod q) ^ a) ^ m = 1 := by
    rw [hk, ← pow_mul, show d * k * m = d * m * k by ring, pow_mul, hord, one_pow]
  rw [h2a, hm.neg_one_pow] at hpow1
  have h2z : ((2 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination -hpow1
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h2z))

private lemma not_dvd_13_43_61_of_dvd4 {a q : ℕ} (h4 : 4 ∣ a)
    (hq : q = 13 ∨ q = 43 ∨ q = 61) : ¬ q ∣ 1 + 2 ^ a := by
  rcases hq with rfl | rfl | rfl
  · exact not_dvd_one_add_two_pow_of_odd_ord (d := 4) (m := 3) (by norm_num) (by norm_num)
      h4 ⟨1, rfl⟩ (by decide)
  · have h2 : 2 ∣ a := (by norm_num : 2 ∣ 4).trans h4
    exact not_dvd_one_add_two_pow_of_odd_ord (d := 2) (m := 7) (by norm_num) (by norm_num)
      h2 ⟨3, rfl⟩ (by decide)
  · exact not_dvd_one_add_two_pow_of_odd_ord (d := 4) (m := 15) (by norm_num) (by norm_num)
      h4 ⟨7, rfl⟩ (by decide)

private lemma dvd_two_one_add_pow_17 (e : ℕ) : 2 ∣ 1 + 17 ^ e := by
  obtain ⟨k, hk⟩ := (by decide : Odd 17).pow (n := e)
  exact ⟨k + 1, by omega⟩

private lemma ge20_of_ge17_mod8 {a : ℕ} (h17 : 17 ≤ 1 + a) (h8 : a % 8 = 4) : 20 ≤ a := by
  omega

private lemma dvd4_of_mod8_eq4 {a : ℕ} (h8 : a % 8 = 4) : 4 ∣ a := by
  omega

private lemma dvd_one_add_of_mod {m p : ℕ} (hm : 1 ≤ m) (h : p % m = m - 1) : m ∣ 1 + p ^ 1 := by
  have hdiv := Nat.div_add_mod p m
  rw [h] at hdiv
  refine ⟨p / m + 1, ?_⟩
  rw [pow_one]
  have hm1 : 1 + (m - 1) = m := by omega
  nlinarith

private lemma mod3_eq1_of_ne0_ne2 {p : ℕ} (h0 : p % 3 ≠ 0) (h2 : p % 3 ≠ 2) : p % 3 = 1 := by
  omega

private lemma two_mul_ne_zero {n : ℕ} (hn0 : n ≠ 0) : 2 * n ≠ 0 := by
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    4 ∣ n.factorization 17 → padicValNat 2 n % 8 = 4 → 20 ≤ padicValNat 2 n → ¬ 5 ∣ n →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ), p ∣ n) →
    32768 ∣ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ n.factorization 17 → p % 196608 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 7, 11, 13, 17, 31, 43, 61} : Finset ℕ) →
      p % 3 = 1 ∧ p % 5 ≠ 4 ∧ p % 7 ≠ 6 ∧ p % 11 ≠ 10 ∧ p % 31 ≠ 30) →
    (∀ q ∈ ({13, 43, 61} : Finset ℕ), ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 17 ∧ q ∣ p + 1) →
    17 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    4 ∣ n.factorization 17 → padicValNat 2 n % 8 = 4 → 20 ≤ padicValNat 2 n → ¬ 5 ∣ n →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ), p ∣ n) →
    32768 ∣ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ n.factorization 17 → p % 196608 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 7, 11, 13, 17, 31, 43, 61} : Finset ℕ) →
      p % 3 = 1 ∧ p % 5 ≠ 4 ∧ p % 7 ≠ 6 ∧ p % 11 ≠ 10 ∧ p % 31 ≠ 30) →
    (∀ q ∈ ({13, 43, 61} : Finset ℕ), ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 17 ∧ q ∣ p + 1) →
    ¬ 17 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n hn h17 he4 ha8 hn5 hset he32k h196 => ?_⟩
  have hn0 : n ≠ 0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hsimple : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → n.factorization p = 1 :=
    fun p hp hp2 hp17 hpn =>
      simple_fac_eq_one hn0 hp hpn (fun hsq => hp17 ((h17 p).mp ⟨hp, hp2, hsq⟩))
  have hmem_of : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ n.primeFactors :=
    fun p hp hpn => Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have h3n : 3 ∣ n := hset 3 (by decide)
  have h7n : 7 ∣ n := hset 7 (by decide)
  have h11n : 11 ∣ n := hset 11 (by decide)
  have h13n : 13 ∣ n := hset 13 (by decide)
  have h31n : 31 ∣ n := hset 31 (by decide)
  have h43n : 43 ∣ n := hset 43 (by decide)
  have h61n : 61 ∣ n := hset 61 (by decide)
  have h17n : 17 ∣ n := (dvd_pow_self 17 (by norm_num : 2 ≠ 0)).trans ((h17 17).mpr rfl).2.2
  have h3f := hsimple 3 (by norm_num) (by norm_num) (by norm_num) h3n
  have h7f := hsimple 7 (by norm_num) (by norm_num) (by norm_num) h7n
  have h11f := hsimple 11 (by norm_num) (by norm_num) (by norm_num) h11n
  have h13f := hsimple 13 (by norm_num) (by norm_num) (by norm_num) h13n
  have h31f := hsimple 31 (by norm_num) (by norm_num) (by norm_num) h31n
  have h43f := hsimple 43 (by norm_num) (by norm_num) (by norm_num) h43n
  have h61f := hsimple 61 (by norm_num) (by norm_num) (by norm_num) h61n
  have ha20 : 20 ≤ padicValNat 2 n := by
    let T : Finset ℕ := {3, 7, 11, 13, 17, 31, 43, 61}
    have hTsub : T ⊆ n.primeFactors := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem_of 3 (by norm_num) h3n
      · exact hmem_of 7 (by norm_num) h7n
      · exact hmem_of 11 (by norm_num) h11n
      · exact hmem_of 13 (by norm_num) h13n
      · exact hmem_of 17 (by norm_num) h17n
      · exact hmem_of 31 (by norm_num) h31n
      · exact hmem_of 43 (by norm_num) h43n
      · exact hmem_of 61 (by norm_num) h61n
    have hdT : ∏ p ∈ T, (1 + p ^ n.factorization p) ∣ 2 * n := by
      rw [← hprod]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hTsub
    have h17even : 2 ∣ 1 + 17 ^ n.factorization 17 := dvd_two_one_add_pow_17 _
    let g : ℕ → ℕ := fun p =>
      if p = 3 then 4 else if p = 7 then 8 else if p = 11 then 4 else
      if p = 13 then 2 else if p = 17 then 2 else if p = 31 then 32 else
      if p = 43 then 4 else 2
    have hdiv_g : ∀ p ∈ T, g p ∣ 1 + p ^ n.factorization p := by
      intro p hp
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp [g]; rw [h3f]; norm_num
      · dsimp [g]; rw [h7f]; norm_num
      · dsimp [g]; rw [h11f]; norm_num
      · dsimp [g]; rw [h13f]; norm_num
      · dsimp [g]; exact h17even
      · dsimp [g]; rw [h31f]; norm_num
      · dsimp [g]; rw [h43f]; norm_num
      · dsimp [g]; rw [h61f]; norm_num
    have hg_prod : ∏ p ∈ T, g p = 2 ^ 17 := by decide
    have h2_17 : 2 ^ 17 ∣ 2 * n := by
      rw [← hg_prod]
      exact (Finset.prod_dvd_prod_of_dvd g (fun p => 1 + p ^ n.factorization p) hdiv_g).trans hdT
    have hle : 17 ≤ (2 * n).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (two_mul_ne_zero hn0)).mp h2_17
    rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, hfac2] at hle
    exact ge20_of_ge17_mod8 hle ha8
  have hcol : ∀ q r p : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → r ∈ n.primeFactors → p ∈ n.primeFactors →
      r ≠ p → q ∣ 1 + r ^ n.factorization r → q ∣ 1 + p ^ n.factorization p → False := by
    intro q r p hq hq2 hq17 hrmem hpmem hrp hqr hqp
    have hsub : ({r, p} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hrmem
      · exact hpmem
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hrp, hprod] at hd
    have hq2_2n : q ^ 2 ∣ 2 * n := by
      rw [sq]
      exact (mul_dvd_mul hqr hqp).trans hd
    have hcop : Nat.Coprime (q ^ 2) 2 :=
      (hq.coprime_iff_not_dvd.mpr (fun hd2 => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2))).pow_left 2
    exact hq17 ((h17 q).mp ⟨hq, hq2, hcop.dvd_of_dvd_mul_left hq2_2n⟩)
  have hres : ∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 7, 11, 13, 17, 31, 43, 61} : Finset ℕ) →
      p % 3 = 1 ∧ p % 5 ≠ 4 ∧ p % 7 ≠ 6 ∧ p % 11 ≠ 10 ∧ p % 31 ≠ 30 := by
    intro p hp hpn hpnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
    obtain ⟨hp2, hp3, hp7, hp11, hp13, hp17, hp31, hp43, hp61⟩ := hpnot
    have hpf := hsimple p hp hp2 hp17 hpn
    have hpmem := hmem_of p hp hpn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hne0 : p % 3 ≠ 0 := fun h0 =>
        hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      have hne2 : p % 3 ≠ 2 := fun h2 =>
        hcol 3 11 p (by norm_num) (by norm_num) (by norm_num)
          (hmem_of 11 (by norm_num) h11n) hpmem (Ne.symm hp11)
          (by rw [h11f]; norm_num) (by rw [hpf]; exact dvd_one_add_of_mod (by norm_num) h2)
      exact mod3_eq1_of_ne0_ne2 hne0 hne2
    · intro h4
      have hd : 5 ∣ 2 * n := by
        have h1 : 5 ∣ 1 + p ^ n.factorization p := by
          rw [hpf]; exact dvd_one_add_of_mod (by norm_num) h4
        rw [← hprod]
        exact h1.trans (Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hpmem)
      exact hn5 ((by norm_num : Nat.Coprime 5 2).dvd_of_dvd_mul_left hd)
    · intro h6
      exact hcol 7 13 p (by norm_num) (by norm_num) (by norm_num)
        (hmem_of 13 (by norm_num) h13n) hpmem (Ne.symm hp13)
        (by rw [h13f]; norm_num) (by rw [hpf]; exact dvd_one_add_of_mod (by norm_num) h6)
    · intro h10
      exact hcol 11 43 p (by norm_num) (by norm_num) (by norm_num)
        (hmem_of 43 (by norm_num) h43n) hpmem (Ne.symm hp43)
        (by rw [h43f]; norm_num) (by rw [hpf]; exact dvd_one_add_of_mod (by norm_num) h10)
    · intro h30
      exact hcol 31 61 p (by norm_num) (by norm_num) (by norm_num)
        (hmem_of 61 (by norm_num) h61n) hpmem (Ne.symm hp61)
        (by rw [h61f]; norm_num) (by rw [hpf]; exact dvd_one_add_of_mod (by norm_num) h30)
  have hsup : ∀ q ∈ ({13, 43, 61} : Finset ℕ), ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 17 ∧ q ∣ p + 1 := by
    intro q hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    have hqdata : q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q % 196608 ≠ 1 := by
      rcases hqmem with rfl | rfl | rfl
      · exact ⟨by norm_num, by norm_num, h13n, by norm_num⟩
      · exact ⟨by norm_num, by norm_num, h43n, by norm_num⟩
      · exact ⟨by norm_num, by norm_num, h61n, by norm_num⟩
    obtain ⟨hqp, hq2, hqn, hqmod⟩ := hqdata
    have hq_prod : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [hprod]
      exact hqn.mul_left 2
    obtain ⟨p, hpmem, hdp⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hq_prod
    obtain ⟨hp, hpn, -⟩ := Nat.mem_primeFactors.mp hpmem
    have hp2 : p ≠ 2 := by
      rintro rfl
      rw [hfac2] at hdp
      exact not_dvd_13_43_61_of_dvd4 (dvd4_of_mod8_eq4 ha8) hqmem hdp
    have hp17 : p ≠ 17 := by
      rintro rfl
      exact hqmod (h196 q hqp hq2 hdp)
    have hpf := hsimple p hp hp2 hp17 hpn
    rw [hpf, pow_one, add_comm] at hdp
    exact ⟨p, hpmem, hp2, hp17, hdp⟩
  by_cases h17a : 17 ∣ padicValNat 2 n
  · exact (hA1 n hn h17 he4 ha8 ha20 hn5 hset he32k h196 hres hsup h17a).trans (le_max_left _ _)
  · exact (hA2 n hn h17 he4 ha8 ha20 hn5 hset he32k h196 hres hsup h17a).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H2_R1
