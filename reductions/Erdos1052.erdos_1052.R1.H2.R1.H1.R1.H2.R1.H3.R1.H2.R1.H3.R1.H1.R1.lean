import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.BinaryRec

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1
-- Credit: @keithtyser

/-! Every prime index q in the binary exponent requires two distinct prime factors
of the same order 2q. The factor congruent to 19 modulo 120 exceeds 200000.
Every prime index q exceeds 1200.
At higher powers of q, a prime in the new cyclotomic layer records the exact power.
The two hypotheses bound the prime indices and the heights at each fixed prime. -/

namespace OddFiveStructure

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_child path_bound two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

lemma odd_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) :
    let P := (n.primeFactors.erase 2).erase 5
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 5 ∉ P ∧
    (2 ^ padicValNat 2 n + 1) * (1 + 5 ^ n.factorization 5) * ∏ p ∈ P, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 5 ^ n.factorization 5 * ∏ p ∈ P, p := by
  have hsupp : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) =
      (n.primeFactors.erase 2).erase 5 := by
    ext p
    simp [and_comm]
  simpa only [hsupp] using setup hn hs

lemma simple_product_dvd {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (hS : S ⊆ (n.primeFactors.erase 2).erase 5) :
    (∏ p ∈ S, (p + 1)) ∣ 2 * n := by
  have simple := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated
    hn.2.ne' hs).2
  have hmem (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hS hp))
  have heq : ∏ p ∈ S, (p + 1) = ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hp5, hp'⟩ := Finset.mem_erase.mp (hS hp)
    rw [simple p (hmem p hp) (Finset.ne_of_mem_erase hp') hp5, pow_one, add_comm]
  rw [heq, ← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => hmem p hp

lemma three_budget {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
       2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ha : Odd a) : 3 ∈ P ∧ (∀ p ∈ P, ¬ 3 ∣ p + 1) ∧
      ∀ p ∈ P, p ≠ 3 → p % 3 = 1 := by
  obtain ⟨_, mem, _, exclusive, _, _, _, _⟩ := facts hP (hK5 e) E
  have h3 := three_dvd_two_pow_add_one (Nat.odd_iff.mp ha)
  have hstop := exclusive 3 Nat.prime_three (by decide) (by decide) h3
  refine ⟨mem 3 Nat.prime_three (by decide) (by decide) h3, hstop, ?_⟩
  intro p hp hp3
  have h0 : ¬ 3 ∣ p := fun hd => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd).symm
  have h2 := hstop p hp
  omega

lemma exponent_at_least_thirteen {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
       2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ha : Odd a) (hdiv : ∀ d, d ∣ a → d % 6 = 1) (h14 : a % 14 ≠ 7) : 13 ≤ a := by
  have ha6 := hdiv a dvd_rfl
  by_contra hsmall
  have heq : a = 1 := by omega
  subst a
  have h3 := (three_budget hP E ha).1
  have h4 : 4 ∣ ∏ p ∈ P, (p + 1) := Finset.dvd_prod_of_mem (fun p => p + 1) h3
  have h5odd : Odd (5 ^ e : ℕ) := (by decide : Odd (5 : ℕ)).pow
  have h2 : 2 ∣ 1 + 5 ^ e := by have := Nat.odd_iff.mp h5odd; omega
  have h8 : 4 * 2 ∣ (2 ^ 1 + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [mul_assoc]
    exact (mul_dvd_mul h2 h4).mul_left _
  rw [E, mul_assoc] at h8
  have hbad : 2 ∣ 5 ^ e * ∏ p ∈ P, p :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h8
  rcases Nat.prime_two.dvd_mul.mp hbad with h5 | hPr
  · have := Nat.prime_two.dvd_of_dvd_pow h5
    omega
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hPr
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hd).symm

lemma five_dvd_succ_of_mod_eight {a e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ r ∈ P, (r + 1) =
       2 ^ (a + 1) * 5 ^ e * ∏ r ∈ P, r)
    (ha : Odd a) (hp : p ∈ P) (hp3 : p ≠ 3) (hp8 : p % 8 = 3) : 5 ∣ p + 1 := by
  obtain ⟨_, _, residue⟩ := three_budget hP E ha
  have hpmod := residue p hp hp3
  let u := (p + 1) / 4
  have hu : p + 1 = 4 * u := by dsimp [u]; omega
  have huodd : u % 2 = 1 := by dsimp [u]; omega
  have humod : u % 3 = 2 := by omega
  obtain ⟨r, hr, hru, hrmod⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 u humod
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have hrd : r ∣ p + 1 := by rw [hu]; exact hru.mul_left _
  by_cases hr5 : r = 5
  · simpa only [hr5] using hrd
  · obtain ⟨closed, _, _, _, _, _, _, _⟩ := facts hP (hK5 e) E
    have hrP := closed r hr hr2 (by simpa using hr5) p hp hrd
    have hr3 : r ≠ 3 := by rintro rfl; norm_num at hrmod
    have := residue r hrP hr3
    omega

lemma root_shape {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 1)
    (hs : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) :
    ∃ i j : ℕ, 0 < i ∧ Odd (i + j) ∧ q + 1 = 2 ^ i * 5 ^ j := by
  let i := (q + 1).factorization 2
  let j := (q + 1).factorization 5
  have hqodd := hq.eq_two_or_odd.resolve_left hq2
  have hi : 0 < i := Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  have hsub : (q + 1).primeFactors ⊆ ({2, 5} : Finset ℕ) := by
    intro c hc
    by_cases hc2 : c = 2
    · simp [hc2]
    · have hc5 := hs c (Nat.prime_of_mem_primeFactors hc) hc2 (Nat.dvd_of_mem_primeFactors hc)
      simp [hc5]
  have heq : q + 1 = 2 ^ i * 5 ^ j := by
    calc
      q + 1 = ∏ c ∈ (q + 1).primeFactors, c ^ (q + 1).factorization c :=
        Nat.prod_primeFactors_pow_factorization (by omega)
      _ = ∏ c ∈ ({2, 5} : Finset ℕ), c ^ (q + 1).factorization c := by
        apply Finset.prod_subset hsub
        intro c _ hc
        have hz : (q + 1).factorization c = 0 := Finsupp.notMem_support_iff.mp hc
        simp [hz]
      _ = 2 ^ i * 5 ^ j := by simp [i, j]
  refine ⟨i, j, hi, ?_, heq⟩
  by_contra h
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
  have hsum : i + j = 2 * k := by omega
  have hmod : Nat.ModEq 3 (q + 1) 1 := calc
    q + 1 ≡ 2 ^ i * 5 ^ j [MOD 3] := by rw [heq]
    _ ≡ 2 ^ i * 2 ^ j [MOD 3] := ((show Nat.ModEq 3 5 2 by decide).pow j).mul_left _
    _ ≡ (2 ^ 2) ^ k [MOD 3] := by rw [← pow_add, hsum, pow_mul]
    _ ≡ 1 [MOD 3] := by simpa using (show Nat.ModEq 3 (2 ^ 2) 1 by decide).pow k
  change (q + 1) % 3 = 1 % 3 at hmod
  omega

end OddFiveStructure

namespace OddFiveEndpoint

-- The following five auxiliary results are from the merged proof by @aroth01
-- for the case where the exponent of five equals two.
/-- A prime dividing `2 ^ a + 1` with `a` odd is `1` or `3` mod `8`, because `-2` is a square
modulo it. -/
theorem o25_prime_dvd_two_pow_odd_add_one {P a : ℕ} (hP : P.Prime) (ha : Odd a)
    (h : P ∣ 2 ^ a + 1) : P % 8 = 1 ∨ P % 8 = 3 := by
  have := Fact.mk hP
  obtain ⟨k, rfl⟩ := ha
  have hP2 : P ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    exact absurd ((Nat.dvd_add_right h2).mp h) (by norm_num)
  have hz : (2 : ZMod P) ^ (2 * k + 1) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ (2 * k + 1) + 1) P).mpr h
    simpa using this
  have hsq : IsSquare (-2 : ZMod P) := by
    refine ⟨(2 : ZMod P) ^ (k + 1), ?_⟩
    linear_combination (-2 : ZMod P) * hz
  exact (ZMod.exists_sq_eq_neg_two_iff hP2).mp hsq

/-- A product of numbers that are `1` mod `8` is `1` mod `8`. -/
theorem o25_list_prod_mod_eight_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 8 = 1) → l.prod % 8 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := o25_list_prod_mod_eight_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

/-- If `n` is `3` mod `8` and all its prime factors are `1` or `3` mod `8`, one of them is `3`. -/
theorem o25_exists_prime_three_mod_eight {n : ℕ} (hn : n % 8 = 3)
    (h : ∀ p, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 3) : ∃ p, p.Prime ∧ p ∣ n ∧ p % 8 = 3 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := o25_list_prod_mod_eight_eq_one n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    rcases h p hpp hd with h1 | h3
    · exact h1
    · exact absurd h3 (hcon p hpp hd))
  rw [Nat.prod_primeFactorsList hn0] at key
  omega

/-- `9 ∣ 2 ^ a + 1` forces `3 ∣ a`. -/
theorem o25_not_nine_dvd_two_pow_add_one {a : ℕ} (h3 : ¬ 3 ∣ a) : ¬ 9 ∣ 2 ^ a + 1 := by
  intro h
  have key : (2 ^ a) % 9 = (2 ^ (a % 6)) % 9 := by
    conv_lhs => rw [← Nat.div_add_mod a 6, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h9 : (2 ^ a + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, key] at h9
  have hlt : a % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : a % 6 <;> first | (norm_num at h9; done) | omega

/-- Step 1 of the argument for Erdős 1052 with `a` odd: if `a ≥ 3` is odd and `3 ∤ a`, then
`2 ^ a + 1` has a prime factor `P ≠ 3` with `P % 8 = 3`. -/
theorem o25_exists_root_three_mod_eight {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) (h3 : ¬ 3 ∣ a) :
    ∃ P, P.Prime ∧ P ∣ 2 ^ a + 1 ∧ P ≠ 3 ∧ P % 8 = 3 := by
  have hmod3 : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
      omega
  have hdiv : 3 ∣ 2 ^ a + 1 := by
    obtain ⟨k, rfl⟩ := ha
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmod3 k]
  obtain ⟨M, hM⟩ := hdiv
  have h8 : (2 ^ a + 1) % 8 = 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 3 := ⟨a - 3, by omega⟩
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
    omega
  have hM8 : M % 8 = 3 := by omega
  have hM3 : ¬ 3 ∣ M := by
    rintro ⟨t, rfl⟩
    exact o25_not_nine_dvd_two_pow_add_one h3 ⟨t, by rw [hM]; ring⟩
  obtain ⟨P, hP, hPM, hP8⟩ := o25_exists_prime_three_mod_eight hM8 (fun p hp hd => by
    have hd' : p ∣ 2 ^ a + 1 := by rw [hM]; exact Dvd.dvd.mul_left hd 3
    exact o25_prime_dvd_two_pow_odd_add_one hp ha hd')
  refine ⟨P, hP, by rw [hM]; exact Dvd.dvd.mul_left hPM 3, ?_, hP8⟩
  rintro rfl
  exact hM3 hPM



lemma pow_add_one_dvd_of_dvd {a d : ℕ} (ha : Odd a) (hd : d ∣ a) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := hd
  have hk : Odd k := (Nat.odd_mul.mp ha).2
  simpa [pow_mul] using Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 hk

lemma endpoint_residue {P : Finset ℕ} {a e d p : ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ x ∈ P, x)
    (ha : Odd a) (hda : d ∣ a) (hp : p.Prime) (hpd : p ∣ 2 ^ d + 1)
    (hp3 : p ≠ 3) (hp8 : p % 8 = 3) : p ∈ P ∧ p % 120 = 19 := by
  have hpa := hpd.trans (pow_add_one_dvd_of_dvd ha hda)
  obtain ⟨_, mem, _, _, _, _, _, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) E
  have hp5 : p ≠ 5 := by omega
  have hmem := mem p hp (by omega) (by simpa using hp5) hpa
  have hmod3 := (OddFiveStructure.three_budget hP E ha).2.2 p hmem hp3
  have h5 := OddFiveStructure.five_dvd_succ_of_mod_eight hP E ha hmem hp3 hp8
  exact ⟨hmem, by omega⟩

theorem witness_of_divisor {P : Finset ℕ} {a e d : ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ x ∈ P, x)
    (ha : Odd a) (hda : d ∣ a) (hd : 3 ≤ d) (hd6 : d % 6 = 1) :
    ∃ p : ℕ, p.Prime ∧ p ∈ P ∧ p ∣ 2 ^ d + 1 ∧ p % 120 = 19 := by
  obtain ⟨p, hp, hpd, hp3, hp8⟩ := o25_exists_root_three_mod_eight
    (Nat.odd_iff.mpr (by omega)) hd (by omega)
  have hs := endpoint_residue hP E ha hda hp hpd hp3 hp8
  exact ⟨p, hp, hs.1, hpd, hs.2⟩


theorem order_at_prime_index {d p : ℕ} (hd : d.Prime) (hp : p.Prime)
    (hp3 : p ≠ 3) (hpd : p ∣ 2 ^ d + 1) : orderOf (2 : ZMod p) = 2 * d := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hdiv : 2 ∣ 2 ^ d := dvd_pow_self 2 hd.ne_zero
    exact absurd ((Nat.dvd_add_right hdiv).mp hpd) (by decide)
  have hsum : (2 : ZMod p) ^ d + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ d + 1) p).mpr hpd
  have hneg : (2 : ZMod p) ^ d = -1 := by linear_combination hsum
  have hnd : (2 : ZMod p) ^ d ≠ 1 := by
    intro he
    have hz : (2 : ZMod p) = 0 := by linear_combination hsum - he
    have h := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hnsq : (2 : ZMod p) ^ 2 ≠ 1 := by
    intro he
    have hz : (3 : ZMod p) = 0 := by linear_combination he
    have h := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hz)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  apply orderOf_eq_of_pow_and_pow_div_prime (by have := hd.pos; omega)
  · rw [mul_comm, pow_mul, hneg]
    norm_num
  · intro q hq hdq
    rcases hq.dvd_mul.mp hdq with hq2 | hqd
    · have hqeq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
      simpa [hqeq] using hnd
    · have hqeq := (Nat.prime_dvd_prime_iff_eq hq hd).mp hqd
      simpa [hqeq, hd.pos] using hnsq

end OddFiveEndpoint

namespace OddFiveCompanion

-- The residues 1 and 19 form a subgroup under multiplication modulo 40.
lemma prod_mod_forty (l : List ℕ)
    (h : ∀ p ∈ l, p % 40 = 1 ∨ p % 40 = 19) :
    l.prod % 40 = 1 ∨ l.prod % 40 = 19 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp)
    have hl := ih (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod]
    rcases hp with hp | hp <;> rcases hl with hl | hl <;> rw [hp, hl] <;> decide

lemma pow_two_odd_mod_five {d : ℕ} (hd : Odd d) :
    2 ^ d % 5 = 2 ∨ 2 ^ d % 5 = 3 := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

lemma companion {d : ℕ} (hd : Odd d) (hd3 : 3 ≤ d)
    (hnine : ¬ 9 ∣ 2 ^ d + 1)
    (hclass : ∀ p : ℕ, p.Prime → p ∣ 2 ^ d + 1 → p ≠ 3 →
      p % 8 = 1 ∨ p % 40 = 19) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ d + 1 ∧ r % 8 = 1 ∧ r % 5 ≠ 1 := by
  have hdiv : 3 ∣ 2 ^ d + 1 := by simpa using hd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨w, hw⟩ := hdiv
  have h8 : 2 ^ d % 8 = 0 := by
    rw [show d = (d - 3) + 3 by omega, pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
    omega
  have h5 := pow_two_odd_mod_five hd
  have hw0 : w ≠ 0 := by omega
  have hw3 : ¬ 3 ∣ w := by
    rintro ⟨k, hk⟩
    exact hnine ⟨k, by rw [hw, hk]; ring⟩
  by_contra hnone
  have hfac : ∀ p ∈ w.primeFactorsList, p % 40 = 1 ∨ p % 40 = 19 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hdw := Nat.dvd_of_mem_primeFactorsList hp
    have hdp : p ∣ 2 ^ d + 1 := hw ▸ hdw.mul_left 3
    rcases hclass p hprime hdp (fun h => hw3 (h ▸ hdw)) with hp8 | hp40
    · have hp5 : p % 5 = 1 := by
        by_contra h
        exact hnone ⟨p, hprime, hdp, hp8, h⟩
      left
      omega
    · exact Or.inr hp40
  have hproduct := prod_mod_forty w.primeFactorsList hfac
  rw [Nat.prod_primeFactorsList hw0] at hproduct
  omega

end OddFiveCompanion

namespace OddFiveEndpointSieve

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_odd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1 (tpd)

-- A prime factor of the multiplicative order divides twice the source exponent.
lemma force_index {p a r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ a + 1) (hr : r.Prime) (hr2 : r ≠ 2)
    {k s : ℕ} (heq : r ^ k * s = p - 1) (ht : 2 ^ s % p ≠ 1 % p) :
    r ∣ a := by
  letI : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := 2
  have hx : x ≠ 0 := by
    change (2 : ZMod p) ≠ 0
    intro hx
    have hz : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hx)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hz)
  have hneg : x ^ a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
    push_cast at hz
    dsimp [x]
    linear_combination hz
  have h2a : orderOf x ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [Nat.mul_comm 2 a, pow_mul, hneg]
    ring)
  have hcyc : orderOf x ∣ p - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hx)
  have hro : r ∣ orderOf x := by
    by_contra hno
    have hc := (hr.coprime_iff_not_dvd.mpr hno).symm.pow_right k
    have hsplit : orderOf x ∣ r ^ k * s := by rwa [heq]
    have hpow := orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left hsplit)
    apply ht
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.cast_pow, Nat.cast_two, Nat.cast_one]
    exact hpow
  exact (hr.dvd_mul.mp (hro.trans h2a)).resolve_left
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))

-- Each row certifies a proper factor of q, records one of the exceptional primes,
-- or finds a prime divisor of the order of 2 modulo q.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma finite_screen (p : ℕ) (hp : p.Prime) (hmod : p % 120 = 19) (hbound : p ≤ 200000) :
    p ∈ ([1699,13219,18379,21499,36979,47779,56179,61819,65419,67939,70459,76579,79939,115099,117619,124459,125299,132019,132739,136099,145819,155299,159739,164419,170539,186379,190339,193939] : List ℕ) ∨
    ∃ r k s : ℕ, r.Prime ∧ r ≠ 2 ∧ (r % 6 ≠ 1 ∨ r = 7 ∨ r ∈ ([19,61,193,367,1621,2221,32443] : List ℕ)) ∧
      r ^ k * s = p - 1 ∧ 2 ^ s % p ≠ 1 % p := by
  let G (q : ℕ) : Prop := ¬ q.Prime ∨ q ∈ ([1699,13219,18379,21499,36979,47779,56179,61819,65419,67939,70459,76579,79939,115099,117619,124459,125299,132019,132739,136099,145819,155299,159739,164419,170539,186379,190339,193939] : List ℕ) ∨
    ∃ r k s : ℕ, r.Prime ∧ r ≠ 2 ∧ (r % 6 ≠ 1 ∨ r = 7 ∨ r ∈ ([19,61,193,367,1621,2221,32443] : List ℕ)) ∧
      r ^ k * s = q - 1 ∧ 2 ^ s % q ≠ 1 % q
  let Guard (q : ℕ) (row : ℕ × ℕ) : Prop :=
    let r := row.1
    let k := row.2
    (1 < r ∧ r < q ∧ q % r = 0) ∨ q ∈ ([1699,13219,18379,21499,36979,47779,56179,61819,65419,67939,70459,76579,79939,115099,117619,124459,125299,132019,132739,136099,145819,155299,159739,164419,170539,186379,190339,193939] : List ℕ) ∨
    (r ∈ ([3,7,11,17,19,23,29,41,53,61,83,89,107,131,137,193,257,263,293,311,367,659,839,911,1283,1621,1823,2221,2741,2903,3881,4421,4703,5843,6803,6863,7001,7703,8243,12983,13163,14423,14723,15923,17183,17783,21563,22343,23603,24023,24623,25583,25763,27143,27983,29483,29663,31223,31883,32363,32443] : List ℕ) ∧ (r % 6 ≠ 1 ∨ r = 7 ∨ r ∈ ([19,61,193,367,1621,2221,32443] : List ℕ)) ∧
      r ^ k * ((q-1) / r ^ k) = q-1 ∧ 2 ^ ((q - 1) / r ^ k) % q ≠ 1 % q)
  have primes (r : ℕ) (hr : r ∈ ([3,7,11,17,19,23,29,41,53,61,83,89,107,131,137,193,257,263,293,311,367,659,839,911,1283,1621,1823,2221,2741,2903,3881,4421,4703,5843,6803,6863,7001,7703,8243,12983,13163,14423,14723,15923,17183,17783,21563,22343,23603,24023,24623,25583,25763,27143,27983,29483,29663,31223,31883,32363,32443] : List ℕ)) : r.Prime ∧ r ≠ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have sound (q : ℕ) (z : ℕ × ℕ) (h : Guard q z) : G q := by
    rcases h with ⟨hw, hq, hd⟩ | h | ⟨hr, hb, he, hm⟩
    · left
      intro hq'
      rcases hq'.eq_one_or_self_of_dvd z.1 (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
    · exact Or.inr (Or.inl h)
    · obtain ⟨hpr, hn⟩ := primes _ hr
      exact Or.inr (Or.inr ⟨_, _, _, hpr, hn, hb, he, hm⟩)
  have page (start : ℕ) (rows : List (ℕ × ℕ))
      (hc : ∀ z ∈ rows.zipIdx start, Guard (120 * z.2 + 19) z.1)
      (i : ℕ) (hi : i < rows.length) : G (120 * (start + i) + 19) :=
    sound _ _ (List.forall_mem_zipIdx.mp hc i hi)
  let block (b : ℕ) : Prop := ∀ i : Fin 60, G (120 * (60 * b + i.val) + 19)
  have b0 : block 0 := by
    let rows : List (ℕ × ℕ) := [(3, 2), (3, 1), (7, 0), (3, 3), (83, 1), (3, 1), (3, 2), (3, 1), (11, 0), (7, 0), (23, 0), (13, 0), (3, 6), (263, 1), (0, 0), (17, 0), (7, 0), (29, 0), (3, 2), (11, 0), (41, 0), (3, 3), (3, 1), (7, 0), (13, 0), (3, 1), (43, 0), (3, 2), (31, 0), (3, 1), (7, 0), (3, 1), (17, 0), (23, 0), (3, 1), (3, 1), (3, 2), (7, 0), (19, 0), (37, 0), (61, 0), (11, 0), (3, 2), (3, 1), (7, 0), (3, 2), (29, 0), (3, 1), (3, 3), (17, 0), (13, 0), (7, 0), (11, 0), (3, 1), (67, 0), (3, 1), (23, 0), (19, 0), (7, 0), (31, 0)]
    have hc : ∀ z ∈ rows.zipIdx 0, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 0 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b1 : block 1 := by
    let rows : List (ℕ × ℕ) := [(3, 2), (41, 0), (3, 1), (11, 0), (1283, 1), (7, 0), (17, 0), (17, 1), (3, 1), (43, 0), (23, 1), (3, 1), (7, 0), (7, 1), (11, 0), (29, 0), (13, 0), (47, 0), (83, 0), (7, 0), (3, 1), (3, 2), (3, 1), (17, 0), (3, 3), (11, 0), (7, 0), (3, 2), (71, 0), (13, 0), (31, 0), (1823, 1), (19, 1), (7, 0), (3, 1), (19, 0), (11, 0), (89, 0), (3, 1), (73, 0), (7, 0), (61, 0), (13, 0), (3, 1), (29, 0), (3, 2), (3, 1), (7, 0), (3, 2), (3, 1), (0, 0), (3, 3), (43, 0), (37, 0), (7, 0), (13, 0), (53, 0), (17, 0), (11, 0), (79, 0)]
    have hc : ∀ z ∈ rows.zipIdx 60, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 60 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b2 : block 2 := by
    let rows : List (ℕ × ℕ) := [(3, 4), (7, 0), (107, 0), (3, 2), (47, 0), (23, 0), (3, 2), (3, 1), (7, 0), (11, 0), (137, 1), (3, 1), (3, 2), (19, 0), (17, 0), (7, 0), (3, 1), (109, 0), (59, 0), (11, 2), (11, 0), (13, 0), (7, 0), (41, 0), (3, 2), (2903, 1), (3, 1), (3, 4), (23, 0), (7, 0), (37, 0), (11, 0), (19, 0), (0, 0), (13, 0), (43, 0), (7, 0), (3, 1), (3, 1), (71, 0), (3, 1), (83, 0), (11, 0), (7, 0), (7, 2), (367, 1), (127, 0), (13, 0), (17, 0), (53, 0), (7, 0), (19, 0), (73, 0), (11, 0), (3, 5), (3, 1), (3, 1), (7, 0), (3, 1), (0, 0)]
    have hc : ∀ z ∈ rows.zipIdx 120, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 120 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b3 : block 3 := by
    let rows : List (ℕ × ℕ) := [(13, 0), (3, 1), (3, 1), (31, 0), (7, 0), (17, 0), (89, 0), (37, 0), (67, 0), (3, 2), (19, 0), (7, 0), (3, 3), (13, 0), (23, 0), (11, 0), (3, 1), (59, 0), (7, 0), (3, 1), (3, 1), (101, 0), (17, 0), (3, 1), (3, 2), (7, 0), (11, 0), (3, 2), (3, 1), (19, 0), (3, 3), (41, 1), (7, 0), (3, 2), (31, 0), (3, 1), (3, 2), (11, 0), (47, 0), (7, 0), (29, 0), (3, 1), (53, 0), (61, 0), (37, 0), (41, 0), (7, 0), (3, 1), (11, 0), (107, 0), (71, 0), (23, 1), (13, 0), (7, 0), (3, 2), (4703, 1), (17, 0), (149, 0), (3, 1), (11, 0)]
    have hc : ∀ z ∈ rows.zipIdx 180, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 180 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b4 : block 4 := by
    let rows : List (ℕ × ℕ) := [(7, 0), (43, 0), (3, 1), (1621, 1), (83, 0), (13, 0), (109, 0), (7, 0), (97, 0), (29, 0), (11, 0), (3, 1), (3, 2), (17, 0), (7, 0), (67, 0), (59, 0), (3, 1), (13, 0), (137, 0), (11, 2), (7, 0), (163, 0), (23, 0), (3, 3), (47, 0), (19, 0), (3, 2), (7, 0), (7, 1), (17, 0), (13, 0), (11, 0), (3, 3), (167, 0), (7, 0), (31, 0), (79, 0), (29, 0), (139, 0), (3, 1), (3, 1), (7, 0), (11, 0), (13, 0), (19, 0), (23, 0), (17, 0), (151, 0), (7, 0), (3, 1), (3, 3), (5843, 1), (127, 0), (11, 0), (3, 1), (7, 0), (13, 0), (37, 0), (3, 1)]
    have hc : ∀ z ∈ rows.zipIdx 240, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 240 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b5 : block 5 := by
    let rows : List (ℕ × ℕ) := [(181, 0), (71, 0), (101, 0), (7, 0), (17, 0), (11, 0), (3, 2), (29, 0), (0, 0), (23, 0), (7, 0), (3, 1), (47, 0), (3, 1), (61, 1), (59, 0), (11, 0), (7, 0), (73, 0), (3, 1), (103, 0), (17, 0), (67, 0), (13, 0), (7, 0), (3, 1), (3, 1), (11, 0), (53, 0), (3, 1), (3, 2), (7, 0), (23, 0), (2221, 1), (41, 1), (37, 0), (13, 0), (3, 1), (7, 0), (3, 2), (6803, 1), (3, 1), (19, 0), (6863, 1), (3, 1), (7, 0), (7, 1), (53, 1), (41, 0), (11, 0), (3, 1), (3, 2), (7, 0), (3, 1), (3, 3), (17, 0), (79, 0), (3, 2), (19, 1), (7, 0)]
    have hc : ∀ z ∈ rows.zipIdx 300, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 300 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b6 : block 6 := by
    let rows : List (ℕ × ℕ) := [(11, 0), (19, 0), (13, 0), (3, 4), (89, 0), (29, 0), (7, 0), (3, 1), (3, 1), (31, 0), (43, 0), (11, 0), (17, 0), (7, 0), (59, 0), (13, 0), (3, 1), (19, 1), (23, 0), (173, 0), (7, 0), (53, 0), (11, 0), (3, 1), (3, 2), (7703, 1), (149, 0), (7, 0), (13, 0), (17, 0), (3, 4), (73, 0), (3, 1), (11, 0), (7, 0), (3, 1), (137, 0), (3, 1), (0, 0), (19, 0), (31, 0), (7, 0), (3, 2), (101, 0), (11, 0), (3, 2), (17, 0), (3, 1), (7, 0), (37, 0), (83, 0), (2741, 1), (8243, 1), (43, 0), (13, 0), (7, 0), (7, 1), (113, 0), (19, 0), (179, 0)]
    have hc : ∀ z ∈ rows.zipIdx 360, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 360 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b7 : block 7 := by
    let rows : List (ℕ × ℕ) := [(127, 0), (3, 1), (7, 0), (17, 0), (23, 0), (163, 0), (11, 0), (13, 0), (191, 0), (7, 0), (41, 0), (31, 0), (3, 2), (59, 0), (53, 0), (79, 0), (7, 0), (11, 0), (3, 2), (151, 0), (13, 0), (167, 0), (97, 0), (7, 0), (3, 4), (3, 1), (37, 0), (23, 0), (11, 0), (3, 1), (7, 0), (3, 1), (29, 0), (13, 0), (293, 1), (193, 0), (19, 0), (7, 0), (7, 2), (11, 0), (3, 1), (3, 1), (31, 0), (3, 1), (7, 0), (3, 2), (13, 0), (61, 0), (0, 0), (11, 1), (11, 0), (7, 0), (3, 1), (3, 1), (17, 0), (19, 0), (3, 1), (3, 2), (7, 0), (13, 0)]
    have hc : ∀ z ∈ rows.zipIdx 420, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 420 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b8 : block 8 := by
    let rows : List (ℕ × ℕ) := [(157, 0), (11, 0), (3, 1), (37, 0), (23, 1), (7, 0), (227, 0), (53, 0), (3, 1), (3, 3), (131, 0), (17, 0), (7, 0), (23, 0), (19, 0), (3, 2), (3, 1), (61, 1), (3, 6), (7, 0), (47, 0), (257, 1), (11, 2), (11, 0), (101, 0), (13, 0), (7, 0), (3, 3), (17, 0), (3, 1), (29, 0), (3, 1), (41, 0), (7, 0), (11, 0), (0, 0), (23, 0), (229, 0), (13, 0), (3, 2), (7, 0), (3, 1), (3, 2), (67, 0), (31, 0), (11, 0), (103, 0), (7, 0), (61, 0), (19, 1), (113, 0), (13, 0), (19, 0), (137, 0), (7, 0), (149, 0), (11, 0), (73, 0), (3, 1), (23, 0)]
    have hc : ∀ z ∈ rows.zipIdx 480, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 480 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b9 : block 9 := by
    let rows : List (ℕ × ℕ) := [(53, 0), (7, 0), (17, 0), (3, 3), (13, 0), (0, 0), (3, 2), (11, 0), (7, 0), (3, 2), (107, 0), (19, 0), (173, 0), (41, 0), (3, 1), (7, 0), (3, 1), (13, 0), (11, 0), (17, 0), (659, 1), (3, 3), (7, 0), (7, 1), (3, 2), (89, 1), (0, 0), (3, 2), (29, 0), (7, 0), (13, 0), (3, 1), (3, 1), (109, 0), (3, 1), (3, 1), (7, 0), (3, 1), (3, 1), (3, 5), (11, 0), (3, 1), (3881, 1), (7, 0), (7, 1), (23, 0), (31, 0), (0, 0), (163, 0), (19, 0), (7, 0), (11, 0), (911, 1), (17, 0), (37, 0), (3, 1), (13, 0), (7, 0), (179, 0), (3, 1)]
    have hc : ∀ z ∈ rows.zipIdx 540, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 540 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b10 : block 10 := by
    let rows : List (ℕ × ℕ) := [(3, 2), (3, 1), (11, 0), (3, 2), (7, 0), (101, 0), (3, 4), (3, 1), (19, 0), (13, 0), (17, 0), (7, 0), (3, 2), (11, 0), (3, 1), (3, 3), (3, 1), (31, 0), (7, 0), (191, 0), (3, 1), (131, 0), (13, 0), (3, 1), (11, 0), (7, 0), (29, 0), (17, 0), (43, 0), (103, 0), (3, 2), (23, 0), (7, 0), (3, 4), (11, 1), (11, 0), (97, 0), (157, 0), (0, 0), (7, 0), (7, 1), (47, 0), (263, 0), (113, 0), (17, 0), (3, 2), (7, 0), (3, 1), (13, 0), (12983, 1), (61, 0), (3, 3), (3, 1), (7, 0), (23, 0), (29, 0), (71, 0), (11, 0), (13163, 1), (83, 0)]
    have hc : ∀ z ∈ rows.zipIdx 600, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 600 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b11 : block 11 := by
    let rows : List (ℕ × ℕ) := [(7, 0), (13, 0), (181, 0), (4421, 1), (3, 1), (19, 0), (0, 0), (7, 0), (11, 0), (59, 0), (137, 0), (43, 0), (79, 0), (3, 1), (7, 0), (3, 2), (41, 0), (23, 0), (17, 0), (11, 0), (61, 1), (7, 0), (109, 0), (73, 0), (19, 0), (3, 1), (3, 1), (13, 0), (7, 0), (7, 1), (11, 0), (3, 1), (3, 1), (223, 0), (3, 1), (7, 0), (139, 0), (269, 0), (199, 0), (53, 0), (13, 0), (11, 0), (7, 0), (19, 0), (3, 1), (37, 0), (101, 0), (3, 1), (3, 2), (7, 0), (31, 0), (61, 0), (11, 0), (13, 0), (43, 0), (3, 1), (7, 0), (41, 0), (3, 1), (211, 0)]
    have hc : ∀ z ∈ rows.zipIdx 660, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 660 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b12 : block 12 := by
    let rows : List (ℕ × ℕ) := [(89, 0), (14423, 1), (19, 0), (7, 0), (67, 0), (173, 0), (13, 0), (71, 0), (59, 0), (17, 0), (7, 0), (7, 1), (103, 0), (97, 0), (11, 0), (47, 0), (14723, 1), (7, 0), (283, 0), (13, 0), (3, 1), (19, 0), (29, 0), (257, 0), (7, 0), (11, 0), (17, 0), (3, 2), (3, 1), (3, 1), (3, 3), (7, 0), (13, 0), (3, 2), (3, 1), (11, 1), (11, 0), (43, 0), (7, 0), (3, 3), (19, 0), (241, 0), (3, 2), (17, 0), (107, 0), (7, 0), (3, 1), (11, 0), (3, 4), (23, 0), (3, 1), (29, 0), (7, 0), (3, 1), (3, 2), (167, 0), (3, 1), (179, 0), (11, 0), (7, 0)]
    have hc : ∀ z ∈ rows.zipIdx 720, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 720 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b13 : block 13 := by
    let rows : List (ℕ × ℕ) := [(17, 0), (17, 1), (47, 0), (3, 2), (3, 1), (41, 1), (7, 0), (59, 0), (271, 0), (11, 0), (3, 1), (13, 0), (23, 0), (7, 0), (157, 0), (19, 1), (15923, 1), (17, 0), (19, 0), (41, 0), (7, 0), (127, 0), (3, 1), (31, 0), (13, 0), (53, 0), (3, 1), (7, 0), (7, 1), (89, 0), (191, 0), (11, 0), (3, 1), (3, 3), (7, 0), (23, 0), (37, 0), (13, 0), (3, 1), (3, 2), (3, 1), (7, 0), (11, 0), (3, 1), (3, 1), (83, 0), (3, 1), (3, 1), (7, 0), (29, 0), (13, 0), (17, 0), (3, 1), (11, 0), (31, 0), (7, 0), (19, 0), (3, 2), (23, 0), (3, 1)]
    have hc : ∀ z ∈ rows.zipIdx 780, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 780 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b14 : block 14 := by
    let rows : List (ℕ × ℕ) := [(41, 0), (193, 0), (7, 0), (13, 0), (11, 0), (3, 1), (59, 0), (277, 0), (17, 0), (7, 0), (3, 1), (29, 1), (3, 2), (37, 0), (11, 1), (11, 0), (7, 0), (3, 1), (29, 0), (17183, 1), (233, 0), (23, 0), (307, 0), (7, 0), (3, 2), (17, 0), (11, 0), (3, 3), (3, 1), (13, 0), (7, 0), (107, 0), (3, 1), (3, 2), (19, 0), (3, 1), (47, 0), (7, 0), (3, 1), (3, 2), (29, 1), (41, 0), (13, 0), (131, 0), (7, 0), (7, 1), (43, 0), (29, 0), (11, 0), (17783, 1), (37, 0), (7, 0), (151, 0), (19, 0), (61, 0), (13, 0), (31, 0), (199, 0), (7, 0), (11, 0)]
    have hc : ∀ z ∈ rows.zipIdx 840, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 840 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b15 : block 15 := by
    let rows : List (ℕ × ℕ) := [(109, 0), (3, 1), (73, 0), (3, 5), (107, 1), (7, 0), (3, 2), (23, 0), (13, 0), (79, 0), (11, 0), (53, 0), (7, 0), (3, 1), (163, 0), (3, 2), (17, 0), (83, 1), (239, 0), (7, 0), (3, 1), (11, 0), (41, 0), (47, 0), (61, 1), (67, 0), (7, 0), (31, 0), (127, 0), (43, 0), (23, 0), (19, 0), (11, 0), (7, 0), (13, 0), (293, 0), (3, 2), (3, 1), (103, 0), (251, 0), (7, 0), (7, 1), (167, 0), (11, 0), (137, 0), (29, 0), (3, 1), (7, 0), (3, 3), (3, 1), (17, 0), (157, 0), (137, 1), (23, 0), (7, 0), (61, 0), (179, 0), (3, 4), (31, 0), (0, 0)]
    have hc : ∀ z ∈ rows.zipIdx 900, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 900 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b16 : block 16 := by
    let rows : List (ℕ × ℕ) := [(13, 0), (7, 0), (7, 1), (41, 0), (37, 0), (11, 0), (269, 0), (17, 0), (7, 0), (19, 0), (47, 0), (3, 1), (43, 0), (13, 0), (29, 0), (7, 0), (11, 0), (3, 1), (107, 0), (3, 1), (0, 0), (281, 0), (7, 0), (53, 2), (17, 0), (3, 1), (13, 0), (11, 0), (19, 0), (7, 0), (3, 2), (83, 0), (67, 0), (3, 3), (3, 1), (3, 1), (7, 0), (7, 2), (11, 0), (13, 0), (257, 0), (17, 0), (241, 0), (7, 0), (41, 0), (3, 2), (3, 1), (19, 0), (311, 0), (11, 0), (7, 0), (71, 0), (13, 0), (23, 1), (131, 0), (43, 0), (61, 0), (7, 0), (17, 0), (3, 1)]
    have hc : ∀ z ∈ rows.zipIdx 960, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 960 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b17 : block 17 := by
    let rows : List (ℕ × ℕ) := [(11, 0), (283, 0), (23, 0), (59, 0), (7, 0), (13, 0), (19, 0), (3, 1), (3, 1), (3, 3), (3, 1), (7, 0), (29, 0), (3, 1), (193, 0), (17, 0), (17, 1), (0, 0), (7, 0), (3, 1), (3, 1), (103, 0), (11, 0), (151, 0), (0, 0), (7, 0), (3, 1), (3, 3), (73, 0), (3, 1), (7001, 1), (13, 0), (7, 0), (11, 0), (29, 1), (127, 0), (3, 3), (3, 1), (43, 0), (7, 0), (3, 1), (29, 0), (197, 0), (3, 1), (11, 0), (3, 5), (7, 0), (79, 0), (23, 0), (17, 0), (53, 0), (173, 0), (41, 1), (7, 0), (83, 0), (11, 0), (89, 0), (13, 0), (21563, 1), (3, 1)]
    have hc : ∀ z ∈ rows.zipIdx 1020, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 1020 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b18 : block 18 := by
    let rows : List (ℕ × ℕ) := [(7, 0), (137, 0), (31, 0), (19, 0), (3, 1), (107, 0), (11, 0), (7, 0), (7, 1), (3, 2), (13, 0), (23, 0), (3, 4), (233, 0), (7, 0), (113, 0), (199, 0), (11, 0), (3, 2), (3, 1), (0, 0), (7, 0), (19, 0), (13, 0), (3, 2), (23, 1), (0, 0), (3, 2), (7, 0), (167, 0), (101, 0), (47, 0), (37, 0), (31, 0), (23, 0), (7, 0), (13, 0), (22343, 1), (109, 0), (11, 0), (17, 0), (19, 0), (7, 0), (53, 0), (277, 0), (3, 2), (67, 0), (41, 0), (331, 0), (7, 0), (11, 0), (149, 0), (3, 1), (131, 1), (0, 0), (179, 0), (7, 0), (17, 0), (61, 0), (223, 0)]
    have hc : ∀ z ∈ rows.zipIdx 1080, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 1080 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b19 : block 19 := by
    let rows : List (ℕ × ℕ) := [(19, 0), (11, 0), (13, 0), (7, 0), (31, 0), (131, 0), (79, 0), (3, 1), (29, 0), (37, 0), (7, 0), (7, 1), (11, 0), (71, 0), (17, 0), (13, 0), (3, 1), (7, 0), (47, 0), (19, 0), (23, 0), (3, 2), (3, 1), (11, 0), (7, 0), (89, 0), (83, 1), (227, 0), (13, 0), (307, 0), (3, 2), (7, 0), (7, 1), (11, 1), (11, 0), (31, 0), (53, 0), (29, 0), (7, 0), (7, 1), (23603, 1), (13, 0), (127, 0), (23, 0), (3, 1), (7, 0), (37, 0), (43, 0), (17, 0), (17, 1), (251, 0), (3, 3), (7, 0), (67, 0), (13, 0), (11, 1), (11, 0), (19, 0), (3, 1), (7, 0)]
    have hc : ∀ z ∈ rows.zipIdx 1140, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 1140 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b20 : block 20 := by
    let rows : List (ℕ × ℕ) := [(59, 0), (24023, 1), (3, 1), (3, 2), (229, 0), (17, 0), (7, 0), (11, 0), (113, 0), (41, 0), (3, 1), (101, 0), (3, 2), (7, 0), (367, 0), (0, 0), (19, 0), (3, 1), (11, 0), (3, 1), (7, 0), (3, 2), (17, 0), (37, 0), (71, 0), (79, 0), (3, 1), (7, 0), (293, 0), (11, 0), (43, 0), (24623, 1), (3, 1), (13, 0), (7, 0), (19, 0), (3, 3), (31, 0), (3, 1), (17, 0), (11, 0), (7, 0), (3, 2), (241, 0), (173, 0), (3, 3), (13, 0), (103, 0), (7, 0), (3, 1), (41, 0), (11, 0), (23, 0), (3, 1), (19, 0), (7, 0), (17, 0), (257, 0), (3, 1), (13, 0)]
    have hc : ∀ z ∈ rows.zipIdx 1200, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 1200 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b21 : block 21 := by
    let rows : List (ℕ × ℕ) := [(37, 0), (3, 1), (7, 0), (3, 3), (29, 0), (157, 0), (23, 1), (73, 0), (31, 0), (7, 0), (3, 1), (3, 1), (13, 0), (11, 0), (17, 1), (23, 0), (7, 0), (41, 1), (3, 2), (25583, 1), (149, 0), (3, 4), (53, 0), (7, 0), (11, 0), (13, 0), (29, 1), (3, 2), (25763, 1), (19, 1), (7, 0), (41, 0), (19, 0), (29, 0), (0, 0), (11, 0), (3, 2), (7, 0), (13, 0), (31, 0), (3, 1), (53, 1), (3, 2), (353, 0), (7, 0), (3, 2), (11, 0), (17, 0), (3, 5), (127, 0), (3, 1), (7, 0), (101, 0), (3, 1), (179, 0), (97, 0), (43, 0), (11, 0), (7, 0), (311, 0)]
    have hc : ∀ z ∈ rows.zipIdx 1260, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 1260 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b22 : block 22 := by
    let rows : List (ℕ × ℕ) := [(3, 2), (23, 0), (29, 0), (83, 0), (13, 0), (7, 0), (233, 0), (67, 0), (11, 0), (3, 2), (19, 0), (0, 0), (7, 0), (3, 1), (37, 0), (53, 0), (109, 0), (13, 0), (3, 2), (7, 0), (73, 0), (17, 0), (17, 1), (89, 0), (23, 0), (151, 0), (7, 0), (3, 2), (3, 1), (19, 0), (11, 0), (29, 0), (211, 0), (7, 0), (3, 1), (137, 0), (3, 2), (27143, 1), (17, 0), (43, 0), (7, 0), (11, 0), (223, 0), (13, 0), (313, 0), (3, 2), (71, 0), (7, 0), (19, 0), (3, 1), (0, 0), (37, 0), (11, 0), (41, 0), (7, 0), (17, 0), (13, 0), (59, 0), (3, 1), (359, 0)]
    have hc : ∀ z ∈ rows.zipIdx 1320, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 1320 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b23 : block 23 := by
    let rows : List (ℕ × ℕ) := [(29, 0), (7, 0), (61, 0), (11, 0), (3, 1), (3, 1), (181, 0), (19, 0), (7, 0), (13, 0), (23, 0), (139, 0), (17, 0), (47, 0), (11, 0), (7, 0), (239, 0), (389, 0), (3, 3), (27983, 1), (401, 0), (277, 0), (7, 0), (163, 0), (11, 1), (11, 0), (19, 0), (131, 0), (37, 0), (7, 0), (3, 2), (3, 1), (97, 0), (23, 0), (41, 0), (13, 0), (7, 0), (173, 0), (3, 1), (3, 2), (193, 0), (0, 0), (157, 0), (7, 0), (7, 1), (19, 0), (17, 0), (11, 0), (13, 0), (149, 0), (7, 0), (263, 0), (89, 0), (229, 0), (113, 0), (3, 1), (23, 0), (7, 0), (11, 0), (373, 0)]
    have hc : ∀ z ∈ rows.zipIdx 1380, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 1380 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b24 : block 24 := by
    let rows : List (ℕ × ℕ) := [(47, 0), (13, 0), (3, 1), (17, 0), (7, 0), (37, 0), (311, 1), (3, 1), (11, 1), (11, 0), (3, 1), (7, 0), (3, 3), (103, 0), (13, 0), (41, 0), (197, 0), (193, 1), (7, 0), (23, 0), (11, 0), (67, 0), (79, 0), (19, 0), (3, 2), (7, 0), (3, 1), (13, 0), (3, 1), (3, 1), (3, 6), (11, 0), (7, 0), (3, 2), (29483, 1), (3, 1), (307, 0), (17, 0), (3, 1), (7, 0), (13, 0), (11, 1), (11, 0), (29663, 1), (241, 0), (31, 0), (7, 0), (47, 0), (43, 0), (83, 0), (3, 1), (3, 2), (137, 0), (7, 0), (17, 0), (59, 0), (29, 0), (3, 4), (3, 1), (3, 1)]
    have hc : ∀ z ∈ rows.zipIdx 1440, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 1440 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b25 : block 25 := by
    let rows : List (ℕ × ℕ) := [(7, 0), (19, 0), (3, 1), (3, 2), (11, 0), (23, 0), (13, 0), (7, 0), (71, 0), (97, 0), (3, 1), (17, 0), (3, 2), (107, 0), (7, 0), (11, 0), (31, 0), (3, 1), (3, 2), (13, 0), (19, 0), (7, 0), (3, 1), (3, 1), (3, 4), (29, 0), (11, 0), (3, 2), (7, 0), (3, 1), (139, 0), (43, 0), (13, 0), (3, 3), (47, 0), (7, 0), (337, 0), (11, 0), (131, 0), (19, 0), (421, 0), (79, 0), (7, 0), (281, 0), (3, 1), (13, 0), (3, 1), (31, 0), (11, 0), (7, 0), (7, 1), (23, 0), (839, 1), (0, 0), (29, 0), (19, 1), (7, 0), (3, 2), (13, 0), (11, 0)]
    have hc : ∀ z ∈ rows.zipIdx 1500, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 1500 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have b26 : block 26 := by
    let rows : List (ℕ × ℕ) := [(3, 3), (31223, 1), (17, 0), (7, 0), (3, 1), (61, 0), (163, 0), (181, 0), (3, 1), (3, 3), (7, 0), (13, 0), (83, 0), (3, 1), (23, 0), (3, 2), (29, 1), (7, 0), (31, 0), (17, 0), (3, 1), (11, 0), (3, 1), (29, 0), (7, 0), (223, 0), (0, 0), (283, 0), (3, 1), (3, 1), (173, 0), (7, 0), (11, 0), (37, 0), (31883, 1), (67, 0), (17, 0), (13, 0), (7, 0), (3, 2), (53, 0), (271, 0), (3, 2), (11, 0), (3, 1), (7, 0), (97, 0), (3, 1), (3, 2), (31, 0), (13, 0), (397, 0), (7, 0), (17, 0), (11, 0), (19, 0), (0, 0), (43, 0), (32363, 1), (7, 0)]
    have hc : ∀ z ∈ rows.zipIdx 1560, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 1560 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  have tail : ∀ i : Fin 47, G (120 * (1620 + i.val) + 19) := by
    let rows : List (ℕ × ℕ) := [(23, 0), (227, 0), (32443, 1), (13, 0), (3, 1), (11, 0), (7, 0), (3, 1), (47, 0), (137, 0), (17, 0), (3, 1), (73, 0), (7, 0), (19, 0), (239, 0), (11, 0), (3, 1), (3, 2), (3, 1), (7, 0), (29, 0), (3, 1), (23, 0), (3, 2), (3, 1), (3, 1), (7, 0), (17, 1), (13, 0), (71, 0), (3, 1), (3, 1), (19, 0), (7, 0), (83, 0), (353, 0), (3, 1), (11, 0), (103, 0), (41, 0), (7, 0), (13, 0), (109, 0), (17, 0), (3, 2), (23, 0)]
    have hc : ∀ z ∈ rows.zipIdx 1620, Guard (120 * z.2 + 19) z.1 := by
      dsimp only [rows, Guard]
      decide +kernel
    intro i
    exact page 1620 rows hc i.val (by simpa only [rows, List.length_cons, List.length_nil] using i.isLt)
  let j := p / 120
  have hpform : p = 120 * j + 19 := by dsimp [j]; omega
  have hG : G p := by
    rw [hpform]
    by_cases h : j < 1620
    · have hall (k : Fin 27) : block k.val := by fin_cases k <;> assumption
      have hk : j / 60 < 27 := by omega
      have hi : j % 60 < 60 := Nat.mod_lt _ (by decide)
      have hh := hall ⟨j / 60, hk⟩ ⟨j % 60, hi⟩
      have heq : 60 * (j / 60) + j % 60 = j := by omega
      simpa only [heq] using hh
    · have hi : j - 1620 < 47 := by omega
      have heq : 1620 + (j - 1620) = j := by omega
      simpa only [heq] using tail ⟨j - 1620, hi⟩
  exact hG.resolve_left (not_not_intro hp)

-- Lucas certificate for the Wagstaff prime (2^61+1)/3.
lemma prime_768614336404564651 : Nat.Prime 768614336404564651 := by
  refine lucas_primality 768614336404564651 (3 : ZMod 768614336404564651) (by reduce_mod_char) (fun q hq hd => ?_)
  have e : 768614336404564651 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 2, 7 ^ 1, 11 ^ 1, 13 ^ 1, 31 ^ 1, 41 ^ 1, 61 ^ 1, 151 ^ 1, 331 ^ 1, 1321 ^ 1].prod := by norm_num
  rw [e] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxHeartbeats 2400000 in
lemma endpoint_gt_200000 {a e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ q ∈ P, (q + 1) =
         2 ^ (a + 1) * 5 ^ e * ∏ q ∈ P, q)
    (ha : Odd a) (hdiv : ∀ d, d ∣ a → d % 6 = 1) (h14 : a % 14 ≠ 7)
    (hpP : p ∈ P) (hpD : p ∣ 2 ^ a + 1) (hpM : p % 120 = 19) : 200000 < p := by
  by_contra! hsmall
  obtain ⟨closed, mem, _, noOverlap, _, noSquare, _, _⟩ := facts hP (hK5 e) E
  have hA := Nat.odd_iff.mp ha
  have h3 := three_dvd_two_pow_add_one hA
  have descend (q t : ℕ) (hq : t ∈ P) (ht : q.Prime) (hne : q ≠ 2 ∧ q ≠ 5)
      (hdt : q ∣ t + 1) : q ∈ P := closed q ht hne.1 (by simpa using hne.2) t hq hdt
  have bad (q : ℕ) (hq : q ∈ P) (h : 3 ∣ q + 1) : False :=
    noOverlap 3 Nat.prime_three (by decide) (by decide) h3 q hq h
  have born (d q : ℕ) (hd : d ∣ a) (hq : q.Prime) (hne : q ≠ 2 ∧ q ≠ 5)
      (h : q ∣ 2 ^ d + 1) : q ∈ P :=
    mem q hq hne.1 (by simpa using hne.2) (h.trans (tpd (mod_of_dvd_odd hd hA)))
  have banned (d : ℕ) (hs : d ∈ ([19, 61, 193, 367, 1621, 2221, 32443] : List ℕ)) : ¬ d ∣ a := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro hd
      have m174763 := born 19 174763 hd (by norm_num) (by decide) (by decide +kernel)
      have m43691 := descend 43691 174763 m174763 (by norm_num) (by decide) (by decide)
      exact bad 43691 m43691 (by decide)
    · intro hd
      have m768614336404564651 := born 61 768614336404564651 hd prime_768614336404564651 (by decide) (by decide +kernel)
      have m2833 := descend 2833 768614336404564651 m768614336404564651 (by norm_num) (by decide) (by decide)
      have m109 := descend 109 2833 m2833 (by norm_num) (by decide) (by decide)
      have m11 := descend 11 109 m109 (by norm_num) (by decide) (by decide)
      exact bad 11 m11 (by decide)
    · intro hd
      have m6563 := born 193 6563 hd (by norm_num) (by decide) (by decide +kernel)
      exact bad 6563 m6563 (by decide)
    · intro hd
      have m2203 := born 367 2203 hd (by norm_num) (by decide) (by decide +kernel)
      have m29 := descend 29 2203 m2203 (by norm_num) (by decide) (by decide)
      exact bad 29 m29 (by decide)
    · intro hd
      have m2995609 := born 1621 2995609 hd (by norm_num) (by decide) (by decide +kernel)
      have m463 := descend 463 2995609 m2995609 (by norm_num) (by decide) (by decide)
      have m29 := descend 29 463 m463 (by norm_num) (by decide) (by decide)
      exact bad 29 m29 (by decide)
    · intro hd
      have m1745707 := born 2221 1745707 hd (by norm_num) (by decide) (by decide +kernel)
      have m436427 := descend 436427 1745707 m1745707 (by norm_num) (by decide) (by decide)
      exact bad 436427 m436427 (by decide)
    · intro hd
      have m778633 := born 32443 778633 hd (by norm_num) (by decide) (by decide +kernel)
      have m17 := descend 17 778633 m778633 (by norm_num) (by decide) (by decide)
      exact bad 17 m17 (by decide)
  rcases finite_screen p (hP _ hpP).1 hpM hsmall with hlist | ⟨r, k, s, hr, hr2, hrbad, heq, hpower⟩
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have m17 := descend 17 1699 hpP (by norm_num) (by decide) (by decide)
      exact bad 17 m17 (by decide)
    · have m661 := descend 661 13219 hpP (by norm_num) (by decide) (by decide)
      have m331 := descend 331 661 m661 (by norm_num) (by decide) (by decide)
      have m83 := descend 83 331 m331 (by norm_num) (by decide) (by decide)
      exact bad 83 m83 (by decide)
    · have m919 := descend 919 18379 hpP (by norm_num) (by decide) (by decide)
      have m23 := descend 23 919 m919 (by norm_num) (by decide) (by decide)
      exact bad 23 m23 (by decide)
    · have m43 := descend 43 21499 hpP (by norm_num) (by decide) (by decide)
      have m11 := descend 11 43 m43 (by norm_num) (by decide) (by decide)
      exact bad 11 m11 (by decide)
    · exact noSquare 43 (by norm_num) (by decide) (by decide) 36979 hpP (by decide)
    · have m2389 := descend 2389 47779 hpP (by norm_num) (by decide) (by decide)
      have m239 := descend 239 2389 m2389 (by norm_num) (by decide) (by decide)
      exact bad 239 m239 (by decide)
    · exact noSquare 53 (by norm_num) (by decide) (by decide) 56179 hpP (by decide)
    · have m11 := descend 11 61819 hpP (by norm_num) (by decide) (by decide)
      exact bad 11 m11 (by decide)
    · have m3271 := descend 3271 65419 hpP (by norm_num) (by decide) (by decide)
      have m409 := descend 409 3271 m3271 (by norm_num) (by decide) (by decide)
      have m41 := descend 41 409 m409 (by norm_num) (by decide) (by decide)
      exact bad 41 m41 (by decide)
    · have m43 := descend 43 67939 hpP (by norm_num) (by decide) (by decide)
      have m11 := descend 11 43 m43 (by norm_num) (by decide) (by decide)
      exact bad 11 m11 (by decide)
    · have m271 := descend 271 70459 hpP (by norm_num) (by decide) (by decide)
      have m17 := descend 17 271 m271 (by norm_num) (by decide) (by decide)
      exact bad 17 m17 (by decide)
    · have m547 := descend 547 76579 hpP (by norm_num) (by decide) (by decide)
      have m137 := descend 137 547 m547 (by norm_num) (by decide) (by decide)
      exact bad 137 m137 (by decide)
    · have m571 := descend 571 79939 hpP (by norm_num) (by decide) (by decide)
      have m11 := descend 11 571 m571 (by norm_num) (by decide) (by decide)
      exact bad 11 m11 (by decide)
    · have m1151 := descend 1151 115099 hpP (by norm_num) (by decide) (by decide)
      exact bad 1151 m1151 (by decide)
    · have m5881 := descend 5881 117619 hpP (by norm_num) (by decide) (by decide)
      have m17 := descend 17 5881 m5881 (by norm_num) (by decide) (by decide)
      exact bad 17 m17 (by decide)
    · exact noSquare 7 (by norm_num) (by decide) (by decide) 124459 hpP (by decide)
    · have m179 := descend 179 125299 hpP (by norm_num) (by decide) (by decide)
      exact bad 179 m179 (by decide)
    · have m23 := descend 23 132019 hpP (by norm_num) (by decide) (by decide)
      exact bad 23 m23 (by decide)
    · have m6637 := descend 6637 132739 hpP (by norm_num) (by decide) (by decide)
      have m3319 := descend 3319 6637 m6637 (by norm_num) (by decide) (by decide)
      have m83 := descend 83 3319 m3319 (by norm_num) (by decide) (by decide)
      exact bad 83 m83 (by decide)
    · have m1361 := descend 1361 136099 hpP (by norm_num) (by decide) (by decide)
      exact bad 1361 m1361 (by decide)
    · have m23 := descend 23 145819 hpP (by norm_num) (by decide) (by decide)
      exact bad 23 m23 (by decide)
    · have m1553 := descend 1553 155299 hpP (by norm_num) (by decide) (by decide)
      exact bad 1553 m1553 (by decide)
    · exact noSquare 7 (by norm_num) (by decide) (by decide) 159739 hpP (by decide)
    · have m8221 := descend 8221 164419 hpP (by norm_num) (by decide) (by decide)
      have m4111 := descend 4111 8221 m8221 (by norm_num) (by decide) (by decide)
      have m257 := descend 257 4111 m4111 (by norm_num) (by decide) (by decide)
      exact bad 257 m257 (by decide)
    · have m8527 := descend 8527 170539 hpP (by norm_num) (by decide) (by decide)
      have m41 := descend 41 8527 m8527 (by norm_num) (by decide) (by decide)
      exact bad 41 m41 (by decide)
    · have m9319 := descend 9319 186379 hpP (by norm_num) (by decide) (by decide)
      have m233 := descend 233 9319 m9319 (by norm_num) (by decide) (by decide)
      exact bad 233 m233 (by decide)
    · have m307 := descend 307 190339 hpP (by norm_num) (by decide) (by decide)
      have m11 := descend 11 307 m307 (by norm_num) (by decide) (by decide)
      exact bad 11 m11 (by decide)
    · have m9697 := descend 9697 193939 hpP (by norm_num) (by decide) (by decide)
      have m373 := descend 373 9697 m9697 (by norm_num) (by decide) (by decide)
      have m11 := descend 11 373 m373 (by norm_num) (by decide) (by decide)
      exact bad 11 m11 (by decide)
  · have rd := force_index (hP _ hpP).1 (hP _ hpP).2 hpD hr hr2 heq hpower
    rcases hrbad with hr6 | rfl | hb
    · exact hr6 (hdiv _ rd)
    · exact h14 (mod_of_dvd_odd rd hA)
    · exact banned r hb rd

end OddFiveEndpointSieve

namespace OddFiveCompanion

lemma prime_pair {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) (h14 : padicValNat 2 n % 14 ≠ 7)
    (hq : q.Prime)
    (hq6 : q % 6 = 1) (hqa : q ∣ padicValNat 2 n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ p ∣ 2 ^ q + 1 ∧ r ∣ 2 ^ q + 1 ∧
      p % 120 = 19 ∧ 200000 < p ∧ r % 8 = 1 ∧ r % 5 ≠ 1 ∧
      orderOf (2 : ZMod p) = 2 * q ∧ orderOf (2 : ZMod r) = 2 * q := by
  obtain ⟨hP, _, E⟩ := OddFiveStructure.odd_balance hn hs
  have qodd : Odd q := Nat.odd_iff.mpr (by omega)
  have qlarge : 3 ≤ q := by have := hq.two_le; omega
  obtain ⟨p, hp, hpP, hpd, hp120⟩ := OddFiveEndpoint.witness_of_divisor hP E ha hqa qlarge hq6
  have hplarge := OddFiveEndpointSieve.endpoint_gt_200000 hP E ha hd h14 hpP
    (hpd.trans (OddFiveEndpoint.pow_add_one_dvd_of_dvd ha hqa)) hp120
  have classes : ∀ r : ℕ, r.Prime → r ∣ 2 ^ q + 1 → r ≠ 3 →
      r % 8 = 1 ∨ r % 40 = 19 := by
    intro r hr hrd hr3
    rcases OddFiveEndpoint.o25_prime_dvd_two_pow_odd_add_one hr qodd hrd with h | h
    · exact Or.inl h
    · have h120 := (OddFiveEndpoint.endpoint_residue hP E ha hqa hr hrd hr3 h).2
      exact Or.inr (by omega)
  obtain ⟨r, hr, hrd, hr8, hr5⟩ := companion qodd qlarge
    (OddFiveEndpoint.o25_not_nine_dvd_two_pow_add_one (by omega)) classes
  exact ⟨p, r, hp, hr, by omega, hpd, hrd, hp120, hplarge, hr8, hr5,
    OddFiveEndpoint.order_at_prime_index hq hp (by omega) hpd,
    OddFiveEndpoint.order_at_prime_index hq hr (by omega) hrd⟩

end OddFiveCompanion

-- Adapted from the geometric strip estimate and finite table of @Pixelstorm44
-- in the merged sibling reduction ending H3.R1.H2.R1.H2.R3.
namespace OMA.GrahamTailLarge

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open Finset

theorem smoothStrip {L : Finset ℕ} {v J : ℕ} (hJ : 4 ≤ v * 5^J)
    (form : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ J ≤ j ∧ q+1 = 2^k * (v * 5^j)) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((v : ℚ)*5^J) / ((v : ℚ)*5^J-3) := by
  classical
  choose! K I spec using form
  have big (q) (hq : q ∈ L) : 4 ≤ v * 5 ^ I q :=
    hJ.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by decide) (spec q hq).2.1))
  rw [← Finset.prod_fiberwise_of_maps_to (g := I) (t := L.image I)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have fiber (j) (hj : j ∈ L.image I) :
      ∏ q ∈ L.filter (fun q => I q = j), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((v : ℚ)*5^j) / ((v : ℚ)*5^j-2) := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    have est := fiber_bound (u := v * 5^I q) (by have := big q hq; omega)
      (L.filter (fun p => I p = I q)) (fun p hp => by
        obtain ⟨hpL,he⟩ := Finset.mem_filter.mp hp
        exact ⟨K p,(spec p hpL).1, he ▸ (spec p hpL).2.2⟩)
    simpa using est
  apply (Finset.prod_le_prod (fun j hj => Finset.prod_nonneg fun q hq => ?_) fiber).trans
  · have hg := geom_bound (z := 5) (c := 2) (v := v) (by decide) _ (L.image I) J rfl hJ
      (fun j hj => by obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj; exact (spec q hq).2.1)
    norm_num at hg ⊢
    exact hg
  · have hqL := (Finset.mem_filter.mp hq).1
    have h1 := spec q hqL
    have h2 := big q hqL
    have h3 : 1 ≤ 2^K q := Nat.one_le_pow _ _ (by decide)
    have h4 := Nat.mul_le_mul_right (v*5^I q) h3
    exact B_nonneg (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem smallSmooth {q k j : ℕ} (hq : q.Prime) (_h5 : q ≠ 5) (_hk : 1 ≤ k)
    (hk' : k ≤ 13) (hj : j < 7) (he : q+1 = 2^k*5^j) : q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ) := by
  let listed : List ℕ := [3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999]
  let witnesses : List ℕ := [2,3,7,11,17,19,23,29,31,79,263,719,2411,7937]
  have cert : ∀ k : Fin 14, ∀ j : Fin 7,
      let p := 2^k.val*5^j.val-1
      p ∈ listed ∨ p ≤ 1 ∨ witnesses.any (fun r => 1 < r && r < p && p % r == 0) := by
    decide +kernel
  have eq : 2^k*5^j-1 = q := by omega
  have h := cert ⟨k,by omega⟩ ⟨j,hj⟩
  change 2^k*5^j-1 ∈ listed ∨ _ at h
  simp only [eq] at h
  rcases h with h|h|h
  · simpa only [listed, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using h
  · have := hq.two_le; omega
  · obtain ⟨r,_,hr⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hr.2) with h | h <;> omega

theorem headTail {P L : Finset ℕ} (hLP : L ⊆ P)
    (hp : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (form : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ q+1 = 2^k * 5^j)
    (β : ℕ → ℚ) (hb : ∀ q ∈ L, 1 ≤ β q ∧ β q ≤ (((q : ℚ) + 1) / ((q : ℚ) - 1)))
    (hall : ∀ q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ), 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ (∏ q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ).filter (· ∈ P), β q) * (8192/8189) * (78125/78122) := by
  classical
  choose! K I spec using form
  let A := L.filter (fun q => I q < 7)
  let B := A.filter (fun q => K q ≤ 13)
  have bh : B ⊆ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ).filter (· ∈ P) := by
    intro q hq
    obtain ⟨ha,hk⟩ := Finset.mem_filter.mp (show q ∈ A.filter _ from hq)
    obtain ⟨hl,hj⟩ := Finset.mem_filter.mp (show q ∈ L.filter _ from ha)
    exact Finset.mem_filter.mpr ⟨smallSmooth (hp q hl).1 (hp q hl).2.2
      (spec q hl).1 hk hj (spec q hl).2,(hLP hl)⟩
  have bEst := Finset.prod_le_prod_of_subset_of_one_le (f := β) bh
    (fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp (bh hq)).1))
    (fun q hq _ => hall q (Finset.mem_filter.mp hq).1)
  have est {T : Finset ℕ} (hT : T ⊆ L) : ∏ q ∈ T, β q ≤ ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_le_prod (fun q hq => (zero_le_one.trans (hb q (hT hq)).1)) (fun q hq => (hb q (hT hq)).2)
  have stripK : ∏ q ∈ A.filter (fun q => ¬ K q ≤ 13), β q ≤ 8192/8189 := by
    apply (est ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
    have h := smoothStrip (L := A.filter (fun q => ¬ K q ≤ 13)) (v:=8192) (J:=0) (by decide)
      (fun q hq => by
        obtain ⟨ha,hk⟩ := Finset.mem_filter.mp hq
        have hl := (Finset.mem_filter.mp (show q ∈ L.filter _ from ha)).1
        refine ⟨K q-13,I q,by omega,Nat.zero_le _,?_⟩
        rw [(spec q hl).2]
        have ek : K q = (K q - 13) + 13 := by omega
        conv_lhs => rw [ek, pow_add]
        ring)
    norm_num at h ⊢
    exact h
  have stripJ : ∏ q ∈ L.filter (fun q => ¬ I q < 7), β q ≤ 78125/78122 := by
    apply (est (Finset.filter_subset _ _)).trans
    have h := smoothStrip (L := L.filter (fun q => ¬ I q < 7)) (v:=1) (J:=7) (by decide)
      (fun q hq => by
        obtain ⟨hl,hj⟩ := Finset.mem_filter.mp hq
        exact ⟨K q,I q,(spec q hl).1,by omega,by simpa using (spec q hl).2⟩)
    norm_num at h ⊢
    exact h
  have nn {T : Finset ℕ} (hT : T ⊆ L) : 0 ≤ ∏ q ∈ T, β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hb q (hT hq)).1
  have headnn : 0 ≤ ∏ q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ).filter (· ∈ P), β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp hq).1)
  have s1 := Finset.prod_filter_mul_prod_filter_not L (fun q => I q < 7) β
  have s2 := Finset.prod_filter_mul_prod_filter_not A (fun q => K q ≤ 13) β
  change (∏ q ∈ B, β q) * _ = ∏ q ∈ A, β q at s2
  change (∏ q ∈ A, β q) * _ = _ at s1
  rw [← s1, ← s2]
  exact mul_le_mul (mul_le_mul bEst stripK (nn ((Finset.filter_subset _ _).trans
    (Finset.filter_subset _ _))) headnn) stripJ (nn (Finset.filter_subset _ _)) (by positivity)

end OMA.GrahamTailLarge

namespace OMA.OddFive

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B B_anti two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem forcedFour {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : 6 ≤ n.factorization 5) (ha : 12 ≤ padicValNat 2 n)
    (ho : Odd (padicValNat 2 n)) : 79 ∣ n ∧ 127 ∣ n ∧ 199 ∣ n ∧ 499 ∣ n := by
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).erase 5
  obtain ⟨hP, h5, E⟩ := OddFiveStructure.odd_balance hn hs
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at hP
  change 5 ∉ P at h5
  change (2^a + 1) * (1 + 5^e) * ∏ p ∈ P, (p+1) =
    2^(a+1) * 5^e * ∏ p ∈ P, p at E
  obtain ⟨_, stop, residues⟩ := OddFiveStructure.three_budget hP E ho
  let R : List ℕ := [3,7,13,19,31,37,61,73,79,103,127,157,181,199,313,397,487,499,823,853,997,1021,1249,1279,1447,1459,1777,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,6823]
  let A : Finset ℕ := {3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999}
  let W := fun q : ℕ => ((q:ℚ)+1)/(q-1)
  let u := fun q : ℕ => 1+1/(q:ℚ)
  let entries : List (ℕ × ℚ) := [(3,4/3),(7,1244347/1000000),(13,1088803/1000000),(19,548617/500000),(31,32861/31250),(37,260593/250000),(61,1018691/1000000),(73,1014941/1000000),(79,255719/250000),(103,1011031/1000000),(127,252131/250000),(157,101009/100000),(181,251563/250000),(199,12599/12500),(313,1003697/1000000),(397,3134/3125),(487,50113/50000),(499,501793/500000),(823,1001309/1000000),(853,1001357/1000000),(997,500789/500000),(1021,40049/40000),(1249,1000881/1000000),(1279,50071/50000),(1447,1000723/1000000),(1459,200209/200000),(1777,250161/250000),(1993,500287/500000),(1999,500313/500000),(2503,2001/2000),(2539,1000607/1000000),(2557,1000637/1000000),(2917,1000359/1000000),(4999,1000211/1000000),(5077,1000213/1000000),(5113,200049/200000),(5119,500103/500000),(6823,125023/125000)]
  let b := fun q : ℕ => if q ∈ R then (entries.lookup q).getD 1 else W q
  have rows : ∀ q ∈ R, u q ≤ b q ∧ b q ≤ W q := by
    decide +kernel
  have weights {q : ℕ} (hq : 2 ≤ q) : u q ≤ b q ∧ b q ≤ W q := by
    by_cases h : q ∈ R
    · exact rows q h
    · simpa only [b, if_neg h] using And.intro (one_add_le_B hq) (le_refl (W q))
  let caps : List (ℕ × ℕ) := [(3,2),(7,8),(13,20),(19,8),(31,8),(37,8),(61,20),(73,26),(79,8),(103,20),(127,26),(157,8),(181,20),(199,8),(313,14),(397,20),(487,26),(499,8),(823,32),(853,14),(997,8),(1021,14),(1249,26),(1279,8),(1447,50),(1459,8),(1777,20),(1993,20),(1999,14),(2503,14),(2539,8),(2557,8),(2917,50),(4999,44),(5077,32),(5113,14),(5119,44),(6823,14)]
  let cap := fun q : ℕ => (caps.lookup q).getD 51
  let witnesses : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,59,97,107,109,149,227,269,347]
  have limits : ∀ q ∈ R, 2 ≤ cap q ∧ cap q ≤ 51 := by decide +kernel
  have edges : ∀ q ∈ R, q ≠ 3 →
      u q * W (cap q*q-1) ≤ b q ∧
      ∀ i : Fin 9, 6*i.val+2 < cap q →
        let p := q*(6*i.val+2)-1
        u q * b p ≤ b q ∨ witnesses.any (fun d => 1 < d && d < p && p % d == 0) := by
    decide +kernel
  have hall : ∀ q ∈ A, 1 ≤ b q := by
    decide +kernel
  have num : ∀ t ∈ ({79,127,199,499} : Finset ℕ),
      ((4097/4096)*(10001/10000):ℚ) *
        (((∏ q ∈ A.erase t, b q)*(8192/8189))*(78125/78122)) < 2 := by
    decide +kernel
  have edge {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
      (hne : b c ≠ W c) : u c * b p ≤ b c := by
    have inc : c ∈ R := by by_contra h; exact hne (by simp [b,h])
    have nc : c ≠ 3 := fun h => stop p hp (h ▸ hd)
    have cp := (hP c hc).1
    have pp := (hP p hp).1
    have dbl := two_mul_le cp (hP c hc).2 pp (hP p hp).2 hd
    have np : p ≠ 3 := by intro h; have := cp.two_le; have := (hP c hc).2; omega
    obtain ⟨k,hk⟩ := hd
    have u0 : 0 ≤ u c := by dsimp [u]; positivity
    have hcap := limits c inc
    by_cases high : cap c ≤ k
    · have big : cap c*c-1 ≤ p := by
        have := Nat.mul_le_mul_left c high
        rw [Nat.mul_comm (cap c) c]
        omega
      have hcc : 2 ≤ cap c*c-1 := by
        have step := Nat.mul_le_mul (show 2 ≤ cap c from hcap.1) cp.two_le
        omega
      have hw := (weights pp.two_le).2.trans (B_anti hcc big)
      exact (mul_le_mul_of_nonneg_left hw u0).trans (edges c inc nc).1
    · have k2 : 2 ≤ k := by
        by_contra! small
        have := Nat.mul_le_mul_left c (show k ≤ 1 by omega)
        simp only [Nat.mul_one] at this
        have := cp.two_le
        omega
      have eq : c*k-1=p := by omega
      have q2 := (hP c hc).1.odd_of_ne_two (hP c hc).2
      have p2 := (hP p hp).1.odd_of_ne_two (hP p hp).2
      have hpar := congrArg (fun z : ℕ => z%2) hk
      have hmod := congrArg (fun z : ℕ => z%3) hk
      change (p+1)%2=(c*k)%2 at hpar
      change (p+1)%3=(c*k)%3 at hmod
      rw [Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp p2, Nat.odd_iff.mp q2] at hpar
      rw [Nat.add_mod, Nat.mul_mod, residues p hp np, residues c hc nc] at hmod
      simp at hpar hmod
      have ik : k = 6*((k-2)/6)+2 := by omega
      let i : Fin 9 := ⟨(k-2)/6, by omega⟩
      have ie : 6*i.val+2=k := ik.symm
      have ed := (edges c inc nc).2 i (by rw [ie]; omega)
      simp only [ie, eq] at ed
      rcases ed with done_edge | witness
      · exact done_edge
      · obtain ⟨d,_,hd⟩ := List.any_eq_true.mp witness
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hd
        rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero hd.2) with h | h <;> omega
  obtain ⟨L,hLP,leaves,hmain⟩ := master_gen hP (hK5 e) (by positivity) E b
    (fun p hp => weights (hP p hp).1.two_le)
    (fun p hp c hc hd _ hne => edge hp hc hd hne)
  have shape (q : ℕ) (hq : q ∈ L) : ∃ i j : ℕ, 1 ≤ i ∧ q+1 = 2^i*5^j := by
    have hp := hP q (hLP hq)
    by_cases h : q = 3
    · exact ⟨2,0,by decide,by norm_num [h]⟩
    · obtain ⟨i,j,hi,_,hij⟩ := OddFiveStructure.root_shape hp.1 hp.2 (residues q (hLP hq) h)
        (fun c hc hc2 hd => Finset.mem_singleton.mp (leaves q hq c hc hc2 hd))
      exact ⟨i,j,hi,hij⟩
  have b1 {q : ℕ} (hq : q ∈ P) : 1 ≤ b q :=
    (show 1 ≤ u q from le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(q:ℚ))).trans (weights (hP q hq).1.two_le).1
  have bound := GrahamTailLarge.headTail hLP
    (fun q h => ⟨(hP q (hLP h)).1,(hP q (hLP h)).2,fun heq => h5 (heq ▸ hLP h)⟩)
    shape b (fun q h => ⟨b1 (hLP h),(weights (hP q (hLP h)).1.two_le).2⟩) hall
  have two : 1+1/(2:ℚ)^a ≤ 4097/4096 := by
    have lim : (4096:ℚ) ≤ 2^a := pow_le_pow_right₀ (a:=(2:ℚ)) (by norm_num) ha
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<4096) lim]
  have five : ((1+5^e : ℕ) : ℚ) / ((5^e : ℕ) : ℚ) ≤ 10001/10000 := by
    have lim := Nat.pow_le_pow_right (by decide : 0<5) (show 6 ≤ e from he)
    have lim' : (10000:ℚ) ≤ (5^e : ℕ) := by exact_mod_cast (show 10000 ≤ 5^e by norm_num at lim; omega)
    push_cast at lim' ⊢
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have nn : 0 ≤ ∏ q ∈ L, b q := Finset.prod_nonneg fun q h => zero_le_one.trans (b1 (hLP h))
  have need := hmain.trans (mul_le_mul (mul_le_mul two five (by positivity) (by norm_num))
    bound nn (by norm_num))
  have force (t : ℕ) (ht : t ∈ ({79,127,199,499} : Finset ℕ)) : t ∣ n := by
    by_contra h
    have nt : t ∉ P := fun hm => h (Nat.mem_primeFactors.mp
      (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2).2.1
    have drop : ∏ q ∈ A.filter (· ∈ P), b q ≤ ∏ q ∈ A.erase t, b q := by
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro q hq
        obtain ⟨hqA,hqP⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_erase.mpr ⟨fun heq => nt (heq ▸ hqP),hqA⟩
      · exact fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp hq).1)
      · exact fun q hq _ => hall q (Finset.mem_erase.mp hq).2
    change 2 ≤ ((4097/4096)*(10001/10000):ℚ)*
      (((∏ q ∈ A.filter (· ∈ P), b q)*(8192/8189))*(78125/78122)) at need
    linarith [num t ht]
  exact ⟨force 79 (by decide),force 127 (by decide),force 199 (by decide),force 499 (by decide)⟩

end OMA.OddFive

namespace FivePrimePower

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)

-- Kilian's prime_layer (823091b487) and the Progren/adammcarter quotient
-- argument in Erdos1052.R2.H2.R5 give the prime-power order calculation.
theorem layer_factors {q : ℕ} (hq : q.Prime) (hodd : Odd q) (h3 : q ≠ 3) (j : ℕ) :
    ∃ C : ℕ, 1 < C ∧ 2 ^ (q ^ (j + 1)) + 1 = (2 ^ (q ^ j) + 1) * C ∧
      ∀ r : ℕ, r.Prime → r ∣ C →
        r ∣ 2 ^ (q ^ (j + 1)) + 1 ∧ orderOf (2 : ZMod r) = 2 * q ^ (j + 1) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨C, hC, hmod⟩ := exists_quot_mod (z := 2 ^ (q ^ j)) hodd
  have heq : (2 : ℕ) ^ (q ^ (j + 1)) + 1 = (2 ^ (q ^ j) + 1) * C := by
    rw [pow_succ q j, pow_mul]
    exact (Nat.add_comm _ _).trans hC
  have hb : 1 < (2 : ℕ) ^ (q ^ j) := one_lt_pow₀ (by decide) (pow_ne_zero _ hq.ne_zero)
  have hg : (2 : ℕ) ^ (q ^ j) < (2 ^ (q ^ j)) ^ q := by
    simpa using (pow_lt_pow_right₀ hb hq.one_lt : (2 ^ (q ^ j)) ^ 1 < _)
  have hCpos : 1 < C := by
    by_contra! h
    have h01 : C = 0 ∨ C = 1 := by omega
    rcases h01 with rfl | rfl <;> simp at hC <;> omega
  refine ⟨C, hCpos, heq, ?_⟩
  intro r hr hrC
  have hnew : r ∣ 2 ^ (q ^ (j + 1)) + 1 := by
    rw [heq]
    exact hrC.mul_left _
  have hold : ¬ r ∣ 2 ^ (q ^ j) + 1 := by
    intro h
    have hCq : C % r = q % r := Nat.ModEq.of_dvd h hmod
    have hrq : r ∣ q :=
      Nat.dvd_of_mod_eq_zero (hCq.symm.trans (Nat.mod_eq_zero_of_dvd hrC))
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at hz
    rw [ZMod.pow_card_pow] at hz
    have hdiv : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).1 (by push_cast; linear_combination hz)
    exact h3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hdiv)
  have hiff (k : ℕ) : (-2 : ZMod r) ^ (q ^ k) = 1 ↔ r ∣ 2 ^ (q ^ k) + 1 := by
    rw [Odd.neg_pow (hodd.pow (n := k)), ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ (2 : ℕ) ^ (q ^ (j + 1)) := dvd_pow_self 2 (pow_ne_zero _ hq.ne_zero)
    exact absurd ((Nat.dvd_add_right h2).mp hnew) (by decide)
  let : Fact r.Prime := ⟨hr⟩
  have hn : orderOf (-2 : ZMod r) = q ^ (j + 1) :=
    orderOf_eq_prime_pow (fun h => hold ((hiff j).1 h)) ((hiff (j + 1)).2 hnew)
  have hminus : orderOf (-1 : ZMod r) = 2 := by
    rw [orderOf_neg_one, ringChar.eq (ZMod r) r, if_neg hr2]
  have hcop : (orderOf (-1 : ZMod r)).Coprime (orderOf (-2 : ZMod r)) := by
    rw [hminus, hn]
    exact (hodd.pow (n := j + 1)).coprime_two_left
  have horder := (Commute.all (-1 : ZMod r) (-2 : ZMod r)).orderOf_mul_eq_mul_orderOf_of_coprime hcop
  exact ⟨hnew, by simpa only [neg_mul_neg, one_mul, hminus, hn] using horder⟩

-- The nonresidue descent follows Denyven's argument in commit 4c31c75d32.
theorem nonresidue_factor {a b : ℕ} (h : (a*b)%5 = 2 ∨ (a*b)%5 = 3) :
    (a%5 = 2 ∨ a%5 = 3) ∨ (b%5 = 2 ∨ b%5 = 3) := by
  by_cases ra : a%5 = 2 ∨ a%5 = 3
  · exact Or.inl ra
  right
  by_contra rb
  have ha : a%5 = 0 ∨ a%5 = 1 ∨ a%5 = 4 := by omega
  have hb : b%5 = 0 ∨ b%5 = 1 ∨ b%5 = 4 := by omega
  rw [Nat.mul_mod] at h
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> simp [ha,hb] at h

theorem prime_nonresidue {v : ℕ} (hv : v % 5 = 2 ∨ v % 5 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ v ∧ (p%5 = 2 ∨ p%5 = 3) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    let a := v.minFac
    have hp : a.Prime := Nat.minFac_prime (by omega)
    have hd : a ∣ v := Nat.minFac_dvd v
    have eq : a * (v / a) = v := Nat.mul_div_cancel' hd
    rcases nonresidue_factor (a:=a) (b:=v/a) (eq.symm ▸ hv) with ha | hb
    · exact ⟨a,hp,hd,ha⟩
    · obtain ⟨q,hq,hqv,hq5⟩ := ih (v/a) (Nat.div_lt_self (by omega) hp.one_lt) hb
      exact ⟨q,hq,hqv.trans (Nat.div_dvd_of_dvd hd),hq5⟩

theorem pow_two_mod_five (t : ℕ) : 2 ^ t % 5 = 2 ^ (t % 4) % 5 := by
  have hr : (2 : ℕ) ^ t ≡ 2 ^ (t % 4) [MOD 5] := calc
    (2 : ℕ) ^ t = (2^4)^(t/4) * 2^(t%4) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≡ 1^(t/4) * 2^(t%4) [MOD 5] := ((by decide : (2 : ℕ)^4 ≡ 1 [MOD 5]).pow _).mul_right _
    _ = _ := by simp
  exact hr

theorem layer_mod_five {q j C : ℕ} (h4 : q % 4 = 3)
    (heq : (2 : ℕ) ^ (q ^ (j + 1)) + 1 = (2 ^ (q ^ j) + 1) * C) :
    C % 5 = 2 ∨ C % 5 = 3 := by
  have hodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hj := Nat.odd_iff.mp (hodd.pow (n := j))
  have cases4 : q^j % 4 = 1 ∨ q^j % 4 = 3 := by omega
  have modEq := congrArg (fun u : ℕ => u % 5) heq
  change (2 ^ (q ^ (j + 1)) + 1) % 5 = ((2 ^ (q ^ j) + 1) * C) % 5 at modEq
  rw [Nat.mul_mod, Nat.add_mod, Nat.add_mod (2 ^ (q ^ j)) 1,
    pow_two_mod_five (q ^ (j + 1)), pow_two_mod_five (q ^ j),
    pow_succ q j, Nat.mul_mod (q^j) q, h4] at modEq
  rcases cases4 with hc | hc <;> rw [hc] at modEq <;> norm_num at modEq <;> omega

theorem layer_witness {a q : ℕ} (ha : Odd a) (hq : q.Prime) (h6 : q % 6 = 1)
    (j : ℕ) (hda : q ^ (j+1) ∣ a) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (2 ^ (q ^ (j+1)) + 1) / (2 ^ (q^j) + 1) ∧
      r ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod r) = 2 * q ^ (j+1) ∧
      (q % 4 = 3 → r % 5 = 2 ∨ r % 5 = 3) := by
  obtain ⟨C, hC, heq, hall⟩ :=
    layer_factors hq (Nat.odd_iff.mpr (by omega)) (by omega) j
  have hex : ∃ r : ℕ, r.Prime ∧ r ∣ C ∧ (q % 4 = 3 → r % 5 = 2 ∨ r % 5 = 3) := by
    by_cases h4 : q % 4 = 3
    · obtain ⟨r,hr,hrC,hres⟩ := prime_nonresidue (layer_mod_five h4 heq)
      exact ⟨r,hr,hrC,fun _ => hres⟩
    · exact ⟨C.minFac,Nat.minFac_prime (by omega),Nat.minFac_dvd _,fun h => (h4 h).elim⟩
  obtain ⟨r, hr, hrC, hres⟩ := hex
  obtain ⟨hseed, hord⟩ := hall r hr hrC
  have liftSeed : (2 : ℕ) ^ (q ^ (j+1)) + 1 ∣ 2 ^ a + 1 := by
    obtain ⟨b, rfl⟩ := hda
    have hb := (Nat.odd_mul.mp ha).2
    simpa [pow_mul] using hb.nat_add_dvd_pow_add_pow (2 ^ (q ^ (j+1))) 1
  exact ⟨r, hr, by rwa [heq, Nat.mul_div_cancel_left C (by positivity)],
    hseed.trans liftSeed, hord, hres⟩

end FivePrimePower

namespace OddFiveLucas

-- The binary-power verifier and its Lucas criterion are from mse-4756846.R1.
private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d) :
    let modPower (a n m : ℕ) : ℕ := Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
      (fun b _ t => (if b then a * (t * t) else t * t) % m) n
    modPower a (N - 1) N = 1 →
      (∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) → N.Prime := by
  let modPower (a n m : ℕ) : ℕ := Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
      (fun b _ t => (if b then a * (t * t) else t * t) % m) n
  change modPower a (N - 1) N = 1 → (∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) → N.Prime
  intro hfirst hrest
  have cast_modPower (a n m : ℕ) :
      (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [modPower, ZMod.natCast_mod]
    | bit b n ih =>
      unfold modPower
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % m) * (1 % m)) % m = 1 % m
        simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
      change (((if b then a * (modPower a n m * modPower a n m)
        else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
        (a : ZMod m) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ hm
    | bit b n _ =>
      unfold modPower
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % m) * (1 % m)) % m = 1 % m
        simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
      exact Nat.mod_lt _ hm
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1117 : Nat.Prime 1117 := by
  refine prime_from_factors 1117 2 [2, 2, 3, 3, 31]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1123 : Nat.Prime 1123 := by
  refine prime_from_factors 1123 2 [2, 3, 11, 17]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1153 : Nat.Prime 1153 := by
  refine prime_from_factors 1153 5 [2, 2, 2, 2, 2, 2, 2, 3, 3]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1193 : Nat.Prime 1193 := by
  refine prime_from_factors 1193 3 [2, 2, 2, 149]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1237 : Nat.Prime 1237 := by
  refine prime_from_factors 1237 2 [2, 2, 3, 103]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1249 : Nat.Prime 1249 := by
  refine prime_from_factors 1249 7 [2, 2, 2, 2, 2, 3, 13]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1289 : Nat.Prime 1289 := by
  refine prime_from_factors 1289 6 [2, 2, 2, 7, 23]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1321 : Nat.Prime 1321 := by
  refine prime_from_factors 1321 13 [2, 2, 2, 3, 5, 11]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1367 : Nat.Prime 1367 := by
  refine prime_from_factors 1367 5 [2, 683]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1409 : Nat.Prime 1409 := by
  refine prime_from_factors 1409 3 [2, 2, 2, 2, 2, 2, 2, 11]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1451 : Nat.Prime 1451 := by
  refine prime_from_factors 1451 2 [2, 5, 5, 29]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1481 : Nat.Prime 1481 := by
  refine prime_from_factors 1481 3 [2, 2, 2, 5, 37]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1601 : Nat.Prime 1601 := by
  refine prime_from_factors 1601 3 [2, 2, 2, 2, 2, 2, 5, 5]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1613 : Nat.Prime 1613 := by
  refine prime_from_factors 1613 3 [2, 2, 13, 31]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1753 : Nat.Prime 1753 := by
  refine prime_from_factors 1753 7 [2, 2, 2, 3, 73]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1993 : Nat.Prime 1993 := by
  refine prime_from_factors 1993 5 [2, 2, 2, 3, 83]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2069 : Nat.Prime 2069 := by
  refine prime_from_factors 2069 2 [2, 2, 11, 47]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2351 : Nat.Prime 2351 := by
  refine prime_from_factors 2351 13 [2, 5, 5, 47]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2609 : Nat.Prime 2609 := by
  refine prime_from_factors 2609 3 [2, 2, 2, 2, 163]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2731 : Nat.Prime 2731 := by
  refine prime_from_factors 2731 3 [2, 3, 5, 7, 13]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2753 : Nat.Prime 2753 := by
  refine prime_from_factors 2753 3 [2, 2, 2, 2, 2, 2, 43]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_3067 : Nat.Prime 3067 := by
  refine prime_from_factors 3067 2 [2, 3, 7, 73]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_3121 : Nat.Prime 3121 := by
  refine prime_from_factors 3121 7 [2, 2, 2, 2, 3, 5, 13]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_3617 : Nat.Prime 3617 := by
  refine prime_from_factors 3617 3 [2, 2, 2, 2, 2, 113]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_4139 : Nat.Prime 4139 := by
  refine prime_from_factors 4139 2 [2, 2069]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact lucasPrime_2069 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_4217 : Nat.Prime 4217 := by
  refine prime_from_factors 4217 3 [2, 2, 2, 17, 31]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_4703 : Nat.Prime 4703 := by
  refine prime_from_factors 4703 5 [2, 2351]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact lucasPrime_2351 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_4903 : Nat.Prime 4903 := by
  refine prime_from_factors 4903 3 [2, 3, 19, 43]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_4993 : Nat.Prime 4993 := by
  refine prime_from_factors 4993 5 [2, 2, 2, 2, 2, 2, 2, 3, 13]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_5209 : Nat.Prime 5209 := by
  refine prime_from_factors 5209 17 [2, 2, 2, 3, 7, 31]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_5233 : Nat.Prime 5233 := by
  refine prime_from_factors 5233 10 [2, 2, 2, 2, 3, 109]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_5237 : Nat.Prime 5237 := by
  refine prime_from_factors 5237 3 [2, 2, 7, 11, 17]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_5347 : Nat.Prime 5347 := by
  refine prime_from_factors 5347 3 [2, 3, 3, 3, 3, 3, 11]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_5419 : Nat.Prime 5419 := by
  refine prime_from_factors 5419 3 [2, 3, 3, 7, 43]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_5507 : Nat.Prime 5507 := by
  refine prime_from_factors 5507 2 [2, 2753]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact lucasPrime_2753 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_6733 : Nat.Prime 6733 := by
  refine prime_from_factors 6733 2 [2, 2, 3, 3, 11, 17]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_7043 : Nat.Prime 7043 := by
  refine prime_from_factors 7043 2 [2, 7, 503]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_8191 : Nat.Prime 8191 := by
  refine prime_from_factors 8191 17 [2, 3, 3, 5, 7, 13]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_8263 : Nat.Prime 8263 := by
  refine prime_from_factors 8263 3 [2, 3, 3, 3, 3, 3, 17]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_8353 : Nat.Prime 8353 := by
  refine prime_from_factors 8353 5 [2, 2, 2, 2, 2, 3, 3, 29]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_8369 : Nat.Prime 8369 := by
  refine prime_from_factors 8369 3 [2, 2, 2, 2, 523]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_8623 : Nat.Prime 8623 := by
  refine prime_from_factors 8623 3 [2, 3, 3, 479]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_10289 : Nat.Prime 10289 := by
  refine prime_from_factors 10289 3 [2, 2, 2, 2, 643]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_10427 : Nat.Prime 10427 := by
  refine prime_from_factors 10427 2 [2, 13, 401]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_11743 : Nat.Prime 11743 := by
  refine prime_from_factors 11743 3 [2, 3, 19, 103]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_12301 : Nat.Prime 12301 := by
  refine prime_from_factors 12301 2 [2, 2, 3, 5, 5, 41]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_12809 : Nat.Prime 12809 := by
  refine prime_from_factors 12809 3 [2, 2, 2, 1601]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1601 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_13217 : Nat.Prime 13217 := by
  refine prime_from_factors 13217 3 [2, 2, 2, 2, 2, 7, 59]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_16111 : Nat.Prime 16111 := by
  refine prime_from_factors 16111 7 [2, 3, 3, 5, 179]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_16417 : Nat.Prime 16417 := by
  refine prime_from_factors 16417 10 [2, 2, 2, 2, 2, 3, 3, 3, 19]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_20857 : Nat.Prime 20857 := by
  refine prime_from_factors 20857 10 [2, 2, 2, 3, 11, 79]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_21841 : Nat.Prime 21841 := by
  refine prime_from_factors 21841 11 [2, 2, 2, 2, 3, 5, 7, 13]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_22433 : Nat.Prime 22433 := by
  refine prime_from_factors 22433 3 [2, 2, 2, 2, 2, 701]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_23917 : Nat.Prime 23917 := by
  refine prime_from_factors 23917 2 [2, 2, 3, 1993]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1993 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_27673 : Nat.Prime 27673 := by
  refine prime_from_factors 27673 11 [2, 2, 2, 3, 1153]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1153 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_28901 : Nat.Prime 28901 := by
  refine prime_from_factors 28901 3 [2, 2, 5, 5, 17, 17]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_29527 : Nat.Prime 29527 := by
  refine prime_from_factors 29527 3 [2, 3, 7, 19, 37]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_31751 : Nat.Prime 31751 := by
  refine prime_from_factors 31751 11 [2, 5, 5, 5, 127]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_33053 : Nat.Prime 33053 := by
  refine prime_from_factors 33053 2 [2, 2, 8263]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact lucasPrime_8263 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_33797 : Nat.Prime 33797 := by
  refine prime_from_factors 33797 3 [2, 2, 7, 17, 71]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_40093 : Nat.Prime 40093 := by
  refine prime_from_factors 40093 2 [2, 2, 3, 13, 257]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_44867 : Nat.Prime 44867 := by
  refine prime_from_factors 44867 2 [2, 22433]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact lucasPrime_22433 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_49481 : Nat.Prime 49481 := by
  refine prime_from_factors 49481 3 [2, 2, 2, 5, 1237]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1237 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_65033 : Nat.Prime 65033 := by
  refine prime_from_factors 65033 3 [2, 2, 2, 11, 739]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_81197 : Nat.Prime 81197 := by
  refine prime_from_factors 81197 2 [2, 2, 53, 383]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_90841 : Nat.Prime 90841 := by
  refine prime_from_factors 90841 17 [2, 2, 2, 3, 5, 757]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_92737 : Nat.Prime 92737 := by
  refine prime_from_factors 92737 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_112303 : Nat.Prime 112303 := by
  refine prime_from_factors 112303 3 [2, 3, 3, 17, 367]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_116131 : Nat.Prime 116131 := by
  refine prime_from_factors 116131 2 [2, 3, 5, 7, 7, 79]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_121369 : Nat.Prime 121369 := by
  refine prime_from_factors 121369 7 [2, 2, 2, 3, 13, 389]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_121687 : Nat.Prime 121687 := by
  refine prime_from_factors 121687 5 [2, 3, 17, 1193]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1193 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_137089 : Nat.Prime 137089 := by
  refine prime_from_factors 137089 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_137363 : Nat.Prime 137363 := by
  refine prime_from_factors 137363 2 [2, 173, 397]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_150517 : Nat.Prime 150517 := by
  refine prime_from_factors 150517 2 [2, 2, 3, 3, 37, 113]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_153649 : Nat.Prime 153649 := by
  refine prime_from_factors 153649 7 [2, 2, 2, 2, 3, 3, 11, 97]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_166703 : Nat.Prime 166703 := by
  refine prime_from_factors 166703 5 [2, 17, 4903]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact lucasPrime_4903 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_174763 : Nat.Prime 174763 := by
  refine prime_from_factors 174763 17 [2, 3, 3, 7, 19, 73]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_220553 : Nat.Prime 220553 := by
  refine prime_from_factors 220553 3 [2, 2, 2, 19, 1451]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1451 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_281833 : Nat.Prime 281833 := by
  refine prime_from_factors 281833 5 [2, 2, 2, 3, 11743]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_11743 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_319607 : Nat.Prime 319607 := by
  refine prime_from_factors 319607 5 [2, 7, 37, 617]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_376679 : Nat.Prime 376679 := by
  refine prime_from_factors 376679 7 [2, 331, 569]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_396637 : Nat.Prime 396637 := by
  refine prime_from_factors 396637 5 [2, 2, 3, 33053]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_33053 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_440953 : Nat.Prime 440953 := by
  refine prime_from_factors 440953 17 [2, 2, 2, 3, 19, 967]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_531343 : Nat.Prime 531343 := by
  refine prime_from_factors 531343 3 [2, 3, 3, 7, 4217]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_4217 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_599479 : Nat.Prime 599479 := by
  refine prime_from_factors 599479 6 [2, 3, 11, 31, 293]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_610229 : Nat.Prime 610229 := by
  refine prime_from_factors 610229 2 [2, 2, 373, 409]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_635021 : Nat.Prime 635021 := by
  refine prime_from_factors 635021 2 [2, 2, 5, 31751]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_31751 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_649657 : Nat.Prime 649657 := by
  refine prime_from_factors 649657 5 [2, 2, 2, 3, 3, 7, 1289]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1289 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_699053 : Nat.Prime 699053 := by
  refine prime_from_factors 699053 2 [2, 2, 174763]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact lucasPrime_174763 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_858001 : Nat.Prime 858001 := by
  refine prime_from_factors 858001 17 [2, 2, 2, 2, 3, 5, 5, 5, 11, 13]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1019297 : Nat.Prime 1019297 := by
  refine prime_from_factors 1019297 3 [2, 2, 2, 2, 2, 53, 601]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1203329 : Nat.Prime 1203329 := by
  refine prime_from_factors 1203329 3 [2, 2, 2, 2, 2, 2, 2, 7, 17, 79]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2556857 : Nat.Prime 2556857 := by
  refine prime_from_factors 2556857 3 [2, 2, 2, 319607]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_319607 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2592829 : Nat.Prime 2592829 := by
  refine prime_from_factors 2592829 6 [2, 2, 3, 3, 7, 10289]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_10289 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2661647 : Nat.Prime 2661647 := by
  refine prime_from_factors 2661647 5 [2, 13, 167, 613]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2837017 : Nat.Prime 2837017 := by
  refine prime_from_factors 2837017 15 [2, 2, 2, 3, 3, 7, 13, 433]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_3173623 : Nat.Prime 3173623 := by
  refine prime_from_factors 3173623 5 [2, 3, 101, 5237]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_5237 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_3610771 : Nat.Prime 3610771 := by
  refine prime_from_factors 3610771 3 [2, 3, 5, 23, 5233]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_5233 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_4506937 : Nat.Prime 4506937 := by
  refine prime_from_factors 4506937 11 [2, 2, 2, 3, 7, 139, 193]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_5113219 : Nat.Prime 5113219 := by
  refine prime_from_factors 5113219 3 [2, 3, 11, 11, 7043]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_7043 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_5136841 : Nat.Prime 5136841 := by
  refine prime_from_factors 5136841 7 [2, 2, 2, 3, 3, 5, 19, 751]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_5317049 : Nat.Prime 5317049 := by
  refine prime_from_factors 5317049 3 [2, 2, 2, 11, 23, 37, 71]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_6398267 : Nat.Prime 6398267 := by
  refine prime_from_factors 6398267 2 [2, 7, 53, 8623]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_8623 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_7327657 : Nat.Prime 7327657 := by
  refine prime_from_factors 7327657 19 [2, 2, 2, 3, 3, 7, 7, 31, 67]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_7848131 : Nat.Prime 7848131 := by
  refine prime_from_factors 7848131 2 [2, 5, 557, 1409]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1409 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_7914479 : Nat.Prime 7914479 := by
  refine prime_from_factors 7914479 11 [2, 11, 13, 27673]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_27673 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_22366891 : Nat.Prime 22366891 := by
  refine prime_from_factors 22366891 3 [2, 3, 3, 5, 7, 13, 2731]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_2731 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_25781083 : Nat.Prime 25781083 := by
  refine prime_from_factors 25781083 5 [2, 3, 37, 116131]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_116131 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_29858141 : Nat.Prime 29858141 := by
  refine prime_from_factors 29858141 2 [2, 2, 5, 13, 23, 4993]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_4993 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_33552401 : Nat.Prime 33552401 := by
  refine prime_from_factors 33552401 3 [2, 2, 2, 2, 5, 5, 7, 23, 521]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_34470011 : Nat.Prime 34470011 := by
  refine prime_from_factors 34470011 7 [2, 5, 953, 3617]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_3617 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_35760961 : Nat.Prime 35760961 := by
  refine prime_from_factors 35760961 13 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 4139]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_4139 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_58421933 : Nat.Prime 58421933 := by
  refine prime_from_factors 58421933 3 [2, 2, 23, 635021]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_635021 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_67404461 : Nat.Prime 67404461 := by
  refine prime_from_factors 67404461 2 [2, 2, 5, 647, 5209]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_5209 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_99759313 : Nat.Prime 99759313 := by
  refine prime_from_factors 99759313 7 [2, 2, 2, 2, 3, 3, 43, 16111]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_16111 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_104124649 : Nat.Prime 104124649 := by
  refine prime_from_factors 104124649 7 [2, 2, 2, 3, 53, 109, 751]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_164369159 : Nat.Prime 164369159 := by
  refine prime_from_factors 164369159 11 [2, 17, 29, 166703]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_166703 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_308761441 : Nat.Prime 308761441 := by
  refine prime_from_factors 308761441 17 [2, 2, 2, 2, 2, 3, 5, 13, 49481]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_49481 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_715827883 : Nat.Prime 715827883 := by
  refine prime_from_factors 715827883 5 [2, 3, 7, 11, 31, 151, 331]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1254041923 : Nat.Prime 1254041923 := by
  refine prime_from_factors 1254041923 2 [2, 3, 7, 29858141]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_29858141 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1271397223 : Nat.Prime 1271397223 := by
  refine prime_from_factors 1271397223 3 [2, 3, 3, 3, 3, 7848131]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_7848131 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_7737049283 : Nat.Prime 7737049283 := by
  refine prime_from_factors 7737049283 5 [2, 17, 89, 2556857]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_2556857 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_9867402931 : Nat.Prime 9867402931 := by
  refine prime_from_factors 9867402931 3 [2, 3, 5, 7, 7, 11, 610229]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_610229 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_22516719107 : Nat.Prime 22516719107 := by
  refine prime_from_factors 22516719107 6 [2, 7, 13217, 121687]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_13217 | exact lucasPrime_121687 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_33057806959 : Nat.Prime 33057806959 := by
  refine prime_from_factors 33057806959 3 [2, 3, 3, 11, 757, 220553]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_220553 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_43227505583 : Nat.Prime 43227505583 := by
  refine prime_from_factors 43227505583 5 [2, 17, 1271397223]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact lucasPrime_1271397223 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_45957593887 : Nat.Prime 45957593887 := by
  refine prime_from_factors 45957593887 3 [2, 3, 127, 4903, 12301]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_4903 | exact lucasPrime_12301 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_53870029021 : Nat.Prime 53870029021 := by
  refine prime_from_factors 53870029021 10 [2, 2, 3, 3, 3, 5, 99759313]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_99759313 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_71925114571 : Nat.Prime 71925114571 := by
  refine prime_from_factors 71925114571 2 [2, 3, 5, 29527, 81197]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_29527 | exact lucasPrime_81197 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_73008878983 : Nat.Prime 73008878983 := by
  refine prime_from_factors 73008878983 3 [2, 3, 13, 19, 19, 2592829]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_2592829 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_77158673929 : Nat.Prime 77158673929 := by
  refine prime_from_factors 77158673929 11 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_699053 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_183977408777 : Nat.Prime 183977408777 := by
  refine prime_from_factors 183977408777 3 [2, 2, 2, 7, 23917, 137363]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_23917 | exact lucasPrime_137363 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_311939705107 : Nat.Prime 311939705107 := by
  refine prime_from_factors 311939705107 5 [2, 3, 3, 17, 383, 2661647]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_2661647 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_390194442361 : Nat.Prime 390194442361 := by
  refine prime_from_factors 390194442361 21 [2, 2, 2, 3, 3, 5, 211, 5136841]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_5136841 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1011606064769 : Nat.Prime 1011606064769 := by
  refine prime_from_factors 1011606064769 3 [2, 2, 2, 2, 2, 2, 2, 13, 17, 35760961]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_35760961 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1533926272849 : Nat.Prime 1533926272849 := by
  refine prime_from_factors 1533926272849 7 [2, 2, 2, 2, 3, 547, 58421933]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_58421933 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2932031007403 : Nat.Prime 2932031007403 := by
  refine prime_from_factors 2932031007403 3 [2, 3, 7, 7, 43, 127, 337, 5419]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_5419 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_8001317744027 : Nat.Prime 8001317744027 := by
  refine prime_from_factors 8001317744027 2 [2, 349, 28901, 396637]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_28901 | exact lucasPrime_396637 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_16702656934141 : Nat.Prime 16702656934141 := by
  refine prime_from_factors 16702656934141 2 [2, 2, 3, 3, 5, 17, 19, 19, 337, 44867]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_44867 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_18717738334417 : Nat.Prime 18717738334417 := by
  refine prime_from_factors 18717738334417 5 [2, 2, 2, 2, 3, 3, 11, 19, 23, 131, 151, 1367]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1367 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_25644337388947 : Nat.Prime 25644337388947 := by
  refine prime_from_factors 25644337388947 2 [2, 3, 3, 31, 45957593887]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_45957593887 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_25792643401363 : Nat.Prime 25792643401363 := by
  refine prime_from_factors 25792643401363 3 [2, 3, 3, 67, 277, 4703, 16417]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_4703 | exact lucasPrime_16417 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_242099935645987 : Nat.Prime 242099935645987 := by
  refine prime_from_factors 242099935645987 3 [2, 3, 3, 11, 17, 71925114571]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_71925114571 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1081756861144651 : Nat.Prime 1081756861144651 := by
  refine prime_from_factors 1081756861144651 14 [2, 3, 3, 5, 5, 53, 643, 5507, 12809]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_5507 | exact lucasPrime_12809 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1236213602544341 : Nat.Prime 1236213602544341 := by
  refine prime_from_factors 1236213602544341 2 [2, 2, 5, 7, 107, 10427, 7914479]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_10427 | exact lucasPrime_7914479 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_4837281211903733 : Nat.Prime 4837281211903733 := by
  refine prime_from_factors 4837281211903733 2 [2, 2, 17, 347, 40093, 5113219]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_40093 | exact lucasPrime_5113219 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_10434830671013887 : Nat.Prime 10434830671013887 := by
  refine prime_from_factors 10434830671013887 3 [2, 3, 3, 23, 137, 183977408777]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_183977408777 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_16071603472405643 : Nat.Prime 16071603472405643 := by
  refine prime_from_factors 16071603472405643 5 [2, 7, 19, 149, 112303, 3610771]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_112303 | exact lucasPrime_3610771 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_29023687271422399 : Nat.Prime 29023687271422399 := by
  refine prime_from_factors 29023687271422399 6 [2, 3, 4837281211903733]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact lucasPrime_4837281211903733 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_70533063399945787 : Nat.Prime 70533063399945787 := by
  refine prime_from_factors 70533063399945787 3 [2, 3, 397, 1117, 8353, 3173623]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1117 | exact lucasPrime_8353 | exact lucasPrime_3173623 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_768614336404564651 : Nat.Prime 768614336404564651 := by
  refine prime_from_factors 768614336404564651 3 [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1321 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1694552555570396957 : Nat.Prime 1694552555570396957 := by
  refine prime_from_factors 1694552555570396957 2 [2, 2, 7, 131, 1481, 311939705107]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1481 | exact lucasPrime_311939705107 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_6224050496636423881 : Nat.Prime 6224050496636423881 := by
  refine prime_from_factors 6224050496636423881 19 [2, 2, 2, 3, 5, 11, 13, 6733, 53870029021]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_6733 | exact lucasPrime_53870029021 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_29507463975336760549 : Nat.Prime 29507463975336760549 := by
  refine prime_from_factors 29507463975336760549 2 [2, 2, 3, 3, 3, 17, 16071603472405643]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_16071603472405643 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_531134351556061689883 : Nat.Prime 531134351556061689883 := by
  refine prime_from_factors 531134351556061689883 2 [2, 3, 3, 29507463975336760549]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_29507463975336760549 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_747995764491504408871 : Nat.Prime 747995764491504408871 := by
  refine prime_from_factors 747995764491504408871 3 [2, 3, 3, 3, 3, 3, 3, 5, 83, 1236213602544341]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1236213602544341 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_44183884133846854069247 : Nat.Prime 44183884133846854069247 := by
  refine prime_from_factors 44183884133846854069247 5 [2, 7, 43227505583, 73008878983]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_43227505583 | exact lucasPrime_73008878983 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_85090262025411912798799 : Nat.Prime 85090262025411912798799 := by
  refine prime_from_factors 85090262025411912798799 3 [2, 3, 8369, 1694552555570396957]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_8369 | exact lucasPrime_1694552555570396957 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_86937537337017568769809 : Nat.Prime 86937537337017568769809 := by
  refine prime_from_factors 86937537337017568769809 7 [2, 2, 2, 2, 3, 3, 97, 6224050496636423881]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_6224050496636423881 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  refine prime_from_factors 201487636602438195784363 3 [2, 3, 7, 79, 2731, 8191, 121369, 22366891]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_2731 | exact lucasPrime_8191 | exact lucasPrime_121369 | exact lucasPrime_22366891 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_84159375948762099254554456081 : Nat.Prime 84159375948762099254554456081 := by
  refine prime_from_factors 84159375948762099254554456081 83 [2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 257, 421, 673, 859, 137089, 90841]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_137089 | exact lucasPrime_90841 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_256314897168614389937238381983 : Nat.Prime 256314897168614389937238381983 := by
  refine prime_from_factors 256314897168614389937238381983 5 [2, 7, 34470011, 531134351556061689883]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_34470011 | exact lucasPrime_531134351556061689883 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_8159927869564849092796028544559 : Nat.Prime 8159927869564849092796028544559 := by
  refine prime_from_factors 8159927869564849092796028544559 3 [2, 3, 13, 1203329, 86937537337017568769809]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1203329 | exact lucasPrime_86937537337017568769809 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1670387555589396065115340644130166959 : Nat.Prime 1670387555589396065115340644130166959 := by
  refine prime_from_factors 1670387555589396065115340644130166959 3 [2, 3, 2609, 1254041923, 85090262025411912798799]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_2609 | exact lucasPrime_1254041923 | exact lucasPrime_85090262025411912798799 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_33407751111787921302306812882603339179 : Nat.Prime 33407751111787921302306812882603339179 := by
  refine prime_from_factors 33407751111787921302306812882603339179 7 [2, 3, 739, 33552401, 7737049283, 29023687271422399]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_33552401 | exact lucasPrime_7737049283 | exact lucasPrime_29023687271422399 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_42950384009562181214071993694251019581 : Nat.Prime 42950384009562181214071993694251019581 := by
  refine prime_from_factors 42950384009562181214071993694251019581 2 [2, 2, 3, 3, 5, 191, 5317049, 22516719107, 10434830671013887]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_5317049 | exact lucasPrime_22516719107 | exact lucasPrime_10434830671013887 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 := by
  refine prime_from_factors 56713727820156410577229101238628035243 3 [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 649657, 92737, 77158673929]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_5419 | exact lucasPrime_649657 | exact lucasPrime_92737 | exact lucasPrime_77158673929 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_6885357560205319573060633896800918448254904729193 : Nat.Prime 6885357560205319573060633896800918448254904729193 := by
  refine prime_from_factors 6885357560205319573060633896800918448254904729193 5 [2, 2, 2, 3, 3, 457, 25644337388947, 8159927869564849092796028544559]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_25644337388947 | exact lucasPrime_8159927869564849092796028544559 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_25590149046774347981202272819030594888551561664601203 : Nat.Prime 25590149046774347981202272819030594888551561664601203 := by
  refine prime_from_factors 25590149046774347981202272819030594888551561664601203 2 [2, 7, 113, 376679, 164369159, 1019297, 256314897168614389937238381983]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_376679 | exact lucasPrime_164369159 | exact lucasPrime_1019297 | exact lucasPrime_256314897168614389937238381983 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_267823007376498379256993682056860433753700498963798805883563 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 := by
  refine prime_from_factors 267823007376498379256993682056860433753700498963798805883563 3 [2, 3, 3, 7, 19, 23, 67, 73, 89, 199, 683, 5347, 20857, 153649, 599479, 33057806959, 242099935645987]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_5347 | exact lucasPrime_20857 | exact lucasPrime_153649 | exact lucasPrime_599479 | exact lucasPrime_33057806959 | exact lucasPrime_242099935645987 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1390592824293524364231980562441146229143737645544470260326177213 : Nat.Prime 1390592824293524364231980562441146229143737645544470260326177213 := by
  refine prime_from_factors 1390592824293524364231980562441146229143737645544470260326177213 2 [2, 2, 1011606064769, 8001317744027, 42950384009562181214071993694251019581]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1011606064769 | exact lucasPrime_8001317744027 | exact lucasPrime_42950384009562181214071993694251019581 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_6288254243965628477636023561015424303471232712386461634292714267317577 : Nat.Prime 6288254243965628477636023561015424303471232712386461634292714267317577 := by
  refine prime_from_factors 6288254243965628477636023561015424303471232712386461634292714267317577 5 [2, 2, 2, 3, 613, 16702656934141, 25590149046774347981202272819030594888551561664601203]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_16702656934141 | exact lucasPrime_25590149046774347981202272819030594888551561664601203 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_26664334916566271989490176818526188623612993733773073764132624439822811 : Nat.Prime 26664334916566271989490176818526188623612993733773073764132624439822811 := by
  refine prime_from_factors 26664334916566271989490176818526188623612993733773073764132624439822811 7 [2, 3, 5, 31, 53, 1123, 33797, 6398267, 67404461, 747995764491504408871, 44183884133846854069247]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1123 | exact lucasPrime_33797 | exact lucasPrime_6398267 | exact lucasPrime_67404461 | exact lucasPrime_747995764491504408871 | exact lucasPrime_44183884133846854069247 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1257388159910804265763446600825278256318012249697661907431303034629811311740864601663325811 : Nat.Prime 1257388159910804265763446600825278256318012249697661907431303034629811311740864601663325811 := by
  refine prime_from_factors 1257388159910804265763446600825278256318012249697661907431303034629811311740864601663325811 7 [2, 3, 3, 5, 37, 59, 293, 619, 65033, 390194442361, 1390592824293524364231980562441146229143737645544470260326177213]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_65033 | exact lucasPrime_390194442361 | exact lucasPrime_1390592824293524364231980562441146229143737645544470260326177213 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 : Nat.Prime 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 := by
  refine prime_from_factors 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 7 [2, 3, 5, 7, 13, 13, 17, 53, 79, 157, 241, 313, 1249, 1613, 2731, 3121, 8191, 21841, 858001, 121369, 308761441, 22366891, 84159375948762099254554456081]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1249 | exact lucasPrime_1613 | exact lucasPrime_2731 | exact lucasPrime_3121 | exact lucasPrime_8191 | exact lucasPrime_21841 | exact lucasPrime_858001 | exact lucasPrime_121369 | exact lucasPrime_308761441 | exact lucasPrime_22366891 | exact lucasPrime_84159375948762099254554456081 | decide +kernel

end OddFiveLucas

namespace OddFiveIndexBound

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_odd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1 (tpd)
open OddFiveLucas

lemma small_prime_indices {q : ℕ} (h : q.Prime) (h6 : q % 6 = 1) (hb : q ≤ 1200) :
    q ∈ ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171] : List ℕ) := by
  let good (n : ℕ) := n ∈ ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171] : List ℕ) ∨ n = 1 ∨
    (∃ t ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), 1 < t ∧ t < n ∧ t ∣ n)
  have table : ∀ i : Fin 200, good (6 * i.val + 1) := by
    dsimp only [good]
    decide +kernel
  have hi : q / 6 < 200 := by omega
  have he : 6 * (q / 6) + 1 = q := by omega
  have ht := table ⟨q / 6, hi⟩
  change good (6 * (q / 6) + 1) at ht
  rw [he] at ht
  rcases ht with ht | rfl | ⟨t, _, h1, hlt, hdiv⟩
  · exact ht
  · exact (Nat.not_prime_one h).elim
  · rcases h.eq_one_or_self_of_dvd t hdiv with hh | hh <;> omega

-- The 3 in 2^a+1 accounts for the entire available factor of 3.
-- An odd D = 2 mod 3, with 5 ∤ D, supplies another prime that would consume a second 3.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
lemma prime_index_gt_1200 {a e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
       2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ha : Odd a) (hdiv : ∀ d, d ∣ a → d % 6 = 1)
    (hq : q.Prime) (hqa : q ∣ a) : 1200 < q := by
  by_contra! hb
  have hlist := small_prime_indices hq (hdiv _ hqa) hb
  obtain ⟨closed, member, _, noOverlap, _, _, _, _⟩ := facts hP (hK5 e) E
  have hodd := Nat.odd_iff.mp ha
  have h3 := three_dvd_two_pow_add_one hodd
  have hsource := tpd (mod_of_dvd_odd hqa hodd)
  have born (p : ℕ) (hp : p.Prime) (hne : p ≠ 2 ∧ p ≠ 5) (hd : p ∣ 2 ^ q + 1) : p ∈ P :=
    member p hp hne.1 (by simpa using hne.2) (hd.trans hsource)
  have descend (t p : ℕ) (ht : t ∈ P) (hp : p.Prime) (hne : p ≠ 2 ∧ p ≠ 5)
      (hd : p ∣ t+1) : p ∈ P := closed p hp hne.1 (by simpa using hne.2) t ht hd
  have terminal (D : ℕ) (hD : D % 2 = 1 ∧ D % 3 = 2 ∧ D % 5 ≠ 0)
      (H : ∀ t, t.Prime → (t ≠ 2 ∧ t ≠ 5) → t ∣ D → t ∈ P) : False := by
    obtain ⟨t, ht, hd, hm⟩ := exists_prime_mod3 D hD.2.1
    have ht2 : t ≠ 2 := by rintro rfl; omega
    have ht5 : t ≠ 5 := by rintro rfl; omega
    exact noOverlap 3 Nat.prime_three (by decide) (by decide) h3 t (H t ht ⟨ht2, ht5⟩ hd) (by omega)
  have bad_source (D : ℕ) (hD : D % 2 = 1 ∧ D % 3 = 2 ∧ D % 5 ≠ 0)
      (hd : D ∣ 2 ^ q + 1) : False :=
    terminal D hD (fun t ht hne h => born t ht hne (h.trans hd))
  have bad_next (v D : ℕ) (hv : v ∈ P) (hD : D % 2 = 1 ∧ D % 3 = 2 ∧ D % 5 ≠ 0)
      (hd : D ∣ v+1) : False :=
    terminal D hD (fun t ht hne h => descend v t hv ht hne (h.trans hd))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
  rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := born 43 (by norm_num) (by decide) (by decide +kernel)
    exact bad_next 43 11 h0 (by decide) (by decide +kernel)
  · have h0 := born 2731 lucasPrime_2731 (by decide) (by decide +kernel)
    exact bad_next 2731 683 h0 (by decide) (by decide +kernel)
  · have h0 := born 174763 lucasPrime_174763 (by decide) (by decide +kernel)
    exact bad_next 174763 43691 h0 (by decide) (by decide +kernel)
  · have h0 := born 715827883 lucasPrime_715827883 (by decide) (by decide +kernel)
    exact bad_next 715827883 59 h0 (by decide) (by decide +kernel)
  · have h0 := born 25781083 lucasPrime_25781083 (by decide) (by decide +kernel)
    exact bad_next 25781083 920753 h0 (by decide) (by decide +kernel)
  · have h0 := born 2932031007403 lucasPrime_2932031007403 (by decide) (by decide +kernel)
    exact bad_next 2932031007403 83 h0 (by decide) (by decide +kernel)
  · have h0 := born 768614336404564651 lucasPrime_768614336404564651 (by decide) (by decide +kernel)
    exact bad_next 768614336404564651 1824726041 h0 (by decide) (by decide +kernel)
  · have h0 := born 7327657 lucasPrime_7327657 (by decide) (by decide +kernel)
    have h1 := descend 7327657 281833 h0 lucasPrime_281833 (by decide) (by decide +kernel)
    exact bad_next 281833 41 h1 (by decide) (by decide +kernel)
  · have h0 := born 1753 lucasPrime_1753 (by decide) (by decide +kernel)
    have h1 := descend 1753 877 h0 (by norm_num) (by decide) (by decide +kernel)
    have h2 := descend 877 439 h1 (by norm_num) (by decide) (by decide +kernel)
    exact bad_next 439 11 h2 (by decide) (by decide +kernel)
  · have h0 := born 201487636602438195784363 lucasPrime_201487636602438195784363 (by decide) (by decide +kernel)
    exact bad_next 201487636602438195784363 617 h0 (by decide) (by decide +kernel)
  · exact bad_source 971 (by decide) (by decide +kernel)
  · exact bad_source 415141630193 (by decide) (by decide +kernel)
  · have h0 := born 104124649 lucasPrime_104124649 (by decide) (by decide +kernel)
    have h1 := descend 104124649 3067 h0 lucasPrime_3067 (by decide) (by decide +kernel)
    exact bad_next 3067 59 h1 (by decide) (by decide +kernel)
  · have h0 := born 56713727820156410577229101238628035243 lucasPrime_56713727820156410577229101238628035243 (by decide) (by decide +kernel)
    exact bad_next 56713727820156410577229101238628035243 11 h0 (by decide) (by decide +kernel)
  · have h0 := born 4506937 lucasPrime_4506937 (by decide) (by decide +kernel)
    exact bad_next 4506937 17 h0 (by decide) (by decide +kernel)
  · have h0 := born 18717738334417 lucasPrime_18717738334417 (by decide) (by decide +kernel)
    exact bad_next 18717738334417 2351 h0 (by decide) (by decide +kernel)
  · exact bad_source 17751783757817897 (by decide) (by decide +kernel)
  · exact bad_source 1023398150341859 (by decide) (by decide +kernel)
  · exact bad_source 1811 (by decide) (by decide +kernel)
  · exact bad_source 6563 (by decide) (by decide +kernel)
  · have h0 := born 267823007376498379256993682056860433753700498963798805883563 lucasPrime_267823007376498379256993682056860433753700498963798805883563 (by decide) (by decide +kernel)
    exact bad_next 267823007376498379256993682056860433753700498963798805883563 66955751844124594814248420514215108438425124740949701470891 h0 (by decide) (by decide +kernel)
  · exact bad_source 4643 (by decide) (by decide +kernel)
  · exact bad_source 219256122131 (by decide) (by decide +kernel)
  · exact bad_source 18754643 (by decide) (by decide +kernel)
  · exact bad_source 2411 (by decide) (by decide +kernel)
  · exact bad_source 115417966565804897 (by decide) (by decide +kernel)
  · have h0 := born 25792643401363 lucasPrime_25792643401363 (by decide) (by decide +kernel)
    exact bad_next 25792643401363 113 h0 (by decide) (by decide +kernel)
  · exact bad_source 2486265371 (by decide) (by decide +kernel)
  · exact bad_source 1249678499 (by decide) (by decide +kernel)
  · have h0 := born 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 lucasPrime_5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 (by decide) (by decide +kernel)
    exact bad_next 5562466239377370006237035693149875298444543026970449921737087520370363869220418099018130434731 1390616559844342501559258923287468824611135756742612480434271880092590967305104524754532608683 h0 (by decide) (by decide +kernel)
  · exact bad_source 5297 (by decide) (by decide +kernel)
  · exact bad_source 21569 (by decide) (by decide +kernel)
  · exact bad_source 131282633 (by decide) (by decide +kernel)
  · exact bad_source 146264881313513 (by decide) (by decide +kernel)
  · exact bad_source 694579497316894264425661243659806371972188318857 (by decide) (by decide +kernel)
  · exact bad_source 728040923721821697586308784409 (by decide) (by decide +kernel)
  · exact bad_source 13499 (by decide) (by decide +kernel)
  · exact bad_source 176596029450915408652219208387 (by decide) (by decide +kernel)
  · exact bad_source 4211 (by decide) (by decide +kernel)
  · have h0 := born 2837017 lucasPrime_2837017 (by decide) (by decide +kernel)
    exact bad_next 2837017 71 h0 (by decide) (by decide +kernel)
  · exact bad_source 5612260289 (by decide) (by decide +kernel)
  · have h0 := born 6885357560205319573060633896800918448254904729193 lucasPrime_6885357560205319573060633896800918448254904729193 (by decide) (by decide +kernel)
    exact bad_next 6885357560205319573060633896800918448254904729193 1451 h0 (by decide) (by decide +kernel)
  · exact bad_source 88119307925269041107418404833666787 (by decide) (by decide +kernel)
  · exact bad_source 227020551154913939039124941009 (by decide) (by decide +kernel)
  · exact bad_source 163673 (by decide) (by decide +kernel)
  · exact bad_source 11694270587 (by decide) (by decide +kernel)
  · exact bad_source 86561 (by decide) (by decide +kernel)
  · have h0 := born 1533926272849 lucasPrime_1533926272849 (by decide) (by decide +kernel)
    have h1 := descend 1533926272849 150517 h0 lucasPrime_150517 (by decide) (by decide +kernel)
    exact bad_next 150517 17 h1 (by decide) (by decide +kernel)
  · exact bad_source 9137 (by decide) (by decide +kernel)
  · exact bad_source 75011 (by decide) (by decide +kernel)
  · exact bad_source 9293424294571360217 (by decide) (by decide +kernel)
  · exact bad_source 115331 (by decide) (by decide +kernel)
  · have h0 := born 6288254243965628477636023561015424303471232712386461634292714267317577 lucasPrime_6288254243965628477636023561015424303471232712386461634292714267317577 (by decide) (by decide +kernel)
    have h1 := descend 6288254243965628477636023561015424303471232712386461634292714267317577 531343 h0 lucasPrime_531343 (by decide) (by decide +kernel)
    exact bad_next 531343 11 h1 (by decide) (by decide +kernel)
  · have h0 := born 1257388159910804265763446600825278256318012249697661907431303034629811311740864601663325811 lucasPrime_1257388159910804265763446600825278256318012249697661907431303034629811311740864601663325811 (by decide) (by decide +kernel)
    exact bad_next 1257388159910804265763446600825278256318012249697661907431303034629811311740864601663325811 23 h0 (by decide) (by decide +kernel)
  · exact bad_source 8309009 (by decide) (by decide +kernel)
  · have h0 := born 1081756861144651 lucasPrime_1081756861144651 (by decide) (by decide +kernel)
    exact bad_next 1081756861144651 11 h0 (by decide) (by decide +kernel)
  · exact bad_source 4611137 (by decide) (by decide +kernel)
  · exact bad_source 1330725593 (by decide) (by decide +kernel)
  · exact bad_source 9633758284523287289 (by decide) (by decide +kernel)
  · exact bad_source 5045586197318561 (by decide) (by decide +kernel)
  · exact bad_source 11633 (by decide) (by decide +kernel)
  · exact bad_source 15044222650915986784475012020785853019343366205331 (by decide) (by decide +kernel)
  · have h0 := born 33407751111787921302306812882603339179 lucasPrime_33407751111787921302306812882603339179 (by decide) (by decide +kernel)
    have h1 := descend 33407751111787921302306812882603339179 1670387555589396065115340644130166959 h0 lucasPrime_1670387555589396065115340644130166959 (by decide) (by decide +kernel)
    have h2 := descend 1670387555589396065115340644130166959 9867402931 h1 lucasPrime_9867402931 (by decide) (by decide +kernel)
    exact bad_next 9867402931 2466850733 h2 (by decide) (by decide +kernel)
  · exact bad_source 1904313481544215427026507238828703275939640783750698129 (by decide) (by decide +kernel)
  · exact bad_source 417817067 (by decide) (by decide +kernel)
  · exact bad_source 77836643 (by decide) (by decide +kernel)
  · exact bad_source 942827 (by decide) (by decide +kernel)
  · exact bad_source 7102927740195899 (by decide) (by decide +kernel)
  · exact bad_source 13615553872073 (by decide) (by decide +kernel)
  · exact bad_source 131147801 (by decide) (by decide +kernel)
  · exact bad_source 2465171 (by decide) (by decide +kernel)
  · exact bad_source 72068132891 (by decide) (by decide +kernel)
  · exact bad_source 29819 (by decide) (by decide +kernel)
  · exact bad_source 294923 (by decide) (by decide +kernel)
  · exact bad_source 292694927386576695497498001026561 (by decide) (by decide +kernel)
  · exact bad_source 14968673 (by decide) (by decide +kernel)
  · exact bad_source 1431737 (by decide) (by decide +kernel)
  · have h0 := born 440953 lucasPrime_440953 (by decide) (by decide +kernel)
    exact bad_next 440953 47 h0 (by decide) (by decide +kernel)
  · exact bad_source 3060209 (by decide) (by decide +kernel)
  · exact bad_source 614153 (by decide) (by decide +kernel)
  · exact bad_source 9950355017715631542984016422092411 (by decide) (by decide +kernel)
  · exact bad_source 10211 (by decide) (by decide +kernel)
  · exact bad_source 2381328904710765274821468566321477960134327627074875346869097098713143166668320618736388741839374771 (by decide) (by decide +kernel)
  · exact bad_source 762642847088874611 (by decide) (by decide +kernel)
  · exact bad_source 26015176530521 (by decide) (by decide +kernel)
  · exact bad_source 114584129081 (by decide) (by decide +kernel)
  · exact bad_source 27793430506131075606692275603032027848987 (by decide) (by decide +kernel)
  · exact bad_source 121398914459 (by decide) (by decide +kernel)
  · exact bad_source 306041 (by decide) (by decide +kernel)
  · have h0 := born 70533063399945787 lucasPrime_70533063399945787 (by decide) (by decide +kernel)
    exact bad_next 70533063399945787 1619 h0 (by decide) (by decide +kernel)
  · have h0 := born 26664334916566271989490176818526188623612993733773073764132624439822811 lucasPrime_26664334916566271989490176818526188623612993733773073764132624439822811 (by decide) (by decide +kernel)
    exact bad_next 26664334916566271989490176818526188623612993733773073764132624439822811 68722512671562556673943754686923166555703592097353282897249032061399 h0 (by decide) (by decide +kernel)
  · exact bad_source 5297035427 (by decide) (by decide +kernel)
  · exact bad_source 3772896236651 (by decide) (by decide +kernel)
  · exact bad_source 25763 (by decide) (by decide +kernel)

lemma prime_index_unitary {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (ha : Odd (padicValNat 2 n)) (hq : q.Prime) (hqa : q ∣ padicValNat 2 n) : 1200 < q := by
  obtain ⟨hP, _, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn h5
  exact prime_index_gt_1200 hP E ha
    (fun d hd => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.odd_two_divisor_mod_six
      hP E (Nat.odd_iff.mp ha) hd) hq hqa

end OddFiveIndexBound

namespace OddFiveIndexBound

lemma exponent_ne_one {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
       2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) : a ≠ 1 := by
  rintro rfl
  obtain ⟨_, member, _, _, _, _, _, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) E
  have h3 := member 3 Nat.prime_three (by decide) (by decide) (by decide)
  have h4 : 4 ∣ ∏ p ∈ P, (p+1) := Finset.dvd_prod_of_mem (fun p : ℕ => p+1) h3
  have h5 : Odd (5 ^ e) := (by decide : Odd (5:ℕ)).pow
  have he : 2 ∣ 1 + 5 ^ e := by obtain ⟨w, hw⟩ := h5; omega
  have h8 : 8 ∣ 4 * (5 ^ e * ∏ p ∈ P, p) := by
    rw [← Nat.mul_assoc]
    norm_num at E
    rw [← E, Nat.mul_assoc]
    exact (mul_dvd_mul he h4).mul_left 3
  have h2prod : 2 ∣ 5 ^ e * ∏ p ∈ P, p :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h8
  rcases Nat.prime_two.dvd_mul.mp h2prod with h25 | h2P
  · exact (by decide : ¬ 2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow h25)
  · obtain ⟨p, hp, hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp h2P
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hd).symm


lemma exponent_gt_1200 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (ha : Odd (padicValNat 2 n)) : 1200 < padicValNat 2 n := by
  obtain ⟨hP, _, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn h5
  obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd (exponent_ne_one hP E)
  have h := Nat.odd_iff.mp ha
  exact (prime_index_unitary hn h5 ha hq hqa).trans_le (Nat.le_of_dvd (by omega) hqa)

end OddFiveIndexBound

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1

-- Bound the prime indices for which two different residue classes have the same order.
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < n.factorization 5 → Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (∀ d, d ∣ padicValNat 2 n → d % 6 = 1) → padicValNat 2 n % 14 ≠ 7 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    Odd (padicValNat 2 n) → 1200 < padicValNat 2 n → 79 ∣ n → 127 ∣ n → 199 ∣ n → 499 ∣ n →
    ∀ q p r : ℕ, q.Prime → 1200 < q → q % 6 = 1 → q ∣ padicValNat 2 n →
    p.Prime → r.Prime → p ≠ r → p ∣ 2 ^ q + 1 → r ∣ 2 ^ q + 1 →
    p % 120 = 19 → 200000 < p → r % 8 = 1 → r % 5 ≠ 1 →
    orderOf (2 : ZMod p) = 2 * q → orderOf (2 : ZMod r) = 2 * q → q ≤ B

-- At a fixed prime q, bound the heights of its proper powers by studying one cyclotomic layer.
def H2 : Prop := ∃ F : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < n.factorization 5 → Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (∀ d, d ∣ padicValNat 2 n → d % 6 = 1) → padicValNat 2 n % 14 ≠ 7 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    Odd (padicValNat 2 n) → 1200 < padicValNat 2 n → 79 ∣ n → 127 ∣ n → 199 ∣ n → 499 ∣ n →
    ∀ q k r : ℕ, q.Prime → 1200 < q → q % 6 = 1 → 2 ≤ k → q ^ k ∣ padicValNat 2 n →
    r.Prime → r ∣ (2 ^ (q ^ k) + 1) / (2 ^ (q ^ (k - 1)) + 1) →
    orderOf (2 : ZMod r) = 2 * q ^ k →
    (q % 4 = 3 → r % 8 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3)) → q ^ k ≤ F q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨B, first⟩ ⟨F, higher⟩
  let C := max B ((Finset.range (B + 1)).sup F)
  refine ⟨C.factorial, ?_⟩
  intro n hn hs he hev hres hd h14 h5 h1024 h4096 h16384 h65536 ho
  let a := padicValNat 2 n
  change a ≤ C.factorial
  obtain ⟨hP, _, E⟩ := OddFiveStructure.odd_balance hn hs
  have hlo := OddFiveStructure.exponent_at_least_thirteen hP E ho hd h14
  have hlarge : 12 ≤ a := by change 12 ≤ padicValNat 2 n; omega
  have ha1200 := OddFiveIndexBound.exponent_gt_1200 hn hs ho
  have ha0 : a ≠ 0 := by omega
  obtain ⟨h79, h127, h199, h499⟩ := OMA.OddFive.forcedFour hn hs (by omega) hlarge ho
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.factorization_prime_le_iff_dvd ha0 (Nat.factorial_ne_zero C)).mp
  intro q hq
  cases hk : a.factorization q with
  | zero => simp
  | succ j =>
    have hpow := (hq.pow_dvd_iff_le_factorization ha0).mpr hk.ge
    have hqa := (dvd_pow_self q (Nat.succ_ne_zero j)).trans hpow
    have hq1200 := OddFiveIndexBound.prime_index_unitary hn hs ho hq hqa
    have hq6 := hd q hqa
    obtain ⟨p, r, hp, hr, hne, hpd, hrd, hp120, hplarge, hr8, hr5, hop, hor⟩ :=
      OddFiveCompanion.prime_pair hn hs ho hd h14 hq hq6 hqa
    have hsmall := first n hn hs he hev hres hd h14 h5 h1024 h4096 h16384 h65536
      ho ha1200 h79 h127 h199 h499 q p r hq hq1200 hq6 hqa
      hp hr hne hpd hrd hp120 hplarge hr8 hr5 hop hor
    apply (hq.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero C)).mp
    apply Nat.dvd_factorial (pow_pos hq.pos _)
    cases j with
    | zero =>
      calc
        q ^ (0 + 1) = q := pow_one q
        _ ≤ B := hsmall
        _ ≤ C := le_max_left _ _
    | succ i =>
      obtain ⟨s, hsp, hsd, hsa, hso, hs5⟩ :=
        FivePrimePower.layer_witness ho hq hq6 (i+1) hpow
      have hs8 (hc : q % 4 = 3) : s % 8 = 1 ∧ (s % 5 = 2 ∨ s % 5 = 3) := by
        refine ⟨?_, hs5 hc⟩
        rcases OddFiveEndpoint.o25_prime_dvd_two_pow_odd_add_one hsp ho hsa with h | h
        · exact h
        · have hs3 : s ≠ 3 := by
            rintro rfl
            have small : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
            have big := one_lt_pow₀ hq.one_lt (show i + 1 + 1 ≠ 0 by omega)
            omega
          have h120 := (OddFiveEndpoint.endpoint_residue hP E ho (dvd_refl a) hsp hsa hs3 h).2
          have := hs5 hc
          omega
      have hF := higher n hn hs he hev hres hd h14 h5 h1024 h4096 h16384 h65536
        ho ha1200 h79 h127 h199 h499 q (i+2) s hq hq1200 hq6 (by omega) hpow hsp hsd hso hs8
      have hm : q ∈ Finset.range (B+1) := Finset.mem_range.mpr (by omega)
      exact hF.trans ((Finset.le_sup (f := F) hm).trans (le_max_right B _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
