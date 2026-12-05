import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1

/-!
# Smoothness of one Aurifeuillean component

Write the binary exponent as `a = 2*b` with `b` odd. The binary block
`2^a+1` is squarefree for the three possible repeated odd primes.
Its two Aurifeuillean components both grow at least as fast as
`2^(b-1)`. Only one component needs to be controlled: choose the
one not divisible by five. Its prime factors are all one, thirteen, or thirty-seven modulo sixty.

The two hypotheses ask for uniform prime bounds for the minus and plus
components, respectively, only when the indicated component is free of
five. The proof gives an explicit exponent bound in terms of the finite
product of the eligible primes. The hypotheses remain open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R2

-- The minus component when it is free of five.
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ,
    z.Prime → z ∈ ({11, 17, 19} : Finset ℕ) →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    ∀ b : ℕ, Odd b → padicValNat 2 n = 2 * b → ¬ 5 ∣ b → ¬ 7 ∣ b →
    ¬ 5 ∣ (2 ^ b + 1 - 2 ^ ((b + 1) / 2)) →
    ∀ p : ℕ, p.Prime → p % 60 ∈ ({1, 13, 37} : Finset ℕ) →
      p ∣ (2 ^ b + 1 - 2 ^ ((b + 1) / 2)) → p ≤ C

-- The plus component when it is free of five.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ,
    z.Prime → z ∈ ({11, 17, 19} : Finset ℕ) →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    ∀ b : ℕ, Odd b → padicValNat 2 n = 2 * b → ¬ 5 ∣ b → ¬ 7 ∣ b →
    ¬ 5 ∣ (2 ^ b + 1 + 2 ^ ((b + 1) / 2)) →
    ∀ p : ℕ, p.Prime → p % 60 ∈ ({1, 13, 37} : Finset ℕ) →
      p ∣ (2 ^ b + 1 + 2 ^ ((b + 1) / 2)) → p ≤ C

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem seed_avoids_core {a z : ℕ} (hz : z.Prime) (hzset : z ∈ ({11,17,19} : Finset ℕ))
    (ha : a % 4 = 2) : ¬ z ∣ 2^a+1 := by
  have hEven : Even a := ⟨a/2, by omega⟩
  intro hd
  have hz2 : z ≠ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hzset; omega
  have hmod := mod_four_of_dvd_one_add_pow_even (p := 2) hz hz2 hEven (by simpa only [add_comm] using hd)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzset
  rcases hzset with rfl | rfl | rfl
  · norm_num at hmod
  · have heq : a = 8 * (a / 8) + a % 8 := by omega
    have hr : a % 8 = 2 ∨ a % 8 = 6 := by omega
    have hcong : 2^a+1 ≡ 2^(a%8)+1 [MOD 17] := by
      conv_lhs => rw [heq, pow_add, pow_mul]
      have hh : (2^8:ℕ) ≡ 1 [MOD 17] := by decide
      simpa only [one_pow,one_mul] using ((hh.pow (a/8)).mul_right (2^(a%8))).add_right 1
    have hh := (Nat.modEq_zero_iff_dvd.mpr hd).symm.trans hcong
    rcases hr with h | h <;> rw [h] at hh <;> revert hh <;> decide
  · norm_num at hmod

/-- For these three possible repeated primes, the binary seed has no repeated prime divisor. -/
theorem squarefree_binary_seed {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hzset : z ∈ ({11,17,19} : Finset ℕ))
    (huniq : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : padicValNat 2 n % 4 = 2) : Squarefree (2^(padicValNat 2 n)+1) := by
  let a := padicValNat 2 n
  change a % 4 = 2 at ha
  change Squarefree (2^a+1)
  have hOdd : Odd (2^a+1) := (even_two.pow_of_ne_zero (by omega : a ≠ 0)).add_odd odd_one
  have hznd := seed_avoids_core hz hzset ha
  have hn0 := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have hd : 2^a+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    simpa only [Nat.factorization_def _ Nat.prime_two, add_comm] using
      (Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) h2)
  have hdn := hOdd.coprime_two_right.dvd_of_dvd_mul_left hd
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  have hp' : p ∣ 2^a+1 := (dvd_mul_right p p).trans hsq
  have hne : p ≠ 2 := by
    rintro rfl
    have hpar := Nat.odd_iff.mp hOdd
    omega
  have hzp := (huniq p).mp ⟨hp, hne, by simpa only [pow_two] using hsq.trans hdn⟩
  exact hznd (hzp ▸ hp')

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Every seed prime except five splits in one of three residue classes modulo sixty. -/
theorem prime_mod_sixty {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hzset : z ∈ ({11,17,19} : Finset ℕ))
    (huniq : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : padicValNat 2 n % 4 = 2) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ 2^(padicValNat 2 n)+1) (hq5 : q ≠ 5) : q % 60 ∈ ({1,13,37} : Finset ℕ) := by
  let a := padicValNat 2 n
  change a % 4 = 2 at ha
  change q ∣ 2^a+1 at hd
  have hEven : Even a := ⟨a/2, by omega⟩
  have hOdd : Odd (2^a+1) := (even_two.pow_of_ne_zero (by omega : a ≠ 0)).add_odd odd_one
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpar := Nat.odd_iff.mp hOdd
    omega
  have h4 := mod_four_of_dvd_one_add_pow_even (p := 2) hq hq2 hEven (by simpa only [add_comm] using hd)
  have hzrange : z = 11 ∨ z = 17 ∨ z = 19 := by simpa using hzset
  have hqz : q ≠ z := fun h => (seed_avoids_core hz hzset ha) (h ▸ hd)
  obtain ⟨hzn, simple⟩ := simple_of_unique_repeated hn.2.ne' huniq
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by omega : z ≠ 2) simple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  obtain ⟨_,seed,unique,separate,_⟩ := facts hP (prime_dvd_prime_pow (e := n.factorization z) hz) E
  have ha' : n.factorization 2 % 4 = 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have hd' : q ∣ 2^(n.factorization 2)+1 := by rwa [Nat.factorization_def n Nat.prime_two]
  have five : 5 ∈ P := seed 5 (by decide) (by decide) (by simp; omega) (five_dvd_two_pow_add_one ha')
  have hqp : q ∈ P := seed q hq hq2 (by simpa using hqz) hd'
  have hthree : ¬3 ∣ q+1 := fun h => hq5 (unique 3 (by decide) (by decide) (by simp; omega) q hqp 5 five h (by decide))
  have hq3 : ¬3 ∣ q := fun h => (show q ≠ 3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
  have mod_twelve (r : ℕ) (hm4 : r % 4 = 1) (hn3 : ¬ 3 ∣ r) (hn3' : ¬ 3 ∣ r + 1) :
      r % 12 = 1 := by
    have e3 := Nat.mod_mod_of_dvd r (by decide : 3 ∣ 12)
    have e4 := Nat.mod_mod_of_dvd r (by decide : 4 ∣ 12)
    have hm3 : r % 3 = 1 := by omega
    have hlt := Nat.mod_lt r (by decide : 0 < 12)
    omega
  have h12 := mod_twelve q h4 hq3 hthree
  have h5a : ¬5 ∣ q+1 := separate 5 (by decide) (by decide) (by simp; omega)
    (five_dvd_two_pow_add_one ha') q hqp
  have h5b : ¬5 ∣ q := fun h => hq5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h).symm
  have h12' : (q%60)%12 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 60)]
  have h5' : (q%60)%5 = q%5 := Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 60)
  have hlt := Nat.mod_lt q (by decide : 0 < 60)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Factorization of the binary block at an odd half-index. -/
theorem aurif_seed_factors {b : ℕ} (hb : Odd b) :
    let X := 2 ^ b + 1 - 2 ^ ((b + 1) / 2)
    let Y := 2 ^ b + 1 + 2 ^ ((b + 1) / 2)
    X * Y = 2 ^ (2 * b) + 1 ∧
      X ∣ 2 ^ (2 * b) + 1 ∧ Y ∣ 2 ^ (2 * b) + 1 := by
  dsimp only
  obtain ⟨k,hk⟩ := hb
  have hpos : 0 < b := by omega
  have hhalf : (b + 1) / 2 ≤ b := by omega
  have ht : 2 ^ ((b + 1) / 2) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hhalf
  have hsub := Nat.sub_add_cancel (show 2 ^ ((b + 1) / 2) ≤ 2 ^ b + 1 by omega)
  have hsq : (2 ^ ((b + 1) / 2) : ℕ) ^ 2 = 2 ^ b * 2 := by
    rw [← pow_mul, show (b + 1) / 2 * 2 = b + 1 by omega, pow_succ]
  have hseed : (2 : ℕ) ^ (2*b) = (2^b)^2 := by rw [mul_comm 2 b, pow_mul]
  have hprod :
      (2 ^ b + 1 - 2 ^ ((b + 1) / 2)) * (2 ^ b + 1 + 2 ^ ((b + 1) / 2)) =
        2 ^ (2*b) + 1 := by
    rw [hseed]
    nlinarith [congrArg (fun n : ℕ => n * (2 ^ b + 1 + 2 ^ ((b + 1) / 2))) hsub]
  exact ⟨hprod, ⟨_, hprod.symm⟩, ⟨_, ((mul_comm _ _).trans hprod).symm⟩⟩

theorem five_sign_exclusive (b : ℕ)
    (hm : 5 ∣ (2 : ℕ)^b + 1 - 2^((b+1)/2)) :
    ¬ 5 ∣ (2 : ℕ)^b + 1 + 2^((b+1)/2) := by
  intro hp
  have hk : (b+1)/2 ≤ b := by omega
  have hy : (2 : ℕ)^((b+1)/2) ≤ 2^b :=
    Nat.pow_le_pow_right (by decide) hk
  have hd := Nat.dvd_sub hp hm
  have heq : 2^b+1+2^((b+1)/2) - (2^b+1-2^((b+1)/2)) = (2 : ℕ)^((b+1)/2+1) := by
    rw [pow_succ]
    omega
  rw [heq] at hd
  exact (by decide : ¬ 5 ∣ (2 : ℕ)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)

/-- An explicit bound using the product of the eligible primes, each taken once. -/
theorem smooth_component_bound {b D C : ℕ} (hs : Squarefree D)
    (hgrowth : 2 ^ (b - 1) ≤ D)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ D → p % 60 ∈ ({1, 13, 37} : Finset ℕ) ∧ p ≤ C) :
    b ≤ 1 + Nat.log 2 (∏ p ∈ (Finset.range (C + 1)).filter
        (fun p => p.Prime ∧ p % 60 ∈ ({1, 13, 37} : Finset ℕ)), p) := by
  let S := (Finset.range (C + 1)).filter (fun p => p.Prime ∧ p % 60 ∈ ({1, 13, 37} : Finset ℕ))
  have hsub : D.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hmod, hbound⟩ := hprimes p hprime hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime, hmod⟩
  have hD : D ≤ ∏ p ∈ S, p := by
    calc D = ∏ p ∈ D.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs).symm
         _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod_of_subset_of_one_le' hsub
             (fun p hp _ => by
               have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
               exact hprime.one_le)
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (hgrowth.trans hD)
  change b ≤ 1 + Nat.log 2 (∏ p ∈ S, p)
  omega

theorem component_growth {b : ℕ} (hb : Odd b) :
    2 ^ (b - 1) ≤ 2 ^ b + 1 - 2 ^ ((b + 1) / 2) ∧
    2 ^ (b - 1) ≤ 2 ^ b + 1 + 2 ^ ((b + 1) / 2) := by
  obtain ⟨k,hk⟩ := hb
  have hi : 0 < b := by omega
  have hstep : (2 : ℕ)^b = 2^(b-1)*2 := by
    conv_lhs => rw [show b = (b-1)+1 by omega, pow_succ]
  by_cases heq : b = 1
  · rw [heq]
    decide
  have hh : (b + 1)/2 ≤ b - 1 := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  constructor
  · apply Nat.le_sub_of_add_le
    calc
      2 ^ (b - 1) + 2 ^ ((b + 1) / 2) ≤ 2 ^ (b - 1) + 2 ^ (b - 1) := Nat.add_le_add_left hp _
      _ = 2 ^ b := by simpa only [mul_two] using hstep.symm
      _ ≤ _ := Nat.le_add_right _ _
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le b 1)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))


set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  have halve (a : ℕ) (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14) :
      a = 2 * (a / 2) ∧ Odd (a / 2) ∧ ¬ 5 ∣ (a / 2) ∧ ¬ 7 ∣ (a / 2) := by
    refine ⟨by omega, ⟨(a / 2) / 2, by omega⟩, ?_, ?_⟩
    · rintro ⟨k, hk⟩
      omega
    · rintro ⟨k, hk⟩
      omega
  rintro ⟨Cminus, hminus⟩ ⟨Cplus, hplus⟩
  let C := max Cminus Cplus
  let P := ∏ p ∈ (Finset.range (C + 1)).filter (fun p => p.Prime ∧ p % 60 ∈ ({1, 13, 37} : Finset ℕ)), p
  refine ⟨2 * (1 + Nat.log 2 P), ?_⟩
  intro n hn z hz hzset huniq he _ _ _ h20 h28 _ _ _ _ _ ha
  let b := padicValNat 2 n / 2
  have hz29 : z ≠ 29 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzset
    omega
  obtain ⟨hab, hb, hb5, hb7⟩ := halve (padicValNat 2 n) ha h20 (h28 hz29)
  change padicValNat 2 n = 2 * b at hab
  change Odd b at hb
  let X := 2 ^ b + 1 - 2 ^ ((b + 1) / 2)
  let Y := 2 ^ b + 1 + 2 ^ ((b + 1) / 2)
  obtain ⟨_, hXd, hYd⟩ := aurif_seed_factors hb
  obtain ⟨hXg, hYg⟩ := component_growth hb
  have hsf := squarefree_binary_seed hn hz hzset huniq ha
  rw [hab] at hsf
  have liftBound (D : ℕ) (hd : D ∣ 2 ^ (2 * b) + 1)
      (hg : 2 ^ (b - 1) ≤ D) (h5 : ¬ 5 ∣ D)
      (hC : ∀ p : ℕ, p.Prime → p % 60 ∈ ({1, 13, 37} : Finset ℕ) → p ∣ D → p ≤ C) :
      b ≤ 1 + Nat.log 2 P := by
    apply smooth_component_bound (hsf.squarefree_of_dvd hd) hg
    intro p hp hpd
    have hp5 : p ≠ 5 := fun h => h5 (h ▸ hpd)
    have hseed : p ∣ 2 ^ (padicValNat 2 n) + 1 := by
      rw [hab]
      exact hpd.trans hd
    have hr := prime_mod_sixty hn hz hzset huniq ha hp hseed hp5
    exact ⟨hr, hC p hp hr hpd⟩
  have hbnd : b ≤ 1 + Nat.log 2 P := by
    by_cases hx : 5 ∣ X
    · have hy : ¬ 5 ∣ Y := five_sign_exclusive b hx
      apply liftBound Y hYd hYg hy
      intro p hp hr hd
      exact (hplus n hn z hz hzset huniq he b hb hab hb5 hb7 hy p hp hr hd).trans (le_max_right _ _)
    · apply liftBound X hXd hXg hx
      intro p hp hr hd
      exact (hminus n hn z hz hzset huniq he b hb hab hb5 hb7 hx p hp hr hd).trans (le_max_left _ _)
  exact hab.le.trans (Nat.mul_le_mul_left 2 hbnd)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R2
