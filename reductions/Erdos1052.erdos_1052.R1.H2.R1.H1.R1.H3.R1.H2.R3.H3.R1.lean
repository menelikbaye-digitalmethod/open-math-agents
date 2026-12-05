import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3

/-!
# Binary odd-exponent root dichotomy

When the binary exponent a is odd and r ≡2 (mod 3) is a repeated
prime dividing 2^a+1, a compact modular sieve excludes all possible
r below 59 except 11. The excluded candidates are the primes
5,17,23,29,41,47,53, and the modulus/order certificates are kernel
proofs. For the small root 11, order_11(2)=10 and the existing
a ≡5 mod 6 forces a ≡5 mod 30, and a>=35 from a>=17.
The two residual cases have genuinely stronger arithmetic invariants.
No boundedness of the full Erdős #1052 step is claimed here.
-/
open scoped BigOperators
namespace LTS1052S4H


lemma period_reduce {r T a : ℕ} (h : (2:ZMod r)^T=1) :
    (2:ZMod r)^a=(2:ZMod r)^(a%T) := by
  conv_lhs => rw [← Nat.mod_add_div a T]
  rw [pow_add,pow_mul,h,one_pow,mul_one]

lemma odd_mod_even {a T : ℕ} (ha : Odd a) (hT : Even T) : Odd (a%T) := by
  apply Nat.odd_iff.mpr
  have hd : 2 ∣ T := (even_iff_two_dvd).mp hT
  rw [Nat.mod_mod_of_dvd a hd]
  exact Nat.odd_iff.mp ha

lemma no_odd_exp_root {r T a : ℕ} (ht : 0<T) (hTeven : Even T)
    (hperiod : (2:ZMod r)^T=1)
    (hno : ∀j:Fin T, Odd (j:ℕ) → (2:ZMod r)^(j:ℕ)≠-1)
    (ha : Odd a) : (2:ZMod r)^a ≠ -1 := by
  intro he
  let j:Fin T:=⟨a%T,Nat.mod_lt a ht⟩
  have ho:Odd (j:ℕ) := by simpa only [j] using odd_mod_even ha hTeven
  have hmod := period_reduce (a:=a) hperiod
  exact (hno j ho) (by simpa [j] using hmod.symm.trans he)

lemma no_any_exp_root {r T a : ℕ} (ht : 0<T)
    (hperiod : (2:ZMod r)^T=1)
    (hno : ∀j:Fin T, (2:ZMod r)^(j:ℕ)≠-1) :
    (2:ZMod r)^a≠-1 := by
  intro he
  let j:Fin T:=⟨a%T,Nat.mod_lt a ht⟩
  have hmod := period_reduce (a:=a) hperiod
  exact (hno j) (by simpa [j] using hmod.symm.trans he)

lemma bin_root {r a : ℕ} (hd : r∣2^a+1) : (2:ZMod r)^a=-1 := by
  have hh := (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr hd
  push_cast at hh
  exact eq_neg_of_add_eq_zero_left hh


lemma noodd5 (a:ℕ) (ha:Odd a) : ¬5 ∣ 2^a+1 := by
  intro hd
  have hroot := bin_root (r:=5) (a:=a) hd
  exact (no_odd_exp_root (T:=4) (r:=5) (a:=a)
    (by decide) (by decide) (by decide) (by decide) ha) hroot

lemma noodd17 (a:ℕ) (ha:Odd a) : ¬17 ∣ 2^a+1 := by
  intro hd
  have hroot := bin_root (r:=17) (a:=a) hd
  exact (no_odd_exp_root (T:=8) (r:=17) (a:=a)
    (by decide) (by decide) (by decide) (by decide) ha) hroot

lemma noodd29 (a:ℕ) (ha:Odd a) : ¬29 ∣ 2^a+1 := by
  intro hd
  have hroot := bin_root (r:=29) (a:=a) hd
  exact (no_odd_exp_root (T:=28) (r:=29) (a:=a)
    (by decide) (by decide) (by decide) (by decide) ha) hroot

lemma noodd41 (a:ℕ) (ha:Odd a) : ¬41 ∣ 2^a+1 := by
  intro hd
  have hroot := bin_root (r:=41) (a:=a) hd
  exact (no_odd_exp_root (T:=20) (r:=41) (a:=a)
    (by decide) (by decide) (by decide) (by decide) ha) hroot

lemma noodd53 (a:ℕ) (ha:Odd a) : ¬53 ∣ 2^a+1 := by
  intro hd
  have hroot := bin_root (r:=53) (a:=a) hd
  exact (no_odd_exp_root (T:=52) (r:=53) (a:=a)
    (by decide) (by decide) (by decide) (by decide) ha) hroot

lemma noroot23 (a:ℕ) : ¬23 ∣ 2^a+1 := by
  intro hd
  have hroot := bin_root (r:=23) (a:=a) hd
  exact (no_any_exp_root (T:=11) (r:=23) (a:=a)
    (by decide) (by decide) (by decide)) hroot

lemma noroot47 (a:ℕ) : ¬47 ∣ 2^a+1 := by
  intro hd
  have hroot := bin_root (r:=47) (a:=a) hd
  exact (no_any_exp_root (T:=23) (r:=47) (a:=a)
    (by decide) (by decide) (by decide)) hroot

lemma small_prime_class :
    ∀r : Fin 59, 5 ≤ (r:ℕ) → (r:ℕ).Prime → (r:ℕ)%3=2 →
      (r:ℕ) ∈ ({5,11,17,23,29,41,47,53}:Finset ℕ) := by
  decide

lemma small_binary_root (a r : ℕ) (ha : Odd a) (hr : r.Prime)
    (hr5 : 5 ≤ r) (hr3 : r%3=2) (hd : r ∣ 2^a+1) :
    r=11 ∨ 59≤r := by
  by_cases hb : 59≤r
  · exact Or.inr hb
  left
  have hc := small_prime_class ⟨r,Nat.lt_of_not_ge hb⟩ hr5 hr hr3
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with h|h|h|h|h|h|h|h
  · subst r; exact False.elim (noodd5 a ha hd)
  · exact h
  · subst r; exact False.elim (noodd17 a ha hd)
  · subst r; exact False.elim (noroot23 a hd)
  · subst r; exact False.elim (noodd29 a ha hd)
  · subst r; exact False.elim (noodd41 a ha hd)
  · subst r; exact False.elim (noroot47 a hd)
  · subst r; exact False.elim (noodd53 a ha hd)

lemma root11_exponent {a : ℕ} (hd : 11 ∣ 2^a+1) : a%10=5 := by
  have hroot := bin_root (r:=11) (a:=a) hd
  have hperiod : (2:ZMod 11)^10=1 := by decide
  have hmod := period_reduce (a:=a) hperiod
  let j : Fin 10 := ⟨a%10, Nat.mod_lt _ (by decide)⟩
  have hj : (2:ZMod 11)^(j:ℕ) = -1 := by
    simpa only [j] using hmod.symm.trans hroot
  have hfin : ∀ k : Fin 10, (2:ZMod 11)^(k:ℕ) = -1 → k=5 := by decide
  have hres := hfin j hj
  exact (Fin.ext_iff.mp hres)

lemma root11_five_dvd {a : ℕ} (hd : 11∣2^a+1) : 5∣a := by
  have h := root11_exponent hd
  exact Nat.dvd_of_mod_eq_zero (by omega : a%5=0)


lemma root11_mod30 {a:ℕ} (ha: a%6=5) (hd: 11∣2^a+1) :
    a%30=5 ∧ 35≤a ∨ a=5 := by
  have h10 := root11_exponent hd
  omega


end LTS1052S4H

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R1
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 5 → 17 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 1 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    5 ∈ S → n.factorization 5 % 2 = 0 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (11 ∈ S ∧ padicValNat 2 n % 30 = 5 ∧ 35 ≤ padicValNat 2 n ∧
      5 ∣ padicValNat 2 n) →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 5 → 17 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 1 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    5 ∈ S → n.factorization 5 % 2 = 0 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (∃ r ∈ S, 59 ≤ r ∧ r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

open LTS1052S4H
set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3.H3 := by
  rintro ⟨A1,hA1⟩ ⟨A2,hA2⟩
  refine ⟨max A1 A2, fun n hn S hS hc hna h3f h65 h17 hcard hv2sum
    h5S h5ev h5m4 h5m8 hroot h5a h7a h11a hsimp hS2 hd2 hsrc => ?_⟩
  obtain ⟨r,hrS,hr3,hrd⟩ := hroot
  have hrprime := ((hS r).mp hrS).1
  have hrnot2 := ((hS r).mp hrS).2.1
  have hr5 : 5 ≤ r := by
    have h2 := hrprime.two_le
    omega
  have haOdd : Odd (padicValNat 2 n) :=
    Nat.odd_iff.mpr (by omega)
  rcases small_binary_root (a:=padicValNat 2 n) (r:=r) haOdd hrprime hr5 hr3 hrd with he | hbig
  · have hr11 : 11 ∈ S := by simpa [he] using hrS
    have h11div : 11 ∣ 2^padicValNat 2 n+1 := by simpa [he] using hrd
    have h5 : 5 ∣ padicValNat 2 n := root11_five_dvd h11div
    obtain ⟨h30,h35⟩ | h5eq := root11_mod30 h65 h11div
    · exact (hA1 n hn S hS hc hna h3f h65 h17 hcard hv2sum
         h5S h5ev h5m4 h5m8 ⟨hr11,h30,h35,h5⟩ h5a h7a h11a hsimp hS2 hd2 hsrc).trans
         (le_max_left _ _)
    · omega
  · exact (hA2 n hn S hS hc hna h3f h65 h17 hcard hv2sum
      h5S h5ev h5m4 h5m8 ⟨r,hrS,hbig,hr3,hrd⟩ h5a h7a h11a hsimp hS2 hd2 hsrc).trans
      (le_max_right _ _)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H3_R1
