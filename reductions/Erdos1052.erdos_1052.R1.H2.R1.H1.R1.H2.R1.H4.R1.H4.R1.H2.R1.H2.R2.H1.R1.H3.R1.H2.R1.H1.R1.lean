import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

/-! Congruence obstructions for the valuation-5 and valuation-16 cases. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H1
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1

open Erdos1052
open Erdos1052.Local (cast_pow_fold41 cast_pow_zero41 cast_neg41 cast_ne_one41
  composite_mod3_obstruction41 exponent_obstruction41)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1 (fac_one)
open scoped BigOperators

-- Verify the residue by repeated squaring, with all intermediate values reduced modulo p.
theorem certifiedPow (p b e r : ℕ) (bits : List ℕ)
    (he : bits.foldl (fun n v => 2 * n + v) 0 = e)
    (hr : bits.foldl (fun x v => (x * x * b ^ v) % p) 1 = r) :
    (b : ZMod p) ^ e = (r : ℕ) := by
  simpa only [he, hr] using cast_pow_fold41 bits (cast_pow_zero41 p b)

theorem coreDvd {p b t : ℕ} (h : (41 : ZMod p) ^ b = -1) (ht : Odd t) :
    p ∣ 1 + 41 ^ (b * t) := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [pow_mul, h, ht.neg_one_pow]
  simp

theorem core5 : (41 : ZMod 31468795771145892353) ^ (2 ^ 5 : ℕ) = -1 := by
  exact (certifiedPow 31468795771145892353 41 (2 ^ 5) 31468795771145892352
    (1 :: List.replicate 5 0) (by decide +kernel) (by decide +kernel)).trans
    (cast_neg41 (by decide : (31468795771145892352 + 1) % 31468795771145892353 = 0))

theorem core16 (p m : ℕ) (bits : List ℕ)
    (hr : ((bits ++ List.replicate 16 0).foldl
      (fun x v => (x * x * 41 ^ v) % p) 1 + 1) % p = 0)
    (he : (bits ++ List.replicate 16 0).foldl (fun n v => 2 * n + v) 0 = 2 ^ 16 * m) :
    (41 : ZMod p) ^ (2 ^ 16 * m) = -1 := by
  exact (certifiedPow p 41 (2 ^ 16 * m) _ (bits ++ List.replicate 16 0) he rfl).trans
    (cast_neg41 hr)

theorem prime1179649 : Nat.Prime 1179649 := by
  refine lucas_primality 1179649 19 ?_ ?_
  · simpa using certifiedPow 1179649 19 1179648 1
      ([1, 0, 0, 1] ++ List.replicate 17 0) (by decide +kernel) (by decide +kernel)
  · intro p hp hd
    change p ∣ 2 ^ 17 * 3 ^ 2 at hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · have h := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
      subst p
      rw [show (1179649 - 1 : ℕ) / 2 = 589824 by decide,
        show (19 : ZMod 1179649) ^ 589824 = (1179648 : ℕ) from
          certifiedPow 1179649 19 589824 1179648
            ([1, 0, 0, 1] ++ List.replicate 16 0) (by decide +kernel) (by decide +kernel)]
      exact cast_ne_one41 (r := 1179648) (by decide)
    · have h := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hd)
      subst p
      rw [show (1179649 - 1 : ℕ) / 3 = 393216 by decide,
        show (19 : ZMod 1179649) ^ 393216 = (881334 : ℕ) from
          certifiedPow 1179649 19 393216 881334
            ([1, 1] ++ List.replicate 17 0) (by decide +kernel) (by decide +kernel)]
      exact cast_ne_one41 (r := 881334) (by decide)

theorem coreDvdOfDvdOdd {p m t : ℕ} (hc : (41 : ZMod p) ^ (2 ^ 16 * m) = -1)
    (ht : Odd t) (hm : m ∣ t) : p ∣ 1 + 41 ^ (2 ^ 16 * t) := by
  obtain ⟨u, rfl⟩ := hm
  simpa only [mul_assoc] using coreDvd hc (Nat.odd_mul.mp ht).2

-- The fixed 41-component leaves only the seed exponent and finite prime support.
def H1 : Prop :=
  ∃ A : ℕ, ∀ (a e : ℕ) (P : Finset ℕ),
    e = 2 ^ 16 →
    a % 20 ≠ 10 → a % 28 ≠ 14 → a % 4 = 2 → ¬ 3 ∣ a →
    3 ∈ P → 5 ∈ P →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 41) →
    (∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p →
    a ≤ A

-- The variable 41-component has an odd multiplier and avoids four certified obstructions.
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a t : ℕ) (P : Finset ℕ),
    Odd t → 1 < t → ¬ 3 ∣ t → ¬ 11 ∣ t → ¬ 37 ∣ t → ¬ 41 ∣ t →
    a % 20 ≠ 10 → a % 28 ≠ 14 → a % 4 = 2 → ¬ 3 ∣ a →
    3 ∈ P → 5 ∈ P →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 41) →
    (∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (2 ^ a + 1) * (1 + 41 ^ (2 ^ 16 * t)) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ (2 ^ 16 * t) * ∏ p ∈ P, p →
    a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hS _ h20 h28 h4 h3n h5n hr h3a hcases
  have h41data := (hS 41).mpr rfl
  have hn0 := hn.2.ne'
  have h41p : 41 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨h41data.1, (dvd_pow_self 41 (by decide : 2 ≠ 0)).trans h41data.2.2, hn0⟩
  have hval : 2 ≤ n.factorization 41 :=
    (h41data.1.pow_dvd_iff_le_factorization hn0).mp h41data.2.2
  obtain ⟨hP, E⟩ := kernel_balance_one hn h41p (by decide)
    (fun p hp hp2 hp41 => fac_one hn0 hS hp hp2 hp41)
  rw [n.factorization_def Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({41} : Finset ℕ))
  have hprime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 41 := by
    intro p hp
    exact ⟨(hP p hp).1, (hP p hp).2, fun he => (Finset.mem_filter.mp hp).2 (by simp [he])⟩
  have hres : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p ≠ 41 → p % 3 = 1 ∧ p % 5 ≠ 4 := by
    intro p hp hp3 hp5 hp41
    exact hr p (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1) (hP p hp).2 hp3 hp5 hp41
  have h3P : 3 ∈ P := by
    simp [P, Nat.mem_primeFactors, Nat.prime_three, h3n, hn0]
  have h5P : 5 ∈ P := by
    simp [P, Nat.mem_primeFactors, show Nat.Prime 5 by decide, h5n, hn0]
  let e := n.factorization 41
  let k := padicValNat 2 e
  have he0 : e ≠ 0 := by dsimp [e]; omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, hEt⟩ := (pow_padicValNat_dvd : 2 ^ k ∣ e)
  change e = 2 ^ k * t at hEt
  have ht : Odd t := by
    rw [← Nat.not_even_iff_odd]
    intro hbad
    obtain ⟨d, hd⟩ := even_iff_two_dvd.mp hbad
    exact (pow_succ_padicValNat_not_dvd he0 : ¬ 2 ^ (k + 1) ∣ e)
      ⟨d, hEt.trans (by rw [hd, pow_succ, mul_assoc])⟩
  change k = 5 ∨ k = 16 at hcases
  rcases hcases with hk | hk
  · rw [hk] at hEt
    have hd : 31468795771145892353 ∣ 1 + 41 ^ n.factorization 41 := by
      change _ ∣ 1 + 41 ^ e
      rw [hEt]
      exact coreDvd core5 ht
    exact (composite_mod3_obstruction41 hP E hres hd
      (by decide) (by decide) (by decide) (by decide)).elim
  · rw [hk] at hEt
    change n.factorization 41 = _ at hEt
    rw [hEt] at E
    have hres' : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p % 3 = 1 ∧ p % 5 ≠ 4 :=
      fun p hp hp3 hp5 => hres p hp hp3 hp5 (hprime p hp).2.2
    by_cases h1 : t = 1
    · have he : 2 ^ 16 * t = 2 ^ 16 := by rw [h1, mul_one]
      exact (hA _ _ P he h20 h28 h4 h3a h3P h5P hprime hres' E).trans (le_max_left _ _)
    have hlarge : 1 < t := by
      obtain ⟨u, hu⟩ := ht
      omega
    have h3 : ¬ 3 ∣ t := by
      intro hd
      have hc := core16 1179649 3 [1, 1]
        (by decide +kernel) (by decide +kernel)
      exact exponent_obstruction41 hP E hres prime1179649 (by decide) (by decide)
        (coreDvdOfDvdOdd hc ht hd) prime1179649 (by decide) (by decide) (by decide)
        (by decide) (Or.inl rfl) (Or.inr (by decide))
    have h11 : ¬ 11 ∣ t := by
      intro hd
      have hc := core16 927072257 11 [1, 0, 1, 1]
        (by decide +kernel) (by decide +kernel)
      exact composite_mod3_obstruction41 hP E hres (coreDvdOfDvdOdd hc ht hd)
        (by decide) (by decide) (by decide) (by decide)
    have h37 : ¬ 37 ∣ t := by
      intro hd
      have hc := core16 82444289 37 [1, 0, 0, 1, 0, 1]
        (by decide +kernel) (by decide +kernel)
      exact composite_mod3_obstruction41 hP E hres (coreDvdOfDvdOdd hc ht hd)
        (by decide) (by decide) (by decide) (by decide)
    have h41 : ¬ 41 ∣ t := by
      intro hd
      have hc := core16 577345159169 41 [1, 0, 1, 0, 0, 1]
        (by decide +kernel) (by decide +kernel)
      exact composite_mod3_obstruction41 hP E hres (coreDvdOfDvdOdd hc ht hd)
        (by decide) (by decide) (by decide) (by decide)
    exact (hB _ t P ht hlarge h3 h11 h37 h41 h20 h28 h4 h3a h3P h5P hprime hres' E).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1
