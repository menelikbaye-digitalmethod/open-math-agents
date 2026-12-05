import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R3.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R3.H2.R1.H3
-- Credit: @Anuraag-Tripathi

/-! Exact two-adic valuations 5 through 9 of the exponent on 53 give incompatible
shift factors. The remaining exponent is divisible by 1024. Split its least
seed-factor bound into the two surviving residue classes. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1

open scoped BigOperators

private theorem odd_multiple_component (z : ℕ) {e d : ℕ} (h : e % (2 * d) = d) :
    z ^ d + 1 ∣ 1 + z ^ e := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := calc
    e = d + (2 * d) * (e / (2 * d)) := by
      simpa only [h] using (Nat.mod_add_div e (2 * d)).symm
    _ = _ := by ring
  have ho : Odd (2 * (e / (2 * d)) + 1) := ⟨_, rfl⟩
  calc
    z ^ d + 1 ∣ (z ^ d) ^ (2 * (e / (2 * d)) + 1) + 1 := by
      simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (z ^ d) 1
    _ = 1 + z ^ e := by rw [← pow_mul, ← he, Nat.add_comm]

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) → n.factorization 53 % 1024 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) →
    281 < (if 3 ∣ padicValNat 2 n / 2 then padicValNat 2 n / 2 / 3 else padicValNat 2 n / 2).minFac →
    (if 3 ∣ padicValNat 2 n / 2 then padicValNat 2 n / 2 / 3 else padicValNat 2 n / 2).minFac % 8 = 1 →
    (if 3 ∣ padicValNat 2 n / 2 then padicValNat 2 n / 2 / 3 else padicValNat 2 n / 2).minFac ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) → n.factorization 53 % 1024 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) →
    281 < (if 3 ∣ padicValNat 2 n / 2 then padicValNat 2 n / 2 / 3 else padicValNat 2 n / 2).minFac →
    (if 3 ∣ padicValNat 2 n / 2 then padicValNat 2 n / 2 / 3 else padicValNat 2 n / 2).minFac % 8 = 3 →
    (if 3 ∣ padicValNat 2 n / 2 then padicValNat 2 n / 2 / 3 else padicValNat 2 n / 2).minFac ≤ B

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1.H3 := by
  rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
  refine ⟨max B₁ B₂, fun n hn hS he h20 h28 ha4 core hlarge h8 => ?_⟩
  let a := padicValNat 2 n
  let e := n.factorization 53
  change a % 4 = 2 at ha4
  have balance := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have component {p : ℕ} (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← balance]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have twoComponents {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (ne : p ≠ q) :
      (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
    have sub : ({p, q} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) sub
    rwa [Finset.prod_pair ne, balance] at hd
  have simple {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hd : p ∣ n) :
      n.factorization p = 1 := by
    have pos := hp.factorization_pos_of_dvd hn.2.ne' hd
    by_contra ne
    have square := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ n.factorization p)
    exact hp53 ((hS p).mp ⟨hp, hp2, square⟩)
  have oddDvd {M : ℕ} (hOdd : M % 2 = 1) (hd : M ∣ 2 * n) : M ∣ n :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hOdd)).dvd_of_dvd_mul_left hd
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have twoMem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega), hn.2.ne'⟩
  have seed : 1 + 2 ^ a ∣ 2 * n := hfac2 ▸ component twoMem
  have fiveDvd : 5 ∣ n := oddDvd (by decide) ((odd_multiple_component 2 (d := 2) ha4).trans seed)
  have fiveMem : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, fiveDvd, hn.2.ne'⟩
  have fiveFac := simple (by norm_num : Nat.Prime 5) (by decide) (by decide) fiveDvd
  have h53 : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, (dvd_pow_self 53 (by decide : 2 ≠ 0)).trans ((hS 53).mpr rfl).2.2, hn.2.ne'⟩
  have forced {M d : ℕ} (hm : M % 2 = 1) (hd : M ∣ 53 ^ d + 1)
      (hcase : e % (2 * d) = d) : M ∣ n :=
    oddDvd hm (hd.trans ((odd_multiple_component 53 hcase).trans (component h53)))
  have noResidueTwo {M : ℕ} (hmOdd : M % 2 = 1) (hm3 : M % 3 = 2)
      (hm5 : ¬ 5 ∣ M) (hm53 : ¬ 53 ∣ M) (hmn : M ∣ n) : False := by
    have pm : ∀ p ∈ M.primeFactors, p % 3 = 1 := by
      intro p hp
      obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
      have hp2 : p ≠ 2 := fun eq => by
        rw [eq, Nat.dvd_iff_mod_eq_zero, hmOdd] at hd
        contradiction
      have hp3 : p ≠ 3 := fun eq => by
        rw [eq, Nat.dvd_iff_mod_eq_zero, hm3] at hd
        contradiction
      have hp5 : p ≠ 5 := fun eq => hm5 (eq ▸ hd)
      have hp53 : p ≠ 53 := fun eq => hm53 (eq ▸ hd)
      have hne0 : p % 3 ≠ 0 := fun hmod => hp3
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
          (Nat.dvd_iff_mod_eq_zero.mpr hmod)).symm
      have hne2 : p % 3 ≠ 2 := by
        intro hmod
        have hpd := hd.trans hmn
        have pMem := Nat.mem_primeFactors.mpr ⟨hpp, hpd, hn.2.ne'⟩
        have pv := simple hpp hp2 hp53 hpd
        have pair := twoComponents fiveMem pMem hp5.symm
        simp only [fiveFac, pv, pow_one] at pair
        have supply : 3 * 3 ∣ (1 + 5) * (1 + p) :=
          Nat.mul_dvd_mul (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
        have h9 := oddDvd (by decide : (3 * 3) % 2 = 1) (supply.trans pair)
        exact (by decide : (3 : ℕ) ≠ 53)
          ((hS 3).mp ⟨Nat.prime_three, by decide, by simpa only [pow_two] using h9⟩)
      omega
    have eq : (M : ZMod 3) = 1 := by
      rw [Nat.prod_primeFactors_pow_factorization (by omega : M ≠ 0)]
      push_cast
      exact Finset.prod_eq_one fun p hp => by
        rw [(ZMod.natCast_eq_natCast_iff' p 1 3).mpr (pm p hp), Nat.cast_one, one_pow]
    have := (ZMod.natCast_eq_natCast_iff' M 1 3).mp eq
    omega
  have e1024 : e % 1024 = 0 := by
    change e % 32 = 0 at he
    by_contra h
    have cases : e % 64 = 32 ∨ e % 128 = 64 ∨ e % 256 = 128 ∨
        e % 512 = 256 ∨ e % 1024 = 512 := by omega
    rcases cases with h32 | h64 | h128 | h256 | h512
    · exact noResidueTwo (M := 3283525959862263846587393)
        (by decide) (by decide) (by decide) (by decide)
        (forced (d := 32) (by decide) (by norm_num) h32)
    · have pd : 72577 ∣ n := forced (d := 64) (by decide) (by norm_num) h64
      have pMem : 72577 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, pd, hn.2.ne'⟩
      have pv := simple (by norm_num : Nat.Prime 72577) (by decide) (by decide) pd
      have feed := component pMem
      rw [pv, pow_one] at feed
      exact noResidueTwo (M := 3299) (by decide) (by decide) (by decide) (by decide)
        (oddDvd (by decide) ((by decide : 3299 ∣ 1 + 72577).trans feed))
    · exact noResidueTwo (M := 257) (by decide) (by decide) (by decide) (by decide)
        (forced (d := 128) (by decide) (by norm_num) h128)
    · exact noResidueTwo (M := 36353) (by decide) (by decide) (by decide) (by decide)
        (forced (d := 256) (by decide) (by norm_num) h256)
    · exact noResidueTwo (M := 25601) (by decide) (by decide) (by decide) (by decide)
        (forced (d := 512) (by decide) (by
          have hmod : 53 ^ 256 % 25601 = 160 := by norm_num
          rw [Nat.dvd_iff_mod_eq_zero, show (512 : ℕ) = 256 + 256 by decide,
            pow_add, Nat.add_mod, Nat.mul_mod, hmod]) h512)
  rcases h8 with h8 | h8
  · exact (h₁ n hn hS e1024 h20 h28 ha4 core hlarge h8).trans (le_max_left _ _)
  · exact (h₂ n hn hS e1024 h20 h28 ha4 core hlarge h8).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1
