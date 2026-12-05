import OMAReductions.R_mo_195995_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_mo_195995_R1.H1 := by
  unfold OMA.R_mo_195995_R1.H1
  intro S B q hS hq hqi T M
  let P := ∏ j ∈ T, q j
  have hle {j : ℕ} (hj : j ∈ T) : j ≤ B :=
    mem_range_succ_iff.mp (mem_sdiff.mp hj).1
  have hqT (j : ℕ) (hj : j ∈ T) : (q j).Prime ∧ 4 < q j ∧ B < q j :=
    hq j (hle hj)
  have hpair : T.toList.Pairwise (fun i j => (q i).Coprime (q j)) := by
    apply T.nodup_toList.pairwise_of_forall_ne
    intro i hi j hj hij
    exact (Nat.coprime_primes (hqT i (mem_toList.mp hi)).1 (hqT j (mem_toList.mp hj)).1).mpr
      (fun heq => hij (hqi heq))
  have h4P : Nat.Coprime 4 P := Nat.Coprime.prod_right (fun j hj =>
    (Nat.coprime_of_lt_prime (by decide) (hqT j hj).2.1 (hqT j hj).1).symm)
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr (fun j hj => (hqT j hj).1.ne_zero)
  let c := Nat.chineseRemainderOfList (fun j => q j - j) q T.toList hpair
  let a := Nat.chineseRemainder h4P 0 c
  have ha : (a : ℕ) < M := Nat.chineseRemainder_lt_mul h4P 0 c (by decide) hP
  have h4a : 4 ∣ (a : ℕ) := Nat.modEq_zero_iff_dvd.mp a.property.1
  have hres (j : ℕ) (hj : j ∈ T) : (a : ℕ) ≡ q j - j [MOD q j] :=
    (a.property.2.of_dvd (dvd_prod_of_mem q hj)).trans (c.property j (mem_toList.mpr hj))
  have hzero (j : ℕ) (hj : j ∈ T) : (a : ℕ) + j ≡ 0 [MOD q j] := by
    have hsub := (hres j hj).add_right j
    rw [Nat.sub_add_cancel ((hle hj).trans (hqT j hj).2.2.le)] at hsub
    exact hsub.trans Nat.modulus_modEq_zero
  refine ⟨a, ha, h4a, hres, ?_, ?_⟩
  · intro d hd
    rw [show M = 4 * P from rfl, Nat.coprime_mul_iff_right, Nat.coprime_prod_right_iff]
    constructor
    · rintro ⟨_, hcop⟩
      by_contra hdS
      have hdT : d ∈ T := mem_sdiff.mpr ⟨mem_range_succ_iff.mpr hd, hdS⟩
      exact (hqT d hdT).1.coprime_iff_not_dvd.mp (hcop d hdT).symm
        (Nat.modEq_zero_iff_dvd.mp (hzero d hdT))
    · intro hdS
      refine ⟨?_, ?_⟩
      · rw [Nat.coprime_iff_gcd_eq_one, (a.property.1.add_right d).gcd_eq, zero_add]
        exact (hS d hdS).2
      · intro j hj
        apply Nat.Coprime.symm
        apply (hqT j hj).1.coprime_iff_not_dvd.mpr
        intro hdvd
        have hmod := Nat.ModEq.add_left_cancel' (a : ℕ)
          (hdvd.modEq_zero_nat.trans (hzero j hj).symm)
        have hlarge := (hqT j hj).2.2
        have hdj := hmod.eq_of_lt_of_lt (hd.trans_lt hlarge) ((hle hj).trans_lt hlarge)
        exact (mem_sdiff.mp hj).2 (hdj ▸ hdS)
  · intro a' ha' h4a' hres'
    have hc' : a' ≡ (c : ℕ) [MOD P] := by
      simpa only [prod_map_toList] using
        Nat.chineseRemainderOfList_modEq_unique (fun j => q j - j) q T.toList hpair
          (fun j hj => hres' j (mem_toList.mp hj))
    exact (Nat.chineseRemainder_modEq_unique h4P h4a'.modEq_zero_nat hc').eq_of_lt_of_lt ha' ha
