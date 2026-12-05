import OMAStatements.S_oeis_a092356
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

-- Reduction oeis-a092356.R1 of OEIS A092356: UO-sigma multiperfect numbers
-- Credit: @Matrikzin

namespace OMA.R_oeis_a092356_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k % 2 = 0 →
    (∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ (∑ d ∈ m.divisors, d) = k * m) ∨
    (∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ m % 2 = 1 ∧
      (2 ^ a + 1) * (∑ d ∈ m.divisors, d) = k * 2 ^ a * m)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    (∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ (∑ d ∈ m.divisors, d) = k * m) ∨
    (∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ m % 2 = 1 ∧
      (2 ^ a + 1) * (∑ d ∈ m.divisors, d) = k * 2 ^ a * m)

lemma mod_two_eq_one_of_dvd_odd {d m : ℕ} (hd : d ∣ m) (hm : m % 2 = 1) : d % 2 = 1 := by
  by_cases h0 : d % 2 = 0
  · have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero h0
    have h2m : 2 ∣ m := dvd_trans h2d hd
    have hm0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
    omega
  · omega

lemma two_dvd_two_pow {a : ℕ} (ha : 1 ≤ a) : 2 ∣ 2 ^ a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add, pow_one]
  exact dvd_mul_right 2 (2 ^ b)

lemma uoSigma_odd {m : ℕ} (hodd : m % 2 = 1) :
    OMA.S_oeis_a092356.uoSigma m = ∑ d ∈ m.divisors, d := by
  unfold OMA.S_oeis_a092356.uoSigma
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors, and_iff_left_iff_imp]
  rintro ⟨hd, _⟩
  exact Or.inl (mod_two_eq_one_of_dvd_odd hd hodd)

lemma uoSigma_two_pow_mul_odd {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    OMA.S_oeis_a092356.uoSigma (2 ^ a * m) = (2 ^ a + 1) * ∑ t ∈ m.divisors, t := by
  unfold OMA.S_oeis_a092356.uoSigma
  have hp2 : (0 : ℕ) < 2 ^ a := by positivity
  have hm0 : m ≠ 0 := by omega
  have hn0 : 2 ^ a * m ≠ 0 := by positivity
  let S₀ : Finset ℕ := m.divisors
  let S₁ : Finset ℕ := m.divisors.image (fun t => 2 ^ a * t)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro d hd0 hd1
    rw [Nat.mem_divisors] at hd0
    have hd_odd : d % 2 = 1 := mod_two_eq_one_of_dvd_odd hd0.1 hodd
    rcases mem_image.mp hd1 with ⟨t, _, rfl⟩
    have h2 : 2 ∣ 2 ^ a * t := dvd_mul_of_dvd_left (two_dvd_two_pow ha) t
    have hev : (2 ^ a * t) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
    omega
  have hfilter :
      (2 ^ a * m).divisors.filter (fun d => d % 2 = 1 ∨ (2 ^ a * m / d) % 2 = 1) = S₀ ∪ S₁ := by
    ext d
    simp only [mem_filter, mem_union, S₀, S₁, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hd_dvd, _⟩, hpar⟩
      rcases hpar with hd_odd | hq_odd
      · left
        have hcop2 : Nat.Coprime d 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
        exact ⟨(hcop2.pow_right a).dvd_of_dvd_mul_left hd_dvd, hm0⟩
      · right
        set q := 2 ^ a * m / d
        have hq_odd' : q % 2 = 1 := hq_odd
        have hdq : d * q = 2 ^ a * m := Nat.mul_div_cancel' hd_dvd
        have hq_dvd_n : q ∣ 2 ^ a * m := ⟨d, by rw [mul_comm q d]; exact hdq.symm⟩
        have hcopq : Nat.Coprime q 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
        have hq_dvd_m : q ∣ m := (hcopq.pow_right a).dvd_of_dvd_mul_left hq_dvd_n
        rcases hq_dvd_m with ⟨t, hmt⟩
        have ht_dvd_m : t ∣ m := ⟨q, by rw [mul_comm t q]; exact hmt⟩
        have hq_pos : 0 < q := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hq_odd')
        have hd_eq : d = 2 ^ a * t := by
          apply Nat.eq_of_mul_eq_mul_right hq_pos
          calc
            d * q = 2 ^ a * m := hdq
            _ = 2 ^ a * (q * t) := by rw [hmt]
            _ = (2 ^ a * t) * q := by ring
        exact ⟨t, ⟨ht_dvd_m, hm0⟩, hd_eq.symm⟩
    · rintro (⟨hd_m, _⟩ | ⟨t, ⟨ht_m, _⟩, rfl⟩)
      · refine ⟨⟨dvd_mul_of_dvd_right hd_m (2 ^ a), hn0⟩, Or.inl ?_⟩
        exact mod_two_eq_one_of_dvd_odd hd_m hodd
      · refine ⟨⟨mul_dvd_mul_left (2 ^ a) ht_m, hn0⟩, Or.inr ?_⟩
        rw [Nat.mul_div_mul_left m t hp2]
        exact mod_two_eq_one_of_dvd_odd (Nat.div_dvd_of_dvd ht_m) hodd
  rw [hfilter, sum_union hdisj]
  have hinj : Function.Injective (fun t : ℕ => 2 ^ a * t) := fun x y hxy =>
    Nat.eq_of_mul_eq_mul_left hp2 hxy
  rw [sum_image (fun x _ y _ hxy => hinj hxy), ← Finset.mul_sum]
  dsimp [S₀]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092356.main := by
  intro h1 h2 k hk
  have hcases :
      (∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ (∑ d ∈ m.divisors, d) = k * m) ∨
      (∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ m % 2 = 1 ∧
        (2 ^ a + 1) * (∑ d ∈ m.divisors, d) = k * 2 ^ a * m) := by
    by_cases hev : k % 2 = 0
    · exact h1 k hk hev
    · exact h2 k (by omega) (by omega)
  rcases hcases with ⟨m, hm, hodd, hsum⟩ | ⟨a, m, ha, hm, hodd, hsum⟩
  · exact ⟨m, hm, by rw [uoSigma_odd hodd, hsum]⟩
  · refine ⟨2 ^ a * m, ?_, ?_⟩
    · have hp : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
      exact one_le_mul_of_one_le_of_one_le hp hm
    · rw [uoSigma_two_pow_mul_odd ha hm hodd, hsum]
      ring

end OMA.R_oeis_a092356_R1