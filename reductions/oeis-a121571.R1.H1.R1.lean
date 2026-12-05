import OMAReductions.R_oeis_a121571_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace OMA.R_oeis_a121571_R1_H1_R1

open Finset

private theorem mod_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    p % q ≠ 0 := by
  intro he
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with rfl | rfl
  · exact Nat.not_prime_one hq
  · exact (lt_irrefl _ hlt)

private theorem fourth_mod {p : ℕ} (hp : p.Prime) (h : 5 < p) :
    p ^ 4 % 240 = 1 := by
  have h2 := mod_ne_zero hp (by decide : Nat.Prime 2) (by omega)
  have h3 := mod_ne_zero hp (by decide : Nat.Prime 3) (by omega)
  have h5 := mod_ne_zero hp (by decide : Nat.Prime 5) h
  have tab : ∀ a : Fin 240, a.val % 2 ≠ 0 → a.val % 3 ≠ 0 → a.val % 5 ≠ 0 →
      a.val ^ 4 % 240 = 1 := by decide +kernel
  rw [Nat.pow_mod]
  exact tab ⟨p % 240, Nat.mod_lt _ (by decide)⟩
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 240)] using h2)
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 240)] using h3)
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 240)] using h5)

private theorem erase_sum (S : Finset ℕ) (a : ℕ) :
    (∑ p ∈ S, p ^ 4) = (∑ p ∈ S.erase a, p ^ 4) + (if a ∈ S then a ^ 4 else 0) := by
  by_cases h : a ∈ S
  · simpa [h] using (sum_erase_add S (fun p : ℕ ↦ p ^ 4) h).symm
  · simp [h]

-- A fourth-power representation must fall into one of two cardinality cases.
def H1 : Prop :=
  ∀ S : Finset ℕ, S.card = 6 → (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ 763) →
    (∑ p ∈ S, p ^ 4) ≠ 340250525046

def H2 : Prop :=
  ∀ S : Finset ℕ, S.card = 71 → (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ 763) →
    (∑ p ∈ S, p ^ 4) ≠ 340250525111

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1.H1 := by
  intro low high
  rintro ⟨S, hprime, hsum⟩
  let B := ((S.erase 2).erase 3).erase 5
  have hmem {p : ℕ} (hp : p ∈ B) : p ∈ S ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := by
    simp only [B, mem_erase] at hp
    exact ⟨hp.2.2.2, hp.2.2.1, hp.2.1, hp.1⟩
  have hbounds p (hp : p ∈ B) : p.Prime ∧ 7 ≤ p ∧ p ≤ 763 := by
    obtain ⟨hs, h2, h3, h5⟩ := hmem hp
    have hP := hprime p hs
    refine ⟨hP, ?_, ?_⟩
    · by_contra! h
      interval_cases p <;> contradiction
    · have hle := single_le_sum (fun q (_ : q ∈ S) ↦ Nat.zero_le (q ^ 4)) hs
      rw [← hsum] at hle
      by_contra! hh
      have he := Nat.pow_le_pow_left (show 764 ≤ p by omega) 4
      norm_num at he
      omega
  have hsmall (b c : ℕ) (h : ((range b).filter fun p ↦ 7 ≤ p ∧ p.Prime).card ≤ c) :
      B.card ≤ (B.filter fun p ↦ b ≤ p).card + c := by
    have hsub : (B.filter fun p ↦ ¬ b ≤ p) ⊆ (range b).filter fun p ↦ 7 ≤ p ∧ p.Prime := by
      intro p hp
      obtain ⟨hp, hb⟩ := mem_filter.mp hp
      obtain ⟨hP, hl, hu⟩ := hbounds p hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hl, hP⟩
    rw [← card_filter_add_card_filter_not (s := B) (fun p ↦ b ≤ p)]
    exact Nat.add_le_add_left ((card_le_card hsub).trans h) _
  have hcard : B.card < 87 := by
    have h250 := hsmall 250 50 (by decide +kernel)
    have h380 := hsmall 380 72 (by decide +kernel)
    have weight : ∀ p ∈ B, (if 250 ≤ p then 3906250000 else 0) +
        (if 380 ≤ p then 16945110000 else 0) ≤ p ^ 4 := by
      intro p _
      by_cases ha : 380 ≤ p
      · have h := Nat.pow_le_pow_left ha 4
        norm_num at h
        simpa [ha, show 250 ≤ p by omega] using h
      · by_cases hb : 250 ≤ p
        · have h := Nat.pow_le_pow_left hb 4
          norm_num at h
          simpa [ha, hb] using h
        · simp [ha, hb]
    have hweight : (B.filter fun p ↦ 250 ≤ p).card * 3906250000 +
        (B.filter fun p ↦ 380 ≤ p).card * 16945110000 ≤ (∑ p ∈ B, p ^ 4) := by
      simpa only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id] using
        (sum_le_sum weight)
    have hBS : B ⊆ S := fun _ hp ↦ (hmem hp).1
    have hsumB := sum_le_sum_of_subset_of_nonneg hBS (fun p _ _ ↦ Nat.zero_le (p ^ 4))
    rw [← hsum] at hsumB
    omega
  have hmod : (∑ p ∈ B, p ^ 4) % 240 = B.card := by
    rw [sum_nat_mod]
    have h := sum_congr rfl (fun p hp ↦ fourth_mod (hbounds p hp).1 (by have := (hbounds p hp).2.1; omega))
    rw [h]
    simpa using Nat.mod_eq_of_lt (show B.card < 240 by omega)
  have hdecomp : 340250525752 = (∑ p ∈ B, p ^ 4) +
      (if 5 ∈ S then 625 else 0) + (if 3 ∈ S then 81 else 0) +
      (if 2 ∈ S then 16 else 0) := by
    rw [hsum, erase_sum S 2, erase_sum (S.erase 2) 3, erase_sum ((S.erase 2).erase 3) 5]
    simp [B, mem_erase]
  set total := ∑ p ∈ B, p ^ 4 with htotal
  have result : (B.card = 6 ∧ total = 340250525046) ∨
      (B.card = 71 ∧ total = 340250525111) := by
    by_cases h2 : 2 ∈ S <;> by_cases h3 : 3 ∈ S <;> by_cases h5 : 5 ∈ S <;>
      simp [h2, h3, h5] at hdecomp <;> omega
  rcases result with ⟨hc, ht⟩ | ⟨hc, ht⟩
  · exact low B hc hbounds ht
  · exact high B hc hbounds ht

end OMA.R_oeis_a121571_R1_H1_R1
