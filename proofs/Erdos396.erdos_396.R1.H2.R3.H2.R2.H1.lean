import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2
import Mathlib

namespace OMA.Helpers

theorem e396sj_low (p i v m j : ℕ) (hp : 1 < p) (hi : 2 * i < p) (hj1 : 1 ≤ j) (hjv : j ≤ v) :
    ¬ p ^ j ≤ 2 * ((p ^ v * m + i) % p ^ j) := by
  have hpj : p ≤ p ^ j := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj1
  have hsplit : p ^ v * m = p ^ j * (p ^ (v - j) * m) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjv]
  have hmod : (p ^ v * m + i) % p ^ j = i := by
    rw [hsplit, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  omega

theorem e396sj_high_mod (p i v m t : ℕ) (hp : 1 < p) (hi : 2 * i < p) (hv : 0 < v) :
    (p ^ v * m + i) % p ^ (v + t) = p ^ v * (m % p ^ t) + i := by
  have hpv : p ≤ p ^ v := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v := Nat.pow_le_pow_right (by omega) hv
  have hpt : 0 < p ^ t := Nat.pow_pos (by omega)
  have hr : m % p ^ t < p ^ t := Nat.mod_lt _ hpt
  have hdm := Nat.div_add_mod m (p ^ t)
  have heq : p ^ v * m + i = p ^ (v + t) * (m / p ^ t) + (p ^ v * (m % p ^ t) + i) := by
    rw [pow_add]
    conv_lhs => rw [← hdm]
    ring
  rw [heq, Nat.mul_add_mod]
  apply Nat.mod_eq_of_lt
  rw [pow_add]
  have h1 : m % p ^ t + 1 ≤ p ^ t := hr
  have h2 : p ^ v * (m % p ^ t + 1) ≤ p ^ v * p ^ t := Nat.mul_le_mul_left _ h1
  rw [mul_add, mul_one] at h2
  omega

theorem e396sj_high_iff (p i v m t : ℕ) (hp : 1 < p) (hi : 2 * i < p) (hv : 0 < v) :
    p ^ (v + t) ≤ 2 * ((p ^ v * m + i) % p ^ (v + t)) ↔ p ^ t ≤ 2 * (m % p ^ t) := by
  rw [e396sj_high_mod p i v m t hp hi hv, pow_add]
  have hpv : p ≤ p ^ v := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v := Nat.pow_le_pow_right (by omega) hv
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h3 : p ^ v * (2 * (m % p ^ t) + 1) ≤ p ^ v * p ^ t := Nat.mul_le_mul_left _ hc
    rw [mul_add, mul_one] at h3
    have h4 : 2 * (p ^ v * (m % p ^ t) + i) = p ^ v * (2 * (m % p ^ t)) + 2 * i := by ring
    omega
  · intro h
    have h3 : p ^ v * p ^ t ≤ p ^ v * (2 * (m % p ^ t)) := Nat.mul_le_mul_left _ h
    have h4 : 2 * (p ^ v * (m % p ^ t) + i) = p ^ v * (2 * (m % p ^ t)) + 2 * i := by ring
    omega

theorem e396sj_main (p i v m : ℕ) (hpp : p.Prime) (hi : 2 * i < p) (hv : 0 < v) :
    ((Finset.Ico 1 (2 * (p ^ v * m + i) + 1)).filter
        fun j => p ^ j ≤ 2 * ((p ^ v * m + i) % p ^ j)).card =
      ((Finset.Ico 1 (2 * m + 1)).filter fun j => p ^ j ≤ 2 * (m % p ^ j)).card := by
  have hp : 1 < p := hpp.one_lt
  have hset : ((Finset.Ico 1 (2 * (p ^ v * m + i) + 1)).filter
        fun j => p ^ j ≤ 2 * ((p ^ v * m + i) % p ^ j)) =
      ((Finset.Ico 1 (2 * m + 1)).filter fun j => p ^ j ≤ 2 * (m % p ^ j)).image
        (fun t => v + t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hc⟩
      have hjv : v < j := by
        by_contra hjv
        exact e396sj_low p i v m j hp hi hj1 (by omega) hc
      refine ⟨j - v, ⟨⟨by omega, ?_⟩, ?_⟩, by omega⟩
      · have hc' : p ^ (j - v) ≤ 2 * (m % p ^ (j - v)) := by
          have := (e396sj_high_iff p i v m (j - v) hp hi hv).mp
          rw [Nat.add_sub_cancel' hjv.le] at this
          exact this hc
        have hlt : j - v < p ^ (j - v) := Nat.lt_pow_self hp
        have hml : m % p ^ (j - v) ≤ m := Nat.mod_le _ _
        omega
      · have := (e396sj_high_iff p i v m (j - v) hp hi hv).mp
        rw [Nat.add_sub_cancel' hjv.le] at this
        exact this hc
    · rintro ⟨t, ⟨⟨ht1, ht2⟩, hc⟩, rfl⟩
      have hc' := (e396sj_high_iff p i v m t hp hi hv).mpr hc
      refine ⟨⟨by omega, ?_⟩, hc'⟩
      have hlt : v + t < p ^ (v + t) := Nat.lt_pow_self hp
      have hml : (p ^ v * m + i) % p ^ (v + t) ≤ p ^ v * m + i := Nat.mod_le _ _
      omega
  rw [hset, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2.H1 :=
  fun p i v m hp hi hv => OMA.Helpers.e396sj_main p i v m hp hi hv
-- Re-run after the statement or reduction merged upstream.
