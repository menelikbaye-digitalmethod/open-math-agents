import OMAStatements.S_mse_5142361

/-!
# Small-order cases of the prime cyclotomic lifting problem

Source: https://math.stackexchange.com/questions/5142361

An exceptional base is exactly a base strictly between 1 and p for which the prime
cyclotomic sum is divisible by p². For orders 2 and 3 this sum is positive and smaller
than p². This settles those orders and reduces the remaining finiteness claims to q = 5 and q ≥ 7.
-/

namespace OMA.R_mse_5142361_R1

open Finset
open OMA.S_mse_5142361

private def geom (k q : ℕ) : ℕ := ∑ i ∈ range q, k ^ i

private theorem geom_mul (k q : ℕ) (hk : 1 ≤ k) :
    geom k q * (k - 1) = k ^ q - 1 :=
  geom_sum_mul_of_one_le hk q

private theorem cast_geom_of_eq_one {p x n : ℕ} (hx : (x : ZMod p) = 1) :
    (geom x n : ZMod p) = n := by
  simp [geom, Nat.cast_sum, Nat.cast_pow, hx]

private theorem lift_one {p x t : ℕ} (hp : p.Prime) (hxpos : 1 ≤ x)
    (ht : 0 < t) (htp : t < p) (hx : Nat.ModEq p x 1)
    (hpow : Nat.ModEq (p ^ 2) (x ^ t) 1) : Nat.ModEq (p ^ 2) x 1 := by
  have hxZ : (x : ZMod p) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff x 1 p).mpr hx
  have hnot : ¬ p ∣ geom x t := by
    intro h
    have hz : (geom x t : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [cast_geom_of_eq_one hxZ] at hz
    exact (not_le_of_gt htp) (Nat.le_of_dvd ht ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have hco : (p ^ 2).Coprime (geom x t) := (hp.coprime_iff_not_dvd.mpr hnot).pow_left 2
  have hd : p ^ 2 ∣ geom x t * (x - 1) := by
    rw [geom_mul _ _ hxpos]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hxpos)).mp hpow.symm
  exact ((Nat.modEq_iff_dvd' hxpos).mpr (hco.dvd_mul_left.mp hd)).symm

private theorem positive_geom (k q : ℕ) (hq : 0 < q) : 0 < geom k q := by
  unfold geom
  calc
    0 < k ^ 0 := by simp
    _ ≤ ∑ i ∈ range q, k ^ i :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hq)

private theorem exception_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Exception q p ↔ q ∣ p - 1 ∧ ∃ k : ℕ, 1 < k ∧ k < p ∧ p ^ 2 ∣ geom k q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  constructor
  · rintro ⟨k, hk, hord, hpow⟩
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
    obtain ⟨hkq, hk1⟩ := orderOf_eq_prime_iff.mp hord
    have hk0 : (k : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hq.ne_zero] at hkq
      exact zero_ne_one hkq
    have hklt : k < p := lt_of_le_of_ne hhi (by
      rintro rfl
      exact hk0 (ZMod.natCast_self _))
    have hkgt : 1 < k := lt_of_le_of_ne hlo (by
      rintro rfl
      exact hk1 (Nat.cast_one (R := ZMod p)))
    have hqd : q ∣ p - 1 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hk0)
    obtain ⟨t, ht⟩ := hqd
    have htpos : 0 < t := by
      have := hp.two_le
      by_contra! he
      simp [show t = 0 by omega] at ht
      omega
    have htlt : t < p := by
      have hle : 1 * t ≤ q * t := Nat.mul_le_mul_right _ hq.one_lt.le
      omega
    have hbase : Nat.ModEq p (k ^ q) 1 := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow, Nat.cast_one] using hkq
    have hpow' : Nat.ModEq (p ^ 2) ((k ^ q) ^ t) 1 := by
      rw [← pow_mul, ← ht]
      exact hpow
    have hmod := lift_one hp (Nat.one_le_pow _ _ hlo) htpos htlt hbase hpow'
    have hd : p ^ 2 ∣ geom k q * (k - 1) := by
      rw [geom_mul _ _ hlo]
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hlo)).mp hmod.symm
    have hcop : (p ^ 2).Coprime (k - 1) :=
      (hp.coprime_iff_not_dvd.mpr (fun h =>
        (not_le_of_gt (by omega : k - 1 < p)) (Nat.le_of_dvd (by omega) h))).pow_left 2
    exact ⟨⟨t, ht⟩, k, hkgt, hklt, hcop.dvd_mul_right.mp hd⟩
  · rintro ⟨⟨t, ht⟩, k, hklo, hkhi, hd⟩
    have hkpos : 1 ≤ k := hklo.le
    have hprod := dvd_mul_of_dvd_left hd (k - 1)
    rw [geom_mul _ _ hkpos] at hprod
    have hpow : Nat.ModEq (p ^ 2) (k ^ q) 1 :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hkpos)).mpr hprod).symm
    have hmod : Nat.ModEq p (k ^ q) 1 :=
      hpow.of_dvd (by simp [pow_two])
    have hkq : (k : ZMod p) ^ q = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    have hkne : (k : ZMod p) ≠ 1 := by
      intro h
      have hm : Nat.ModEq p k 1 :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp (h.trans (Nat.cast_one (R := ZMod p)).symm)
      exact (ne_of_gt hklo) (by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hkhi, Nat.mod_eq_of_lt hp.one_lt] using hm)
    refine ⟨k, mem_Icc.mpr ⟨hkpos, hkhi.le⟩, orderOf_eq_prime hkq hkne, ?_⟩
    rw [ht, pow_mul]
    simpa only [one_pow] using hpow.pow t

private theorem geom_two (k : ℕ) : geom k 2 = 1 + k := by
  simp [geom, sum_range_succ]

private theorem geom_three (k : ℕ) : geom k 3 = 1 + k + k ^ 2 := by
  rw [geom, sum_range_succ]
  congr 1
  exact geom_two k

private theorem no_small_exception {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hsmall : q ≤ 3) : ¬ Exception q p := by
  intro he
  obtain ⟨_, k, hklo, hkhi, hd⟩ := (exception_iff hp hq).mp he
  have hlt : geom k q < p ^ 2 := by
    have hcases : q = 2 ∨ q = 3 := by have := hq.two_le; omega
    have hple : k + 1 ≤ p := by omega
    have hsq : (k + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hple 2
    rcases hcases with rfl | rfl
    · rw [geom_two]
      nlinarith
    · rw [geom_three]
      nlinarith
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (positive_geom k q hq.pos) hd)

/-- Order 5, expressed using the quartic cyclotomic value. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ 5 ∣ p - 1 ∧ ∃ k : ℕ, 1 < k ∧ k < p ∧
    p ^ 2 ∣ (1 + k + k ^ 2 + k ^ 3 + k ^ 4)}.Finite

/-- Prime orders at least 7, expressed using a geometric sum. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 7 ≤ q →
    {p : ℕ | p.Prime ∧ q ∣ p - 1 ∧ ∃ k : ℕ, 1 < k ∧ k < p ∧
      p ^ 2 ∣ ∑ i ∈ range q, k ^ i}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_mse_5142361.main := by
  intro h5 hlarge q hq
  by_cases h : q ≤ 3
  · apply Set.Finite.subset Set.finite_empty
    intro p hp
    exact (no_small_exception hp.1 hq h hp.2).elim
  have hcases : q = 5 ∨ 7 ≤ q := by
    by_contra! hh
    have hbad : q = 4 ∨ q = 6 := by omega
    rcases hbad with rfl | rfl <;> norm_num at hq
  rcases hcases with rfl | hq7
  · apply Set.Finite.subset h5
    intro p hp
    obtain ⟨hpd, k, hklo, hkhi, hd⟩ := (exception_iff hp.1 hq).mp hp.2
    change 5 ∣ p - 1 at hpd
    refine ⟨hp.1, hpd, k, hklo, hkhi, ?_⟩
    simpa [geom, sum_range_succ] using hd
  · apply Set.Finite.subset (hlarge q hq hq7)
    intro p hp
    exact ⟨hp.1, (exception_iff hp.1 hq).mp hp.2⟩

end OMA.R_mse_5142361_R1