import OMAStatements.S_oeis_a182936
import Mathlib

open OMA.S_oeis_a182936 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a182936.main := by
  intro n hn
  have P (k) (hk : 1 ≤ k) : (a k : ℤ) = expMangoldt k - (if k.Prime then (k : ℤ) else 0) - if k = 1 then 1 else 0 := by
    rcases eq_or_ne k 1 with rfl | h1
    · simp [a, expMangoldt, Nat.not_prime_one]
    by_cases hp : k.Prime
    · simp [a, expMangoldt, hp, hp.isPrimePow, h1, hp.properDivisors, filter_singleton]
    have hmp := Nat.minFac_prime h1
    have mem (d) (hd : d ∣ k) (hdp : d.Prime) : d ∈ k.properDivisors.filter (1 < ·) := by
      simp [Nat.mem_properDivisors, hd, hdp.one_lt, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) fun h => hp (h ▸ hdp)]
    have hg := gcd_dvd (f := id) (mem _ (Nat.minFac_dvd k) hmp)
    simp only [hp, h1, if_false, sub_zero, a, expMangoldt, Nat.cast_inj]
    split_ifs with hpp
    · obtain ⟨p, e, hpr, he, rfl⟩ := (isPrimePow_nat_iff k).mp hpp
      rw [hpr.pow_minFac he.ne'] at hg ⊢
      exact Nat.dvd_antisymm hg (dvd_gcd fun d hd => by
        simp [Nat.mem_properDivisors] at hd
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hpr).mp hd.1.1
        exact dvd_pow_self p (by rintro rfl; simp at hd))
    · refine ((Nat.dvd_prime hmp).mp hg).resolve_right fun h => hpp ?_
      rw [isPrimePow_iff_unique_prime_dvd]
      exact ⟨k.minFac, ⟨hmp, Nat.minFac_dvd k⟩, fun r ⟨hr, hrk⟩ =>
        ((Nat.prime_dvd_prime_iff_eq hmp hr).mp (h ▸ gcd_dvd (f := id) (mem r hrk hr))).symm⟩
  push_cast
  rw [sum_filter, show (1 : ℤ) = ∑ k ∈ Icc 1 n, if k = 1 then 1 else 0 by simp [hn], ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun k hk => P k (mem_Icc.mp hk).1
