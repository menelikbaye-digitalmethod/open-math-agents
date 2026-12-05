import OMAReductions.R_Green46_green_46_variants_upper_R1
import Mathlib

theorem OMA.solution : OMA.R_Green46_green_46_variants_upper_R1.H2 := by
  intro x y ⟨a, ha⟩
  classical
  obtain ⟨A, hA⟩ := Nat.chineseRemainderOfFinset (fun p => (p - 1) * a p + 1) id
    ((Finset.range (x + 1)).filter Nat.Prime) (fun p hp => (Finset.mem_filter.1 hp).2.ne_zero)
    fun p hp q hq h => (Nat.coprime_primes (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2).2 h
  refine ⟨A, fun i hi => ?_⟩
  obtain ⟨p, hpx, hp, hmod⟩ := ha (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have h := hA p (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)
  rw [← ZMod.natCast_eq_natCast_iff] at h hmod
  push_cast [Nat.cast_sub hp.one_le, ZMod.natCast_self] at h hmod
  rw [← Nat.cast_add, Int.natAbs_natCast]
  exact Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, (ZMod.natCast_eq_zero_iff _ _).1
    (by push_cast; linear_combination h + hmod), hp.dvd_primorial_iff.2 hpx⟩
