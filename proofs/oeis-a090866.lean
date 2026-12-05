import OMAStatements.S_oeis_a090866
import Mathlib

namespace OMA.P90866

/-- Chebyshev: if `q` is prime and `p = 4 q + 1` is prime, then `2` is a primitive root mod `p`. -/
lemma key (q : ℕ) (hp : (4 * q + 1).Prime) (hq : q.Prime) :
    orderOf (2 : ZMod (4 * q + 1)) = 4 * q + 1 - 1 := by
  haveI := Fact.mk hp
  have hq2 : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · subst h
      norm_num at hp
    · exact h
  have hp2 : 4 * q + 1 ≠ 2 := by omega
  have h20 : (2 : ZMod (4 * q + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (4 * q + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hns : ¬ IsSquare (2 : ZMod (4 * q + 1)) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  have h2q : (2 : ZMod (4 * q + 1)) ^ (2 * q) ≠ 1 := by
    intro h
    apply hns
    rw [ZMod.euler_criterion (4 * q + 1) h20]
    rwa [show (4 * q + 1) / 2 = 2 * q by omega]
  have h4 : (2 : ZMod (4 * q + 1)) ^ 4 ≠ 1 := by
    intro h
    have h15 : ((15 : ℕ) : ZMod (4 * q + 1)) = 0 := by
      push_cast
      linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h15
    have hle := Nat.le_of_dvd (by norm_num) h15
    have hq3 : q ≤ 3 := by omega
    interval_cases q
    · norm_num at hq
    · norm_num at hq
    · omega
    · norm_num at h15
  have hd : orderOf (2 : ZMod (4 * q + 1)) ∣ 4 * q := by
    have := ZMod.orderOf_dvd_card_sub_one h20
    rwa [show 4 * q + 1 - 1 = 4 * q by omega] at this
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl
  · exfalso
    apply h4
    rw [← orderOf_dvd_iff_pow_eq_one, hab, mul_one]
    exact ha
  · have ha4 : a ≤ 4 := Nat.le_of_dvd (by norm_num) ha
    interval_cases a
    · norm_num at ha
    · exfalso
      apply h2q
      rw [← orderOf_dvd_iff_pow_eq_one, hab]
      exact ⟨2, by ring⟩
    · exfalso
      apply h2q
      rw [← orderOf_dvd_iff_pow_eq_one, hab]
    · norm_num at ha
    · rw [hab]
      omega

end OMA.P90866

theorem OMA.solution : type_of% @OMA.S_oeis_a090866.main := by
  intro h
  refine h.mono ?_
  rintro p ⟨hp, hp4, hq⟩
  have hpq : p = 4 * ((p - 1) / 4) + 1 := by omega
  refine ⟨hp, ?_⟩
  rw [hpq] at hp ⊢
  exact OMA.P90866.key _ hp hq
