import OMAStatements.S_oeis_a227285
import Mathlib

/-! An arithmetic progression of 11 primes with difference `0 < d < 2310` cannot exist. Its first term `p` is at
least 11, since otherwise the term of index `p` is a proper multiple of `p`. A prime `q ≤ 11` not dividing `d`
divides, hence equals, one of the first `q` terms, which forces `p = q = 11`. So `210 ∣ d` and `p = 11`, and each
of the ten remaining differences `210 c` gives a composite term. The witness is `60858179 + 2310 i`. -/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227285.main := by
  refine ⟨⟨by simp, 60858179, fun i hi => by interval_cases i <;> norm_num⟩, ?_⟩
  rintro d ⟨hd, p, hp⟩
  by_contra! hlt
  have h0 := hp 0 (by simp)
  rw [zero_mul, add_zero] at h0
  have h11 : 11 ≤ p := by
    by_contra! h
    have := (hp p h).eq_one_or_self_of_dvd p (Dvd.intro (1 + d) (by ring))
    have := h0.two_le
    have := Nat.mul_pos h0.pos hd
    omega
  have key : ∀ q, q.Prime ∧ q ≤ 11 → q ∣ d ∨ p = q := fun q ⟨hq, hq'⟩ => by
    have := Fact.mk hq
    by_contra! h
    have : q ∣ p + (-(p : ZMod q) / d).val * d := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : (d : ZMod q) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact h.1
      push_cast
      rw [ZMod.natCast_zmod_val]
      field_simp
      ring
    have := (Nat.prime_dvd_prime_iff_eq hq (hp _ ((ZMod.val_lt _).trans_le hq'))).1 this
    omega
  have k : ∀ q, q.Prime ∧ q ≤ 7 → q ∣ d := fun q h =>
    (key q ⟨h.1, by omega⟩).resolve_right (by omega)
  obtain ⟨c, rfl⟩ : 210 ∣ d := Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (k 2 (by norm_num))
    (k 3 (by norm_num))) (k 5 (by norm_num))) (k 7 (by norm_num))
  have := key 11 (by norm_num)
  obtain rfl : p = 11 := by omega
  have : c < 11 := by omega
  have : 0 < c := by omega
  interval_cases c <;> norm_num [Nat.forall_lt_succ_right] at hp
