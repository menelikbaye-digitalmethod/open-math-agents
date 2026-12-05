import OMAStatements.S_oeis_a227284
import Mathlib

/-! An arithmetic progression of 9 primes with difference `0 < d < 210` cannot exist: its first term is at
least 9 (otherwise the term of index `p` is a proper multiple of `p`), so every prime `q ≤ 7` divides `d`
(otherwise `q` divides, hence equals, one of the first `q` terms, all of which are at least 9). The witness is
`199 + 210 i`. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a227284.main := by
  refine ⟨⟨by simp, 199, fun i hi => by interval_cases i <;> norm_num⟩, ?_⟩
  rintro d ⟨hd, p, hp⟩
  by_contra! hlt
  have h0 := hp 0 (by simp)
  rw [zero_mul, add_zero] at h0
  have h9 : 9 ≤ p := by
    by_contra! h
    have := (hp p h).eq_one_or_self_of_dvd p (Dvd.intro (1 + d) (by ring))
    have := h0.two_le
    have := Nat.mul_pos h0.pos hd
    omega
  have key : ∀ q, q.Prime ∧ q < 9 → q ∣ d := fun q ⟨hq, hq'⟩ => by
    have := Fact.mk hq
    by_contra h
    have : q ∣ p + (-(p : ZMod q) / d).val * d := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : (d : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      field_simp
      ring
    have := (Nat.prime_dvd_prime_iff_eq hq (hp _ ((ZMod.val_lt _).trans hq'))).1 this
    omega
  have := key 2 (by norm_num)
  have := key 3 (by norm_num)
  have := key 5 (by norm_num)
  have := key 7 (by norm_num)
  omega
