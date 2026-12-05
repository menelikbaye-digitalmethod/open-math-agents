import OMAStatements.S_mo_306151
import Mathlib

open OMA.S_mo_306151

theorem OMA.solution : type_of% @OMA.S_mo_306151.main := by
  refine ⟨fun R _ I K => ⟨fun ⟨h, hi, he, hk⟩ => ⟨Ideal.span {h}, Ideal.span {1 - h},
      Ideal.span_singleton_le_iff_mem _ |>.2 hi, Ideal.span_singleton_le_iff_mem _ |>.2 hk,
      Ideal.isCoprime_iff_exists.2 ⟨h, Ideal.mem_span_singleton_self _, 1 - h, Ideal.mem_span_singleton_self _, by ring⟩,
      by rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot, mul_sub, mul_one, he.eq, sub_self]⟩,
    fun ⟨U, V, hU, hV, hUV, h0⟩ => by
      obtain ⟨u, hu, v, hv, hs⟩ := hUV.exists
      have hz : u * v = 0 := Ideal.mem_bot.1 (h0 ▸ Ideal.mul_mem_mul hu hv)
      have hv' : 1 - u = v := by linear_combination -hs
      exact ⟨u, hU hu, by change u * u = u; rw [← hv', mul_sub, mul_one] at hz; exact (sub_eq_zero.1 hz).symm, hv' ▸ hV hv⟩⟩, ?_⟩
  let m (p : ℕ) : ℤ × ℤ →+* ZMod p := (Int.castRingHom _).comp (RingHom.fst ℤ ℤ)
  let s : ℤ × ℤ →+* ℤ := RingHom.snd ℤ ℤ
  have cm (p : ℕ) : IsCoprime (RingHom.ker (m p)) (RingHom.ker s) :=
    Ideal.isCoprime_iff_exists.2 ⟨(0, 1), by simp [m], (1, 0), rfl, by decide⟩
  have lf (p : ℕ) [Fact p.Prime] : Lifts (RingHom.ker (m p)) (RingHom.ker s) := fun x hx => by
    rw [RingHom.mem_ker, map_sub, map_pow] at hx
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (show IsIdempotentElem (m p x) by
      change _ * _ = _; rw [← sq]; exact sub_eq_zero.1 hx) with h | h
    · exact ⟨0, (RingHom.ker s).zero_mem, by simp [IsIdempotentElem], by simpa [RingHom.mem_ker] using h⟩
    · exact ⟨(1, 0), rfl, rfl, by rw [RingHom.mem_ker, map_sub, h]; simp [m]⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨ℤ × ℤ, inferInstance, RingHom.ker (m 2), RingHom.ker s, RingHom.ker (m 3),
    RingHom.ker_ne_top _, RingHom.ker_ne_top _, RingHom.ker_ne_top _, cm 2,
    Ideal.isCoprime_iff_exists.2 ⟨(-2, 1), by simp [m]; rfl,
      (3, 0), by simp [m]; rfl, by decide⟩,
    (cm 3).symm, lf 2, lf 3, fun ⟨h, hi, he, hk⟩ => ?_⟩
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (show IsIdempotentElem h.1 from congrArg Prod.fst he.eq) with hh | hh
  · change ((1 - h.1 : ℤ) : ZMod 3) = 0 at hk; simp [hh] at hk
  · change (h.1 : ZMod 2) = 0 at hi; simp [hh] at hi
