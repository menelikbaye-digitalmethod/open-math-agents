import OMAStatements.S_mo_497393
import Mathlib.RingTheory.Idempotents

open OMA.S_mo_497393

theorem OMA.solution : type_of% @OMA.S_mo_497393.main := by
  rintro R _ _ e ⟨he, hne, hp⟩
  let f := Ideal.Quotient.mk (⊥ : Ideal R).jacobson
  have hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x := fun x hx => by
    rw [Ideal.mk_ker] at hx
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
    exact ⟨n, by simpa [hn] using Ideal.pow_mem_pow hx n⟩
  refine ⟨he.map f, fun h0 => hne ?_, fun u v hu hv huv hvu hsum => by_contra fun hc => ?_⟩
  · obtain ⟨_ | n, hn⟩ := hnil e h0
    · exact False.elim (hne (by simpa using congrArg (· * e) hn))
    · rwa [he.pow_succ_eq] at hn
  · obtain ⟨hu0, hv0⟩ := not_or.1 hc
    obtain ⟨x, hx, hfx, hxe, hex⟩ := exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent
      f hnil u (Ideal.Quotient.mk_surjective u) hu (1 - e) he.one_sub
      (by rw [map_sub, map_one, ← hsum, mul_sub, mul_one, mul_add, hu.eq, huv]; abel)
      (by rw [map_sub, map_one, ← hsum, sub_mul, one_mul, add_mul, hu.eq, hvu]; abel)
    rw [mul_sub, mul_one, sub_eq_zero] at hxe
    rw [sub_mul, one_mul, sub_eq_zero] at hex
    rcases hp x (e - x) hx (by unfold IsIdempotentElem; rw [sub_mul, mul_sub, mul_sub, he.eq, ← hex, ← hxe, hx.eq]; abel)
      (by rw [mul_sub, ← hxe, hx.eq, sub_self]) (by rw [sub_mul, ← hex, hx.eq, sub_self]) (by abel) with rfl | h0
    · exact hu0 (hfx ▸ map_zero f)
    · exact hv0 (by rw [show v = f (e - x) by rw [map_sub, hfx, ← hsum]; abel, h0, map_zero])
