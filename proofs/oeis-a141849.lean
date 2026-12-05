import OMAStatements.S_oeis_a141849
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

-- Formal proof of Federico Provvedi's 2018 observation in OEIS A141849.
-- Credit: @anmolspace, OpenAI Codex. Golfed: roots a correspond to primitive 11th roots a + 1.
open Polynomial

theorem e11 : 11 % 11 = 1 ↔ (Finset.univ.filter fun a : ZMod 11 => ∑ j ∈ Finset.range 11, (a + 1) ^ j = 0).card = 10 := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a141849.main := by
  intro p hp
  have ev (a : ZMod p) : (OMA.S_oeis_a141849.shiftedQuotient p).eval a = ∑ j ∈ Finset.range 11, (a + 1) ^ j := by
    simp [OMA.S_oeis_a141849.shiftedQuotient, eval_finsetSum]
  simp_rw [ev]
  by_cases same : p = 11
  · subst p
    exact e11
  have : NeZero (11 : ZMod p) := ⟨fun h => same (((show Nat.Prime 11 by decide).eq_one_or_self_of_dvd p
    ((ZMod.natCast_eq_zero_iff 11 p).mp h)).resolve_left hp.out.ne_one)⟩
  have := Fact.mk (show Nat.Prime 11 by decide)
  have h (a : ZMod p) : ∑ j ∈ Finset.range 11, (a + 1) ^ j = 0 ↔ a + 1 ∈ primitiveRoots 11 (ZMod p) := by
    rw [mem_primitiveRoots (by decide : 0 < 11), ← isRoot_cyclotomic_iff]
    simp [IsRoot.def, cyclotomic_prime, eval_finsetSum]
  have hc : (Finset.univ.filter fun a : ZMod p => ∑ j ∈ Finset.range 11, (a + 1) ^ j = 0).card = (primitiveRoots 11 (ZMod p)).card :=
    Finset.card_bij' (fun a _ => a + 1) (fun b _ => b - 1) (fun a ha => (h a).1 (Finset.mem_filter.1 ha).2)
      (fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _, (h (b - 1)).2 (by simpa using hb)⟩) (by simp) (by simp)
  rw [hc]
  constructor
  · intro hmod
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 11 (by rw [ZMod.card_units]; omega)
    rw [(IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2 hu)).card_primitiveRoots, Nat.totient_prime (by decide)]
  · intro hcard
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (show 0 < (primitiveRoots 11 (ZMod p)).card by omega)
    have hprim := (mem_primitiveRoots (by decide : 0 < 11)).1 hz
    have hd := ZMod.orderOf_units_dvd_card_sub_one (hprim.isUnit (by decide)).unit
    rw [← (hprim.isUnit_unit (by decide : 11 ≠ 0)).eq_orderOf] at hd
    have := hp.out.pos
    omega
