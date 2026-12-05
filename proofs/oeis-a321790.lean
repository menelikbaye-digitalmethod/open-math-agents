import OMAStatements.S_oeis_a321790
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a321790.main := by
  rintro k ⟨h, -, h3⟩ l
  obtain ⟨p, q, e⟩ := List.length_eq_two.mp l
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have c := Nat.isChain_primeFactorsList (n + 2)
  have d := Nat.prod_primeFactorsList (by omega : n + 2 ≠ 0)
  have f := @Nat.prime_of_mem_primeFactorsList (n + 2)
  rw [e] at c d f
  simp [Nat.primeFactorsList_add_two] at c d f e
  obtain ⟨hp, hq⟩ := f
  have := hp.two_le
  have := hq.two_le
  rw [e.1]
  rw [← d] at h h3 ⊢
  have h2 := (Nat.probablePrime_iff_modEq _ (by norm_num)).1 h
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by
    rintro rfl
    have := h2.of_mul_right q
    simp [Nat.ModEq] at this
    omega)
  by_contra! H
  have L : ∀ t, 0 < t → t < p → t ^ (p * q - 1) ≡ 1 [MOD p * q] := fun t a b => by
    rcases (by omega : t = 1 ∨ t = 2 ∨ 2 < t) with rfl | rfl | c
    · simp [Nat.ModEq]
    · exact h2
    · simpa [c] using Nat.notMem_of_lt_sInf (b.trans_le H)
  rcases c.lt_or_eq with c | rfl
  · have := Fact.mk hq
    have := Finset.card_le_card_of_surjOn ZMod.val (s := (nthRoots (p - 1) (1 : ZMod q)).toFinset)
      (t := insert (q - 1) (Finset.Ioo 0 p)) fun a ha => by
        simp at ha
        refine ⟨a, ?_, ZMod.val_cast_of_lt (by omega)⟩
        simp [mem_nthRoots (by omega : 0 < p - 1)]
        rcases ha with rfl | ⟨a0, ap⟩
        · simp [Nat.cast_sub hq.one_le, Even.neg_one_pow (⟨(p - 1) / 2, by omega⟩ : Even (p - 1))]
        · have hz := (ZMod.natCast_eq_natCast_iff ..).2 ((L a a0 ap).of_mul_left p)
          push_cast at hz
          have a1 : (a : ZMod q) ≠ 0 := ne_zero_pow (n := p * q - 1) (by omega) (by simp [hz])
          rwa [show p * q - 1 = p * (q - 1) + (p - 1) by
              cases q <;> simp [Nat.mul_succ] <;> omega,
            pow_add, pow_mul', ZMod.pow_card_sub_one_eq_one a1, one_pow, one_mul] at hz
    have := this.trans ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))
    rw [Finset.card_insert_of_notMem (by simp; omega), Nat.card_Ioo] at this
    omega
  · have hz := (ZMod.natCast_eq_natCast_iff ..).2 (L (p - 1) (by omega) (by omega))
    push_cast [Nat.cast_sub hp.one_le] at hz
    have m : p * p % 2 = 1 := by simp [Nat.mul_mod, ho]
    have := sq_dvd_add_pow_sub_sub (p : ZMod (p * p)) (-1) (p * p - 1)
    rw [sq, ← Nat.cast_mul, Nat.cast_sub (show 1 ≤ p * p by omega), ZMod.natCast_self, zero_dvd_iff,
      neg_add_eq_sub, hz,
      Even.neg_one_pow (⟨(p * p - 1) / 2, by omega⟩ : Even (p * p - 1)),
      Odd.neg_one_pow (⟨(p * p - 2) / 2, by omega⟩ : Odd (p * p - 1 - 1))] at this
    have := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff ..).1 (by linear_combination -this))
    nlinarith
