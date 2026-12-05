import OMAStatements.S_oeis_a007645
import Mathlib

open Polynomial OMA.S_oeis_a007645 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007645.main := by
  intro p
  have cuban (hp : p.Prime) :
      (p % 3 = 0 ∨ p % 3 = 1) ↔ ∃ k : ℕ, p ∣ k ^ 2 + k + 1 := by
    by_cases hp3 : p = 3
    · subst p
      exact iff_of_true (Or.inl rfl) ⟨1, by decide⟩
    let : Fact p.Prime := ⟨hp⟩
    let : NeZero ((3 : ℕ) : ZMod p) := ⟨fun hz =>
      hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
        ((ZMod.natCast_eq_zero_iff 3 p).1 hz))⟩
    -- Away from characteristic three, roots of X² + X + 1 have order three.
    have root (k : ℕ) : p ∣ k ^ 2 + k + 1 ↔ IsPrimitiveRoot (k : ZMod p) 3 := by
      rw [← isRoot_cyclotomic_iff, cyclotomic_three]
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
      exact_mod_cast (ZMod.natCast_eq_zero_iff (k ^ 2 + k + 1) p).symm
    have h0 : p % 3 ≠ 0 := fun h =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
    have hp2 := hp.two_le
    simp only [h0, false_or]
    constructor
    · intro h
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 (by rw [ZMod.card_units]; omega)
      refine ⟨(u : ZMod p).val, (root _).2 ?_⟩
      rw [ZMod.natCast_zmod_val, IsPrimitiveRoot.coe_units_iff]
      exact IsPrimitiveRoot.iff_orderOf.2 hu
    · rintro ⟨k, hk⟩
      have h := (root k).1 hk
      have hd := ZMod.orderOf_dvd_card_sub_one (h.ne_zero (by decide))
      rw [← h.eq_orderOf] at hd
      omega
  constructor
  · rintro ⟨hp, h⟩
    by_cases hA : IsA002383 p
    · exact Or.inl hA
    · exact Or.inr ⟨⟨hp, (cuban hp).1 h⟩, hA⟩
  · rintro (⟨hp, k, rfl⟩ | ⟨⟨hp, h⟩, _⟩)
    · exact ⟨hp, (cuban hp).2 ⟨k, dvd_rfl⟩⟩
    · exact ⟨hp, (cuban hp).2 h⟩
