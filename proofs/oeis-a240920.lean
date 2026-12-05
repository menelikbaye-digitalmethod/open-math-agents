import OMAStatements.S_oeis_a240920

open OMA.S_oeis_a240920 in
theorem OMA.solution : type_of% @OMA.S_oeis_a240920.main := by
  intro p hp
  rw [IsTerm, and_iff_right hp, Nat.even_iff, show p / 10 % 10 % 2 = 0 ↔ p % 20 < 10 by omega]
  rcases hp.eq_two_or_odd' with rfl | ho
  · exact ⟨fun _ => by norm_num, fun _ => ⟨1, by norm_num⟩⟩
  obtain rfl | h5 := eq_or_ne p 5
  · exact ⟨fun _ => by norm_num, fun _ => ⟨0, by norm_num⟩⟩
  have := Fact.mk hp
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : p % 2 = 1 := Nat.odd_iff.1 ho
  have h5' : ¬ 5 ∣ p := fun h => h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 h).symm
  have hne : ((-5 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 (by exact_mod_cast dvd_neg.1 h))
  have e : (∃ m : ℕ, p ∣ m ^ 2 + 5) ↔ legendreSym p (-5) = 1 := by
    rw [legendreSym.eq_one_iff p hne]
    constructor
    · rintro ⟨m, hm⟩
      have := (ZMod.natCast_eq_zero_iff _ _).2 hm
      push_cast at *
      exact ⟨m, by linear_combination -this⟩
    · rintro ⟨r, hr⟩
      refine ⟨r.val, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
      push_cast at *
      simp only [ZMod.natCast_val, ZMod.cast_id', id]
      linear_combination -hr
  have q := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) (by omega)
  push_cast at q
  rw [e, legendreSym.at_neg (by omega), q, legendreSym.mod 5 p, ZMod.χ₄_nat_mod_four,
    show p % 4 = p % 20 % 4 by omega, show (p : ℤ) % (5 : ℕ) = ((p % 20 % 5 : ℕ) : ℤ) by omega]
  have key : ∀ r : ℕ, r < 20 → r % 2 = 1 → r % 5 ≠ 0 →
      (haveI := Fact.mk Nat.prime_five; ZMod.χ₄ ((r % 4 : ℕ) : ZMod 4) * legendreSym 5 ((r % 5 : ℕ) : ℤ) = 1 ↔ r < 10) := by decide +kernel
  exact key _ (by omega) (by omega) (by omega)
