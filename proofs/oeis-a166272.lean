import OMAStatements.S_oeis_a166272

open Finset OMA.S_oeis_a166272

theorem OMA.solution : type_of% @OMA.S_oeis_a166272.main := by
  rintro (_ | k) hne
  · simp [quotient] at hne
  set m := 2 * (k + 1) + 1
  have hm : Odd m := ⟨k + 1, rfl⟩
  have hz : ∀ x : ℕ, x % m = 0 → jacobiSym x m ≠ 1 := fun x hx => by
    rw [jacobiSym.mod_left, ← Int.natCast_mod, hx, Nat.cast_zero, jacobiSym.zero_left (by omega)]
    decide
  have mem : ∀ x, x ∈ positiveResidues m ↔ 1 ≤ x ∧ x ≤ m ∧ jacobiSym x m = 1 := by
    simp [positiveResidues, and_assoc]
  have hb : ∀ x ∈ positiveResidues m, x < m := fun x hx => by
    have := (mem x).1 hx
    by_contra h
    exact hz x (by rw [show x = m by omega, Nat.mod_self]) this.2.2
  have hmap : Set.MapsTo (fun x => 4 * x % m) (positiveResidues m) (positiveResidues m) := by
    intro x hx
    have hJ : jacobiSym ((4 * x % m : ℕ) : ℤ) m = 1 := by
      rw [Int.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ← jacobiSym.mod_left,
        jacobiSym.mul_left, jacobiSym.at_four hm, ((mem x).1 hx).2.2, one_mul]
    exact (mem _).2 ⟨Nat.pos_of_ne_zero fun h => hz 0 (Nat.zero_mod _) (by simp only at h; rwa [h] at hJ),
      (Nat.mod_lt _ hm.pos).le, hJ⟩
  have hinj : Set.InjOn (fun x => 4 * x % m) (positiveResidues m) := fun x hx y hy he =>
    (Nat.ModEq.cancel_left_of_coprime (by simpa using hm.pow (n := 2) |>.coprime_two_right.pow_right 2) he).eq_of_lt_of_lt
      (hb x hx) (hb y hy)
  have hs : (4 : ZMod m) * jacobiSum m = jacobiSum m := by
    simp only [jacobiSum, Nat.cast_sum, mul_sum]
    exact sum_nbij _ hmap hinj (surjOn_of_injOn_of_card_le _ hmap hinj le_rfl) (by simp)
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (3 * jacobiSum m) m).1 (by push_cast; linear_combination hs)
  have heq : quotient (k + 1) = Rat.divInt t 3 := by
    rw [Rat.divInt_eq_div, quotient, div_eq_div_iff (by positivity) (by norm_num)]
    exact_mod_cast (by linarith : jacobiSum m * 3 = t * m)
  rw [heq] at hne ⊢
  exact ((Nat.dvd_prime Nat.prime_three).1 (Int.natCast_dvd_natCast.1 (Rat.den_dvd t 3))).resolve_left hne
