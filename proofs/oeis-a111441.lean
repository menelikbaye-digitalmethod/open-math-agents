import OMAStatements.S_oeis_a111441

/-! Reduce the prime-power sum modulo 3. Starting from the second term,
exactly one of the primes counted is 3. -/

namespace OMA.A111441

open OMA.S_oeis_a111441

lemma unit_power {p m : ℕ} (hp : p.Prime) (hne : p ≠ 3) (hm : Even m) :
    (p : ZMod 3) ^ m = 1 := by
  have hp0 : (p : ZMod 3) ≠ 0 := by
    intro hz
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      ((ZMod.natCast_eq_zero_iff p 3).mp hz)).symm
  have sq : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
  obtain ⟨e, rfl⟩ := hm
  rw [← two_mul, pow_mul, sq _ hp0, one_pow]

lemma sum_residue (m : ℕ) (hpos : 0 < m) (he : Even m) (s : ℕ) :
    (primePowerSum m (s + 2) : ZMod 3) = (s : ZMod 3) + 1 := by
  have hthree : (3 : ZMod 3) = 0 := by decide
  have htwo := unit_power Nat.prime_two (by decide) he
  induction s with
  | zero =>
    simpa [primePowerSum, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, hthree, hpos.ne'] using htwo
  | succ s ih =>
    let p := Nat.nth Nat.Prime (s + 2)
    have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hlarge : 3 < p := by
      rw [← Nat.nth_prime_one_eq_three]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : 1 < s + 2)
    have hterm := unit_power hp (by omega : p ≠ 3) he
    change ((∑ i ∈ Finset.range ((s + 2) + 1), (Nat.nth Nat.Prime i) ^ m : ℕ) : ZMod 3) = _
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_pow]
    change (primePowerSum m (s + 2) : ZMod 3) + (p : ZMod 3) ^ m = _
    simp [ih, hterm]

lemma not_three_dvd {m k : ℕ} (hpos : 0 < m) (he : Even m) (ht : IsTerm m k)
    (hk : 2 ≤ k) : ¬ 3 ∣ k := by
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 2 := ⟨k - 2, by omega⟩
  intro hd
  have hsum := (ZMod.natCast_eq_zero_iff _ 3).2 (dvd_trans hd ht.2)
  have hk0 := (ZMod.natCast_eq_zero_iff _ 3).2 hd
  rw [sum_residue m hpos he s] at hsum
  push_cast at hk0
  have impossible : (1 : ZMod 3) = 0 := by linear_combination hk0 - hsum
  exact one_ne_zero impossible

end OMA.A111441

open OMA.S_oeis_a111441 OMA.A111441 in
theorem OMA.solution : type_of% @OMA.S_oeis_a111441.main := by
  have general (m : ℕ) (hm : 0 < m) (he : Even m) (k : ℕ) (ht : IsTerm m k) :
      k % 12 ≠ 3 ∧ k % 12 ≠ 9 := by
    constructor <;> intro h <;> exact not_three_dvd hm he ht (by omega) (by omega)
  exact ⟨general 2 (by decide) (by decide), general⟩
