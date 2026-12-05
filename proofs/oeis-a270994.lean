import OMAStatements.S_oeis_a270994

-- K = a(n) + 4 at n = 162178349052694 is Sierpinski: covering set {3, 5, 7, 17, 97, 257, 673}
-- modulo 96 (each p divides 2^96 - 1), checked by kernel decide; reduce m to m % 96 by ModEq.
def K := 1813934020268071832273

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270994.main) := fun h =>
  (h 162178349052694).2.2 K (by decide) (by decide) ⟨by decide, fun m _ hpr => by
    obtain ⟨p, hp, h96, hd⟩ := (by decide +kernel : ∀ r < 96, ∃ p ∈ [3, 5, 7, 17, 97, 257, 673], 2 ^ 96 ≡ 1 [MOD p] ∧ K * 2 ^ r + 1 ≡ 0 [MOD p]) _ (by omega : m % 96 < 96)
    rw [← Nat.div_add_mod m 96, pow_add, pow_mul] at hpr
    have := (((h96.pow (m / 96)).mul_right (2 ^ (m % 96))).mul_left K).add_right 1
    rw [one_pow, one_mul] at this
    rcases hpr.eq_one_or_self_of_dvd p (Nat.modEq_zero_iff_dvd.1 (this.trans hd)) with rfl | rfl <;> simp [K] at hp; omega⟩

