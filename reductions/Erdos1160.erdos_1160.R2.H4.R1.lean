import OMAReductions.R_Erdos1160_erdos_1160_R2

/-! Reduction of the even-order dyadic comparison for Erdős 1160.
Credit: @zipzagster -/

namespace OMA.R_Erdos1160_erdos_1160_R2_H4_R1
/-- Orders with an odd composite part. -/
def H1 : Prop := ∀ a u m : ℕ, 1 ≤ a → 1 < u → Odd u → ¬ u.Prime →
    3 ≤ m → 2^(m-1) < 2^a*u → 2^a*u < 2^m →
    Erdos1160.g (2^a*u) ≤ Erdos1160.g (2^m)

/-- Orders with a single odd prime factor whose value is at most the
    order of the Sylow 2-subgroup. -/
def H2 : Prop := ∀ a p m : ℕ, 2 ≤ a → p.Prime → Odd p → p ≤ 2^a →
    3 ≤ m → 2^(m-1) < 2^a*p → 2^a*p < 2^m →
    Erdos1160.g (2^a*p) ≤ Erdos1160.g (2^m)

/-- Here Sylow counting forces the odd Sylow subgroup to be normal. The
    groups can therefore be counted using actions on a cyclic group of order p. -/
def H3 : Prop := ∀ a p m : ℕ, 1 ≤ a → p.Prime → Odd p → 2^a < p →
    3 ≤ m → 2^(m-1) < 2^a*p → 2^a*p < 2^m →
    Erdos1160.g (2^a*p) ≤ Erdos1160.g (2^m)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_R2.H4 := by
  intro composite small large n m hm hev lo hi
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_zero_of_lt lo)
  have ha : 1 ≤ a := by
    cases a with
    | zero =>
      simp only [pow_zero, one_mul] at hev
      exact False.elim ((Nat.not_even_iff_odd.mpr hu) hev)
    | succ a => omega
  have hu1 : 1 < u := by
    by_contra! h
    have eq : u = 1 := by obtain ⟨k,hk⟩ := hu; omega
    rw [eq, mul_one] at lo hi
    have l := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lo
    have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hi
    omega
  by_cases prime : u.Prime
  · by_cases hle : u ≤ 2^a
    · have htwo : 2 ≤ a := by
        by_contra! h
        have e : a = 1 := by omega
        rw [e, pow_one] at hle
        have := prime.odd_iff.mp hu
        omega
      exact small a u m htwo prime hu hle hm lo hi
    · exact large a u m ha prime hu (Nat.lt_of_not_ge hle) hm lo hi
  · exact composite a u m ha hu1 hu prime hm lo hi

end OMA.R_Erdos1160_erdos_1160_R2_H4_R1
